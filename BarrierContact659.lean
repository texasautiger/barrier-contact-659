import UpperLower654

open Set Topology
namespace TimeScale.Inequalities.Green650.Window
variable {T : TimeScale}

/-- Two-sided uniqueness of the nonlinear IVP on each smaller equation window.
The four boundary values are arbitrary: only the Cauchy data must agree. -/
def UniqueIVPs (W : Window T) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ (V : Window T), V.I ⊆ W.I → ∀ {A B C D x v w y p q t},
    IsBVPSolution T f V.a V.b A B x v w → IsBVPSolution T f V.a V.b C D y p q →
    t ∈ interval T V.a V.c → x t = y t → v t = p t → ∀ k ∈ V.J, x k = y k

private theorem gapReg {u v w y p q : ℝ → ℝ}
    (hy : IsC2rd T y p q) (hu : IsC2rd T u v w) :
    IsC2rd T (fun t ↦ y t-u t) (fun t ↦ p t-v t) (fun t ↦ q t-w t) :=
  ⟨fun t ht ↦ (hy.hasDeltaDerivAt t ht).sub (hu.hasDeltaDerivAt t ht),
   fun t ht ↦ (hy.hasDeltaDerivAt_deriv t ht).sub (hu.hasDeltaDerivAt_deriv t ht),
   hy.rdContinuous.sub hu.rdContinuous⟩

-- A positive velocity forces strict increase on all sufficiently near intervals.
private theorem localRise {z v w : ℝ → ℝ} (hz : IsC2rd T z v w)
    {t : ℝ} (ht : t ∈ T) (hv : 0 < v t) :
    ∃ ε > 0, ∀ l ∈ T, ∀ r ∈ T, t-ε < l → l < r → r < t+ε → z l < z r := by
  have hc := T.continuousOn_of_hasDeltaDerivAt hz.hasDeltaDerivAt_deriv
  obtain ⟨ε,hε,H⟩ := (Metric.continuousWithinAt_iff.mp (hc t ht)) (v t/2) (by positivity)
  refine ⟨ε,hε,fun l hl r hr h1 h2 h3 ↦ ?_⟩
  have hrD := IsRdContinuous.of_continuousOn hc
  have h := T.deltaIntegral_mono (isRdContinuous_const T (v t/2)) hrD hl hr h2.le
    (fun s hs ↦ by
      have hst := H hs.1 (show dist s t < ε by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.2.1,hs.2.2])
      rw [Real.dist_eq,abs_lt] at hst
      linarith [hst.1])
  rw [T.deltaIntegral_const hl hr,T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrD hz.hasDeltaDerivAt hl hr] at h
  simp only [smul_eq_mul] at h
  nlinarith [mul_pos (sub_pos.mpr h2) (half_pos hv)]

private theorem between_left {t L : ℝ} (hd : T.IsLeftDense t) (h : L < t) :
    ∃ s ∈ T, L < s ∧ s < t := by
  obtain ⟨s,hs,h1,h2⟩ := (T.isLeftDense_iff hd.mem).mp hd (t-L) (sub_pos.mpr h)
  exact ⟨s,hs,by linarith,h2⟩

/-- A common value and slope constrain any trapped solution on a window.
At a terminal, left-dense contact the comparison uses left secants. -/
private theorem pinch {V : Window T} {t : ℝ} (ht : t ∈ V.J)
    (side : t < V.d ∨ T.IsLeftDense t ∧ V.a < t)
    {l lv lw x xv xw u uv uw : ℝ → ℝ}
    (hl : IsC2rd T l lv lw) (hx : IsC2rd T x xv xw) (hu : IsC2rd T u uv uw)
    (box : ∀ s ∈ V.J, l s ≤ x s ∧ x s ≤ u s) (val : l t = u t) (vel : lv t = uv t) :
    x t = l t ∧ xv t = lv t := by
  have ex : x t = l t := le_antisymm ((box t ht).2.trans val.ge) (box t ht).1
  have one {z v w : ℝ → ℝ} (hz : IsC2rd T z v w) (h0 : z t = 0)
      (nn : ∀ s ∈ V.J, 0 ≤ z s) :
      (t < V.d → 0 ≤ v t) ∧ (T.IsLeftDense t → V.a < t → v t ≤ 0) := by
    constructor
    · intro htd
      by_contra! hn
      by_cases hσ : t < T.σ t
      · have H := (hz.hasDeltaDerivAt t (T.mem_kappa_of_isRightScattered ⟨ht.1,hσ⟩)).apply_sigma ht.1
        rw [smul_eq_mul,h0,zero_add] at H
        have hs := nn _ ⟨T.sigma_mem ht.1,ht.2.1.trans hσ.le,T.sigma_le_of_lt (T.sigma_mem (T.sigma_mem V.hb)) htd⟩
        have hp : 0 < T.μ t := sub_pos.mpr hσ
        linarith [mul_neg_of_pos_of_neg hp hn]
      · have hr : T.IsRightDense t := ⟨ht.1,le_antisymm (le_of_not_gt hσ) (T.le_sigma _),_,T.sigma_mem (T.sigma_mem V.hb),htd⟩
        have negReg : IsC2rd T (fun s ↦ -z s) (fun s ↦ -v s) (fun s ↦ -w s) :=
          ⟨fun s hs ↦ (hz.hasDeltaDerivAt s hs).neg,fun s hs ↦ (hz.hasDeltaDerivAt_deriv s hs).neg,hz.rdContinuous.neg⟩
        obtain ⟨ε,he,H⟩ := localRise negReg ht.1 (neg_pos.mpr hn)
        obtain ⟨s,hs,h1,h2⟩ := (T.isRightDense_iff ht.1).mp hr (min ε (V.d-t)) (lt_min he (sub_pos.mpr htd))
        have hh := H t ht.1 s hs (by linarith) h1 (by linarith [min_le_left ε (V.d-t)])
        have := nn s ⟨hs,ht.2.1.trans h1.le,by linarith [min_le_right ε (V.d-t)]⟩
        linarith
    · intro hd ha
      by_contra! hp
      obtain ⟨ε,he,H⟩ := localRise hz ht.1 hp
      obtain ⟨s,hs,h1,h2⟩ := between_left hd (max_lt (show t-ε<t by linarith) ha)
      have := H s hs t ht.1 ((le_max_left _ _).trans_lt h1) h2 (by linarith)
      linarith [nn s ⟨hs,((le_max_right _ _).trans h1.le),h2.le.trans ht.2.2⟩]
  have L := one (gapReg hx hl) (sub_eq_zero.mpr ex) (fun s hs ↦ sub_nonneg.mpr (box s hs).1)
  have U := one (gapReg hu hx) (sub_eq_zero.mpr (val.symm.trans ex.symm)) (fun s hs ↦ sub_nonneg.mpr (box s hs).2)
  refine ⟨ex,?_⟩
  rcases side with h | ⟨hd,ha⟩
  · have h1 := L.1 h; have h2 := U.1 h; linarith
  · have h1 := L.2 hd ha; have h2 := U.2 hd ha; linarith

-- Recover the value and velocity from agreement on double-jump endpoints
-- accumulating at a left-dense point, including a left-dense/right-scattered one.
theorem denseContact (W : Window T) {l lv lw u uv uw : ℝ → ℝ}
    (hl : IsC2rd T l lv lw) (hu : IsC2rd T u uv uw)
    (hit : ∀ s ∈ W.I, l (T.σ (T.σ s)) = u (T.σ (T.σ s)))
    {t : ℝ} (hd : T.IsLeftDense t) (ha : W.a < t) (ht : t ≤ W.d) :
    l t = u t ∧ lv t = uv t := by
  have near (L : ℝ) (hL : L < t) : ∃ p ∈ T, L < p ∧ p < t ∧ l p = u p := by
    obtain ⟨x,hx,h1,h2⟩ := between_left hd (max_lt ha hL)
    obtain ⟨y,hy,hxy,hyt⟩ := between_left hd h2
    obtain ⟨z,hz,hyz,hzt⟩ := between_left hd hyt
    have hc : y ≤ W.c := le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h (hyz.trans (hzt.trans_le ht)) hy)
    have hb : x ≤ W.b := le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h (hxy.trans_le hc) hx)
    have hstop := (T.sigma_mono hy (T.sigma_le_of_lt hy hxy)).trans (T.sigma_le_of_lt hz hyz)
    exact ⟨_,T.sigma_mem (T.sigma_mem hx),((le_max_right _ _).trans_lt h1).trans_le
      ((T.le_sigma x).trans (T.le_sigma _)),hstop.trans_lt hzt,hit x ⟨hx,(le_max_left _ _).trans h1.le,hb⟩⟩
  have vorder {x v w y p q : ℝ → ℝ} (hx : IsC2rd T x v w) (hy : IsC2rd T y p q)
      (he : ∀ L < t, ∃ s ∈ T, L < s ∧ s < t ∧ x s = y s) : v t ≤ p t := by
    by_contra! h
    obtain ⟨ε,hε,H⟩ := localRise (gapReg hx hy) hd.mem (sub_pos.mpr h)
    obtain ⟨i,hi,h1,h2,ei⟩ := he (t-ε) (by linarith)
    obtain ⟨j,hj,hij,hjt,ej⟩ := he i h2
    have := H i hi j hj h1 hij (by linarith)
    linarith
  have hclosure : t ∈ closure {s | s ∈ (T : Set ℝ) ∧ l s = u s} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨s,hs,h1,h2,e⟩ := near (t-ε) (by linarith)
    exact ⟨s,⟨hs,e⟩,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩
  have ex : l t = u t := by
    by_contra h
    have hc := T.continuousOn_of_hasDeltaDerivAt (gapReg hl hu).hasDeltaDerivAt
    obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.mp (hc t hd.mem) |l t-u t| (abs_pos.mpr (sub_ne_zero.mpr h))
    obtain ⟨s,hs,hst⟩ := Metric.mem_closure_iff.mp hclosure δ hδ
    have := H hs.1 (by rwa [dist_comm])
    simp [Real.dist_eq,hs.2,abs_sub_comm (u t) (l t)] at this
  refine ⟨ex,
    le_antisymm (vorder hl hu near) (vorder hu hl ?_)⟩
  intro L hL
  obtain ⟨s,hs,h1,h2,e⟩ := near L hL
  exact ⟨s,hs,h1,h2,e.symm⟩

theorem jumpEq {x v w y p q : ℝ → ℝ} (hx : IsC2rd T x v w) (hy : IsC2rd T y p q)
    {t : ℝ} (ht : t ∈ T) (ex : x t = y t) (ev : v t = p t) : x (T.σ t) = y (T.σ t) := by
  rcases (T.le_sigma t).eq_or_lt with h | h
  · simpa [← h] using ex
  · have hk := T.mem_kappa_of_isRightScattered ⟨ht,h⟩
    rw [(hx.hasDeltaDerivAt t hk).apply_sigma ht,(hy.hasDeltaDerivAt t hk).apply_sigma ht,ex,ev]

private theorem fill (W : Window T) {l lv lw u uv uw : ℝ → ℝ}
    (hl : IsC2rd T l lv lw) (hu : IsC2rd T u uv uw)
    (left : l W.a = u W.a) (first : l (T.σ W.a) = u (T.σ W.a))
    (hit : ∀ s ∈ W.I, l (T.σ (T.σ s)) = u (T.σ (T.σ s))) :
    ∀ t ∈ W.J, l t = u t := by
  have single (s : ℝ) (hs : s ∈ W.I) : l (T.σ s) = u (T.σ s) := by
    rcases hs.2.1.eq_or_lt with e | h
    · simpa [← e] using first
    rcases T.isLeftScattered_or_isLeftDense_or_isLeast hs.1 with H | H | H
    · have mem : T.ρ s ∈ W.I := ⟨T.rho_mem hs.1,T.le_rho_of_lt W.ha h,(T.rho_le s).trans hs.2.2⟩
      simpa [T.sigma_rho_of_isLeftScattered H] using hit _ mem
    · obtain ⟨ex,ev⟩ := denseContact W hl hu hit H h (hs.2.2.trans ((T.le_sigma _).trans (T.le_sigma _)))
      exact jumpEq hl hu hs.1 ex ev
    · exact False.elim ((not_le_of_gt h) (H.2 W.ha))
  intro t ht
  rcases ht.2.1.eq_or_lt with e | h
  · simpa [← e] using left
  rcases ht.2.2.eq_or_lt with e | htd
  · simpa [e] using hit W.b ⟨W.hb,W.hab,le_rfl⟩
  rcases T.isLeftScattered_or_isLeftDense_or_isLeast ht.1 with H | H | H
  · have hc : t ≤ W.c := le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h htd ht.1)
    have hb : T.ρ t ≤ W.b := le_of_not_gt (fun e ↦ T.not_mem_of_lt_of_lt_sigma e
      (H.rho_lt.trans_le hc) (T.rho_mem ht.1))
    simpa [T.sigma_rho_of_isLeftScattered H] using single _ ⟨T.rho_mem ht.1,T.le_rho_of_lt W.ha h,hb⟩
  · exact (denseContact W hl hu hit H h ht.2.2).1
  · exact False.elim ((not_le_of_gt h) (H.2 W.ha))

/-- BP 6.59 on the ambient AFTS window. IVP uniqueness applies on each
smaller window, in both time directions from the common initial point. -/
theorem theorem659 (W : Window T) {f : ℝ → ℝ → ℝ} {l lv lw u uv uw : ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (W.I ×ˢ univ))
    (uniq : W.UniqueIVPs f)
    (hl : IsLowerSolution T f W.a W.b l lv lw) (hu : IsUpperSolution T f W.a W.b u uv uw)
    (ord : ∀ t ∈ W.J, l t ≤ u t)
    {t₀ : ℝ} (h₀ : t₀ ∈ interval T W.a W.c) (val : l t₀ = u t₀) (vel : lv t₀ = uv t₀) :
    ∀ t ∈ W.J, l t = u t := by
  -- At a left-scattered terminal point the incoming jump and the two
  -- differential inequalities transfer both contact data to its predecessor.
  have anchor : ∃ t ∈ interval T W.a W.c, l t = u t ∧ lv t = uv t ∧
      (t < W.d ∨ T.IsLeftDense t) := by
    by_cases H : t₀ < W.d
    · exact ⟨_,h₀,val,vel,Or.inl H⟩
    have ed : t₀ = W.d := le_antisymm (h₀.2.2.trans (T.le_sigma _)) (le_of_not_gt H)
    have ha : W.a < t₀ := ed ▸ W.had
    rcases T.isLeftScattered_or_isLeftDense_or_isLeast h₀.1 with hs | hs | hs
    · let r := T.ρ t₀
      have hr := T.rho_mem h₀.1
      have hj : T.σ r = t₀ := T.sigma_rho_of_isLeftScattered hs
      have hk := T.mem_kappa_of_lt hr h₀.1 hs.rho_lt
      have hb : r ≤ W.b := le_of_not_gt (fun e ↦ T.not_mem_of_lt_of_lt_sigma e (hs.rho_lt.trans_le h₀.2.2) hr)
      have hi : r ∈ W.I := ⟨hr,T.le_rho_of_lt W.ha ha,hb⟩
      have oj := ord r ⟨hr,hi.2.1,hs.rho_lt.le.trans ed.le⟩
      have L := hl.2 r hi
      have U := hu.2 r hi
      rw [hj,val] at L
      rw [hj] at U
      have hsec : uw r ≤ lw r := U.trans L
      have hv1 := (hl.1.hasDeltaDerivAt_deriv r hk).apply_sigma hr
      have hv2 := (hu.1.hasDeltaDerivAt_deriv r hk).apply_sigma hr
      have hx1 := (hl.1.hasDeltaDerivAt r hk).apply_sigma hr
      have hx2 := (hu.1.hasDeltaDerivAt r hk).apply_sigma hr
      rw [hj,smul_eq_mul] at hv1 hv2 hx1 hx2
      have hm : 0 < T.μ r := by change 0 < T.σ r - r; rw [hj]; exact sub_pos.mpr hs.rho_lt
      have hvle : lv r ≤ uv r := by linarith [mul_le_mul_of_nonneg_left hsec hm.le]
      have ev : lv r = uv r := by
        by_contra h
        have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hvle h) hm
        linarith
      exact ⟨r,⟨hr,hi.2.1,hs.rho_lt.le.trans h₀.2.2⟩,by rw [ev] at hx1; linarith,ev,Or.inl (hs.rho_lt.trans_eq ed)⟩
    · exact ⟨_,h₀,val,vel,Or.inr hs⟩
    · exact False.elim ((not_le_of_gt ha) (hs.2 W.ha))
  obtain ⟨o,ho,ex,ev,side⟩ := anchor
  have ends (V : Window T) (hi : V.I ⊆ W.I) (hj : V.J ⊆ W.J)
      (hc : o ∈ interval T V.a V.c) (hs : o < V.d ∨ T.IsLeftDense o ∧ V.a < o) :
      l V.a = u V.a ∧ l V.d = u V.d := by
    have hvf := hf.mono (Set.prod_mono hi (Subset.rfl : (univ : Set ℝ) ⊆ univ))
    have hvl : IsLowerSolution T f V.a V.b l lv lw := ⟨hl.1, fun s h ↦ hl.2 s (hi h)⟩
    have hvu : IsUpperSolution T f V.a V.b u uv uw := ⟨hu.1, fun s h ↦ hu.2 s (hi h)⟩
    have O := fun s (h : s ∈ V.J) ↦ ord s (hj h)
    have ha : V.a ∈ V.J := V.leftJ.property
    have hd : V.d ∈ V.J := ⟨T.sigma_mem (T.sigma_mem V.hb),V.had.le,le_rfl⟩
    obtain ⟨x,v,w,hx,bx⟩ := V.theorem654 hvf hvl hvu O ⟨le_rfl,O _ ha⟩ ⟨le_rfl,O _ hd⟩
    obtain ⟨y,p,q,hy,by'⟩ := V.theorem654 hvf hvl hvu O ⟨O _ ha,le_rfl⟩ ⟨O _ hd,le_rfl⟩
    have hj₀ : o ∈ V.J := ⟨hc.1,hc.2.1,hc.2.2.trans (T.le_sigma _)⟩
    have X := pinch hj₀ hs hl.1 hx.toIsC2rd hu.1 bx ex ev
    have Y := pinch hj₀ hs hl.1 hy.toIsC2rd hu.1 by' ex ev
    have eqn := uniq V hi hx hy hc (X.1.trans Y.1.symm) (X.2.trans Y.2.symm)
    exact ⟨hx.left.symm.trans ((eqn _ ha).trans hy.left),hx.right.symm.trans ((eqn _ hd).trans hy.right)⟩
  have before (s : ℝ) (hs : s ∈ W.J) (hso : s ≤ o) : l s = u s := by
    rcases hso.eq_or_lt with e | e
    · simpa [e] using ex
    have hb : s ≤ W.b := le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h (e.trans_le ho.2.2) hs.1)
    let V : Window T := ⟨s,W.b,hs.1,W.hb,hb,e.trans_le (ho.2.2.trans (T.le_sigma _))⟩
    exact (ends V (fun _ h ↦ ⟨h.1,hs.2.1.trans h.2.1,h.2.2⟩)
      (fun _ h ↦ ⟨h.1,hs.2.1.trans h.2.1,h.2.2⟩) ⟨ho.1,e.le,ho.2.2⟩
      (side.imp_right (fun H ↦ ⟨H,e⟩))).1
  apply fill W hl.1 hu.1 (before _ W.leftJ.property ho.2.1)
  · rcases ho.2.1.eq_or_lt with e | h
    · simpa [e] using jumpEq hl.1 hu.1 ho.1 ex ev
    · exact before _ (W.jump W.leftI).property (T.sigma_le_of_lt ho.1 h)
  · intro s hs
    have hd := T.sigma_mono (T.sigma_mem W.hb) (T.sigma_mono W.hb hs.2.2)
    have hi := hs.2.1.trans ((T.le_sigma s).trans (T.le_sigma _))
    rcases le_or_gt (T.σ (T.σ s)) o with h | h
    · exact before _ ⟨T.sigma_mem (T.sigma_mem hs.1),hi,hd⟩ h
    · let V : Window T := ⟨W.a,s,W.ha,hs.1,hs.2.1,ho.2.1.trans_lt h⟩
      have hc : o ≤ T.σ s := le_of_not_gt (fun e ↦ T.not_mem_of_lt_of_lt_sigma e h ho.1)
      exact (ends V (fun _ k ↦ ⟨k.1,k.2.1,k.2.2.trans hs.2.2⟩)
        (fun _ k ↦ ⟨k.1,k.2.1,k.2.2.trans hd⟩) ⟨ho.1,ho.2.1,hc⟩ (Or.inl h)).2

#print axioms theorem659
end TimeScale.Inequalities.Green650.Window
