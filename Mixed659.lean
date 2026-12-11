import BarrierContact659

open Set
namespace TimeScale.Inequalities.Green650.Mixed659

def mixed : TimeScale where
  carrier := Icc (-1) 0 ∪ ({1, 2} : Set ℝ)
  isClosed' := isClosed_Icc.union ((Set.finite_singleton (2 : ℝ)).insert 1).isClosed
  nonempty' := ⟨0, Or.inl ⟨by norm_num, le_rfl⟩⟩

private theorem mem_cases {s : ℝ} (hs : s ∈ mixed) :
    s ∈ Icc (-1 : ℝ) 0 ∨ s = 1 ∨ s = 2 := hs

theorem sigma_left {s : ℝ} (hs : s ∈ Ico (-1 : ℝ) 0) : mixed.σ s = s := by
  apply le_antisymm _ (mixed.le_sigma _)
  by_contra! h
  obtain ⟨r,hsr,hr⟩ := exists_between (lt_min hs.2 h)
  exact mixed.not_mem_of_lt_of_lt_sigma hsr (hr.trans_le (min_le_right _ _))
    (Or.inl ⟨hs.1.trans hsr.le,(hr.trans_le (min_le_left _ _)).le⟩)

private theorem next_jump {x y : ℝ} (hy : y ∈ mixed) (hxy : x < y)
    (least : ∀ s ∈ mixed, x < s → y ≤ s) : mixed.σ x = y := by
  apply le_antisymm (mixed.sigma_le_of_lt hy hxy)
  rw [mixed.sigma_eq_sInf ⟨y,hy,hxy⟩]
  exact le_csInf ⟨y,hy,hxy⟩ fun s hs ↦ least s hs.1 hs.2

theorem sigma_zero : mixed.σ 0 = 1 := by
  apply next_jump (Or.inr (Or.inl rfl)) zero_lt_one
  intro s hs h
  rcases mem_cases hs with hI | rfl | rfl <;> first | linarith [hI.2] | norm_num

theorem sigma_one : mixed.σ 1 = 2 := by
  apply next_jump (Or.inr (Or.inr rfl)) (by norm_num)
  intro s hs h
  rcases mem_cases hs with hI | rfl | rfl <;> first | linarith [hI.2] | linarith

theorem sigma_two : mixed.σ 2 = 2 := by
  apply mixed.sigma_eq_self_of_isGreatest
  refine ⟨Or.inr (Or.inr rfl), fun s hs ↦ ?_⟩
  rcases mem_cases hs with hI | rfl | rfl <;> first | linarith [hI.2] | norm_num

theorem endpoint_image :
    (fun s ↦ mixed.σ (mixed.σ s)) '' (mixed : Set ℝ) = Ico (-1) 0 ∪ {2} := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    rcases mem_cases hs with hI | rfl | rfl
    · rcases hI.2.lt_or_eq with h | rfl
      · have hL : s ∈ Ico (-1 : ℝ) 0 := ⟨hI.1,h⟩
        change mixed.σ (mixed.σ s) ∈ Ico (-1 : ℝ) 0 ∪ {2}
        rw [sigma_left hL,sigma_left hL]
        exact Or.inl hL
      · simp [sigma_zero,sigma_one]
    · simp [sigma_one,sigma_two]
    · simp [sigma_two]
  · rintro (h | h)
    · exact ⟨t,Or.inl ⟨h.1,h.2.le⟩,by simp [sigma_left h]⟩
    · exact ⟨0,Or.inl ⟨by norm_num,le_rfl⟩,by change mixed.σ (mixed.σ 0) = t; rw [sigma_zero,sigma_one]; exact (show t = 2 from h).symm⟩

theorem omitted :
    let E := (fun s ↦ mixed.σ (mixed.σ s)) '' (mixed : Set ℝ)
    (0 : ℝ) ∉ E ∧ (1 : ℝ) ∉ E := by
  dsimp only
  rw [endpoint_image]
  norm_num

/-- The dense side determines both data at zero; the jump determines the value at one. -/
theorem recover {x v w y p q : ℝ → ℝ}
    (hx : IsC2rd mixed x v w) (hy : IsC2rd mixed y p q)
    (hit : ∀ s ∈ mixed, x (mixed.σ (mixed.σ s)) = y (mixed.σ (mixed.σ s))) :
    x 0 = y 0 ∧ v 0 = p 0 ∧ x 1 = y 1 := by
  have hz : (0 : ℝ) ∈ mixed := Or.inl ⟨by norm_num,le_rfl⟩
  let W : Window mixed := ⟨-1,0,Or.inl ⟨le_rfl,by norm_num⟩,hz,by norm_num,
    by rw [sigma_zero,sigma_one]; norm_num⟩
  have hd : mixed.IsLeftDense 0 := by
    apply (mixed.isLeftDense_iff hz).mpr
    intro ε hε
    obtain ⟨s,hs,h⟩ := exists_between (max_lt (show (-1 : ℝ) < 0 by norm_num)
      (show 0 - ε < 0 by linarith))
    exact ⟨s,Or.inl ⟨(le_max_left _ _).trans hs.le,h.le⟩,
      (le_max_right _ _).trans_lt hs,h⟩
  obtain ⟨ex,ev⟩ := W.denseContact hx hy (fun s hs ↦ hit s hs.1) hd
    (show W.a < 0 by change (-1 : ℝ) < 0; norm_num)
    (show 0 ≤ W.d by change 0 ≤ mixed.σ (mixed.σ 0); rw [sigma_zero,sigma_one]; norm_num)
  exact ⟨ex,ev,by simpa [sigma_zero] using Window.jumpEq hx hy hz ex ev⟩

end TimeScale.Inequalities.Green650.Mixed659


