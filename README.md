# Propagation of contact between lower and upper solutions on time scales

John M. Davis · December 11, 2026

[Paper (PDF)](paper/barrier-contact.pdf) · [LaTeX source](paper/barrier-contact.tex) · [Axiom audit](audit.txt)

BarrierContact659.lean proves equality throughout the closed boundary interval for ordered lower and upper solutions having equal value and velocity at a point in [a, sigma(b)]. UniqueIVPs is the hypothesis of two-sided initial-value uniqueness on smaller equation windows. The proof imports the accompanying Theorem 6.54 and uses the ambient AFTS derivatives throughout.

Mixed659.lean computes the exact double-jump image on [-1,0] ∪ {1,2} and recovers the missing values for two functions with ambient IsC2rd witnesses.

Build with Lean 4.36.0 from the repository root.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The Lake configuration pins AFTS to `28a1f47482f58a00d91088b7914eacc8bb51e6c1`.
The included 6.50 modules provide the Green kernel, integration on the jump
graph, and compact-image Schauder. The five finite-dimensional Brouwer
dependency modules are from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c);
their MIT license is included in `FixedPointTheorems/`.

## Licenses

Original Lean code is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt). The paper and its LaTeX source are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The bundled Brouwer modules retain their [MIT license](FixedPointTheorems/LICENSE).
