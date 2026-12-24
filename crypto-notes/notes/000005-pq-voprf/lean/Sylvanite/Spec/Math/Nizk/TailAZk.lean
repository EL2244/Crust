import Sylvanite.Spec.Lemmas.Math.Nizk.TailAZk
/-!
Zero knowledge of the oracle proof with tail A.
-/
open Polynomial Finset ENNReal
namespace Sylvanite.Nizk
open TailA ZkA TailBZk Privacy
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Fintype F] [Fintype K] [Fintype X] [Nonempty X] [Inhabited X] {m k l η e nz g : ℕ}
  {T : TailA F K St X m k l η e nz}

/-- Tail A is zero knowledge given `z`. The simulator commits to the zero table and sets
`U₀[0] + U₁[1]` to the batched target. `δr` bounds the failure of the sampler for `r_j`. -/
noncomputable def TailA.hvzk (wf : T.Wf g) {δr : ℝ≥0∞}
    (hfail : Pr (U X) (fun x => T.decr x = none) ≤ δr) :
    Hvzk T.iop (fun _ _ => True) (fun st W x => T.front.proj st x W) l
      (T.μ * (δr + 2 / Fintype.card K) + (2 * T.μ - 2 : ℕ) / (Fintype.card K : ℝ≥0∞))
      ((Fintype.card F : ℝ≥0∞) ^ m)⁻¹ ((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ where
  good := Good T
  sim st z xs S := (U (Coins F K m k l η)).map
    (gview T st z 0 (T.formT st (xs.getD 1 default) (T.chalγ xs) z) xs S)
  rare := rare wf hfail
  same _ W _ _ _ hl hg hS := same wf hl hg hS W
  hidden _ W _ _ _ v ℓ _ hl hg hS hi hiS := hidden wf hl hg hS W hi hiS v ℓ
  fresh := fresh

end Sylvanite.Nizk
