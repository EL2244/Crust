import Ml87.Glaze.Common.Smoothing.Proof.Defs
import Ml87.Glaze.Rime.Proof.Lemmas.Gadget.Fresh
-- A copy of `Rime.Proof.Lemmas.Smoothing.Defs`, cut to what is used here, with no constant changed.
namespace Rime.Lemmas.Smoothing
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul toPoly)

noncomputable abbrev ψ : AddChar Fq ℂ := ZMod.stdAddChar

open Classical in
noncomputable def subSum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Fq → ℝ)
    (W : Submodule Fq (ι → Fq)) (c : ι → Fq) : ℝ :=
  ∑ x ∈ univ.filter (fun x : ι → Fq => x ∈ W), ∏ i, f (x i + c i)

def IJ (J : Finset (Fin 256)) : Submodule Fq Rq where
  carrier := {x | ∀ j ∈ J, ∑ i : Fin 256, x i * Common.Smoothing.root j ^ (i : ℕ) = 0}
  add_mem' := by
    intro a b ha hb j hj
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha j hj, hb j hj, add_zero]
  zero_mem' := by intro j _; simp
  smul_mem' := by
    intro c x hx j hj
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx j hj, mul_zero]

noncomputable def SJ (f : Fq → ℝ) (J : Finset (Fin 256)) : ℝ := subSum f (IJ J) 0

end Rime.Lemmas.Smoothing
