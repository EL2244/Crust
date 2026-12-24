import Common.Laws
import Graupel.Proof.GateSpec
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Plan.Wit
open Finset Mldsa.LawG Mldsa.LawG.VG
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (bounds)
set_option maxRecDepth 100000

theorem values (c : ℝ) : bounds c 3 = 25 / 10 ^ 15 ∧ bounds c 4 = 28 / 10 ^ 12 ∧ bounds c 5 = 10273812 / 10 ^ 7 ∧
    bounds c 6 = 33195677938 / Rejection.natScale ∧ bounds c 8 = 34 / 10 ^ 12 ∧ bounds c 9 = 34 / 10 ^ 12 ∧ bounds c 10 = 34 / 10 ^ 12 ∧
    bounds c 12 = 34 / 10 ^ 12 ∧ bounds c 13 = 1 / 2 ^ 51 ∧ bounds c 14 = 1 / 2 ^ 35 := by
  simp only [bounds, Cof]; norm_num [Gate.consts]

end Graupel.Proof.Plan.Wit
