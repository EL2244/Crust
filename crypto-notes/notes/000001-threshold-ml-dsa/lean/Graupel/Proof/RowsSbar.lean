import Graupel.Proof.RowsField
import Graupel.Proof.RowsWitSpec
noncomputable section
namespace Graupel.Proof.Rows
open Finset Function

def root385 : PairRing := ⟨258881275476, 296689102883⟩
theorem zeta_eq : pairRoot = fun e => fast root385 9 (e % 385) := by
  have r : (⟨7, 1⟩ : PairRing) ^ (3 * 769 ^ 6 * 512) = root385 :=
    (fast_eq _ 70 _ (by norm_num)).trans (QuadraticAlgebra.ext (by decide +kernel) (by decide +kernel))
  have one : root385 ^ 385 = 1 := (fast_eq _ 9 _ (by norm_num)).trans (by decide +kernel)
  funext e
  rw [pairRoot, r, pow_mod_of_pow_eq_one one, fast_eq _ 9 _ (by omega)]
theorem delta_eq : pairDelta = 340837298064 := by rw [pairDelta, zeta_eq]; decide +kernel
theorem cofactor_eq : keyRowCofactor = 1335847 := by rw [keyRowCofactor, zeta_eq]; decide +kernel
theorem factor_eq : keyRowFactor = 117630092161 := by decide +kernel
theorem row_zero : ∀ i j, keyRowFactorAt i j 0 0 = Wit.rowZero i j := by
  unfold keyRowFactorAt; rw [delta_eq, cofactor_eq, factor_eq, zeta_eq]; decide +kernel
theorem Wit.lifts : Wit.Lifts := by
  rw [Wit.Lifts, delta_eq, zeta_eq, w_pow 512, omega7]; decide +kernel
end Graupel.Proof.Rows
