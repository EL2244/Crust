import Graupel.Proof.SignCoreFlag
import Graupel.Proof.SignWitLaw
import Shared.Games.Gadget.SmGadgetGraupel
noncomputable section
namespace Graupel.Proof.Sign.Wit
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Figures (gaussAt)

def unit : Pair := (fun i => if i = 0 then 1 else 0, 0)
theorem part_unit (j : Fin 5) (e : Fin 256) : part unit.1 j e = if j = 0 ∧ e = 0 then 1 else 0 :=
  if_congr ((finProdFinEquiv.apply_eq_iff_eq (y := (0, 0))).trans Prod.mk_inj) rfl rfl
theorem times_unit (a : Fin 256 → ℤ) (j k) : polyMul a (part unit.1 j) k = if j = 0 then a k else 0 := by
  simp only [polyMul, part_unit]; by_cases h : j = 0 <;> simp [h]
theorem tested_unit : KeyTest unit := by
  have c (j : Fin 5) : polyConj (part unit.1 j) = part unit.1 j := funext fun m => by
    simp only [polyConj, part_unit]; by_cases h : m = 0 <;> simp [h]
  have p (k) : correlation 1 36 unit unit k = if k = 0 then 1 else 0 := by
    have z (j : Fin 6) : polyMul (part unit.2 j) (polyConj (part unit.2 j)) k = 0 := by simp [polyMul, part, unit]
    simp [correlation, c, times_unit, z, part_unit]
  have z : sideSum (correlation 1 36 unit unit · ^ 2) = 0 :=
    sum_eq_zero fun i hi => by rw [p, if_neg fun e => by simp [e] at hi]; rfl
  rw [KeyTest, z, p]; norm_num
theorem unit_keyed : unit ∈ testedKey.support := (given_mem some_pass _).2
  ⟨tested_unit, mem_stockKey.2 ⟨fun i => by simp only [unit]; split_ifs <;> norm_num, fun _ => by simp [unit]⟩⟩
end Graupel.Proof.Sign.Wit
