import Target.Terms
import Orc.RunOut
import Basic.Numbers
/-! Sizes and chances. -/
namespace MlDsa.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open Problems (Y Env Mat Sb Sol unifT matLaw flatT)
open FinSum (univ card)
open Modular (Fq)

attribute [local irreducible] List.finRange

theorem chal_eq (xa) (sb : Sb) (y : Y) : Env.chal ⟨xa, sb⟩ y = chal (sb (cut y)) := by
  have e : (fun i : Fin 64 => Fin.ofNat 256 (((Problems.bytesOf y).take 64).getD i 0)) = cut y := funext fun i => by
    have := i.isLt
    refine Fin.ext ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt this, ← List.getD_eq_getElem?_getD,
      Problems.PF.bytesOf_getD y (Nat.lt_of_lt_of_le this (by decide))]
    exact Nat.mod_eq_of_lt (Fin.isLt _)
  unfold Env.chal Env.sib
  dsimp only
  rw [e]
  rfl
theorem out_rare : (unifT Str).Pr (fun s => decide (¬ Fills s)) ≤ 1 / 2 ^ 528 := by
  refine Rat.le_trans (le_of_eq' ?_) Orc.ball_short_le
  unfold Dist.Pr
  rw [← Orc.unifT_bytes]
  exact Dist.E_congr _ fun s => congrArg ind (decide_eq_decide.2 Nat.not_le)
theorem card_bytes (n : Nat) : card (Fin n → Fin 256) = 256 ^ n := by rw [FinSum.card_fun, FinSum.card_fin, FinSum.card_fin]
attribute [local irreducible] card
theorem card_key : (card Key : Rat) = 2 ^ 512 := by rw [card_bytes]; decide +kernel
end MlDsa.Target
