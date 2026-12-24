import Target.ShuffleDef
import Target.RankWord
import Target.RedDef
import Target.ThinListDef
/-! The sizes of the explicit map. -/
namespace MlDsa.Target
open Skel Quant
open Cnt (Key)

instance : Ranked Ball := weighted 256 60 (by decide +kernel)
def trials : Nat := 2 ^ 1554
/-- Each challenge has 2^231 cells of 2^25 slots. Sizes have the mean 63 · 2^19 and come from 1088 bits and the thresholds τ. -/
def cells : Nat := 2 ^ 231
def depth : Nat := 2 ^ 25
instance : Nonempty (Fin cells) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
instance : NeZero cells := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance : NeZero depth := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
def Thresholds (τ : Nat → Nat) : Prop := Steps (binomial trials (63 * 2 ^ 19)) τ (62 * 2 ^ 19) (2 ^ 20 + 1) 1088
/-- 6,720 rounds, and at most 209 steps. -/
noncomputable def small (τ : Nat → Nat) : Dist (Maps (Fin cells × Fin depth)) :=
  (drawn (C := Ball × Fin cells) 6720 208 (fromTable τ (62 * 2 ^ 19) (2 ^ 20 + 1) 1088)).map regroup
/-- The thresholds, computed once. -/
def table : Array Nat := thresholds trials (63 * 2 ^ 19) (2 ^ 19) 1088 1107
def known (i : Nat) : Nat := table.getD (min i (2 * 2 ^ 19 + 1)) 0
end MlDsa.Target
