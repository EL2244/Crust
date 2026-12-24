import SelfTarget.ShuffleDef
import SelfTarget.RedDef
import SelfTarget.ThinListDef
/-! The sizes of the explicit map. -/
namespace Threshold.Target
open Skel Quant
open Cnt (Key)

/-- The mean size is 1 + 1/t times the mean number of keys for a challenge, and the rows are a little more. -/
def meanOf (a b t : Nat) : Nat := a / b + 1 + (a / b + 1) / t
noncomputable def mean (t : Nat) : Nat := meanOf (MM.card Key) (MM.card Ball) t
def trials : Nat := 2 ^ 1554
/-- Each challenge has 2^231 cells of 2^25 slots. Sizes have the mean 63 · 2^19 and come from 1088 bits and the thresholds τ. -/
def cells : Nat := 2 ^ 231
def depth : Nat := 2 ^ 25
instance : Nonempty (Fin cells) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
instance : NeZero depth := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
def Thresholds (τ : Nat → Nat) : Prop := Steps (binomial trials (63 * 2 ^ 19)) τ (62 * 2 ^ 19) (2 ^ 20 + 1) 1088
/-- 6,720 rounds, and at most 209 steps. -/
noncomputable def small (τ : Nat → Nat) : Dist (Maps (Fin cells × Fin depth)) :=
  (drawn (C := Ball × Fin cells) 6720 208 (fromTable τ (62 * 2 ^ 19) (2 ^ 20 + 1) 1088)).map regroup
/-- The thresholds, computed once. -/
def known : Nat → Nat := listed trials (63 * 2 ^ 19) (2 ^ 19) 1088 1107
end Threshold.Target
