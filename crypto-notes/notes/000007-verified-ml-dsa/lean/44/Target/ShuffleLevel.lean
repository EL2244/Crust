import Target.ShuffleDef
import Target.RankWord
import Target.RedDef
import Target.ThinListDef
/-! The sizes of the explicit map. -/
namespace MlDsa.Target
open Skel Quant
open Cnt (Key)

instance : Ranked Ball := weighted 256 39 (by decide +kernel)
def trials : Nat := 2 ^ 914
/-- Each challenge has 2^40 cells of 2^24 slots. Sizes have the mean 63 · 2^18 and come from 704 bits and the thresholds τ. -/
def cells : Nat := 2 ^ 40
def depth : Nat := 2 ^ 24
instance : Nonempty (Fin cells) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
instance : NeZero cells := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
instance : NeZero depth := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
def Thresholds (τ : Nat → Nat) : Prop := Steps (binomial trials (63 * 2 ^ 18)) τ (62 * 2 ^ 18) (2 ^ 19 + 1) 704
/-- 5,248 rounds, and at most 132 steps. -/
noncomputable def small (τ : Nat → Nat) : Dist (Maps (Fin cells × Fin depth)) :=
  (drawn (C := Ball × Fin cells) 5248 131 (fromTable τ (62 * 2 ^ 18) (2 ^ 19 + 1) 704)).map regroup
/-- The thresholds, computed once. -/
def table : Array Nat := thresholds trials (63 * 2 ^ 18) (2 ^ 18) 704 722
def known (i : Nat) : Nat := table.getD (min i (2 * 2 ^ 18 + 1)) 0
end MlDsa.Target
