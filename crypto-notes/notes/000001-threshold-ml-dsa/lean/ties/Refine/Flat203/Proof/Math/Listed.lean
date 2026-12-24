import Refine.Flat203.Statement.Registration
/-! # The rows and the digests of tree 0 -/
noncomputable section
namespace Refine.Flat203.Reg
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Flat Refine.Registration
open Aggregate.Registered (pointQ pointP)
open Aggregate.Flat (p)

/-- The value at position x of column a, which has len coefficients. -/
def valueAt (len : ℕ) (col : ℕ → ℕ → ℕ) (a x : ℕ) : ℕ :=
  if x < 8192 * 1023 then
    if a < 148 then (∑ z ∈ range len, (col a z : ZMod 8380417) * pointQ x ^ z).val
    else (∑ z ∈ range len, (col a z : ZMod p) * pointP x ^ z).val
  else 0
/-- Bit k of a row with the fields v, and the words of that row. -/
def bitOf (v : ℕ → ℕ) (k : ℕ) : Bool :=
  if k < 3404 then (v (k / 23)).testBit (k % 23) else k < 8652 && (v (148 + (k - 3404) / 41)).testBit ((k - 3404) % 41)
@[inherit_doc bitOf]
def packRow (v : ℕ → ℕ) : List Word :=
  (List.range 136).map fun j => .ofNat _ (∑ b ∈ range 64, if bitOf v (64 * j + b) then 2 ^ b else 0)
/-- The modulus of column a. -/
def modOf (a : ℕ) : ℕ := if a < 148 then 8380417 else p

theorem valueAt_lt (len col a x) : valueAt len col a x < modOf a := by
  unfold valueAt modOf
  split_ifs
  · exact ZMod.val_lt _
  · exact ZMod.val_lt _
  · norm_num
  · norm_num
theorem columnOf_lt (T keys a z) : columnOf T keys a z < modOf a := by
  unfold columnOf modOf
  dsimp only
  split_ifs <;> exact ZMod.val_lt _
theorem leaf_eq (T keys n x) :
    ((listOf keys).listed (pairsOf T)).leaf n x = packRow fun a => valueAt (2 ^ (n + 6)) (columnOf T keys) a x := by
  refine List.map_congr_left fun j _ => congrArg _ (sum_congr rfl fun b _ => if_congr ?_ rfl rfl)
  generalize 64 * j + b = k
  by_cases hx : x < 8192 * 1023
  · simp only [hx, true_and, Aggregate.Registered.Keys.bit, bitOf, valueAt, if_true]
    by_cases hk : k < 3404
    · have : k / 23 < 148 := by omega
      simp only [hk, this, if_true, columnOf, ZMod.natCast_zmod_val]
    · by_cases h2 : k < 8652
      · have e : (148 + (k - 3404) / 41 < 212) = ((k - 3404) / 41 < 64) := propext (by omega)
        simp only [hk, if_false, columnOf, ZMod.natCast_zmod_val, Nat.not_lt.2 (Nat.le_add_right 148 _), Nat.add_sub_cancel_left, e]
      · simp [hk, h2]
  · simp [hx, bitOf, valueAt]

end Refine.Flat203.Reg
