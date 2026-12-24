import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Refine.Aggregate.Proof.Rounds.MathLane
namespace Refine.Aggregate.Math.Keccak

theorem cell_cells (f : ℕ → ℕ → Lane) (x y : ℕ) : cell (cells f) x y = f (x % 5) (y % 5) := by
  rw [cell, lane_cells _ _ (by omega), show (x % 5 + 5 * (y % 5)) % 5 = x % 5 by omega,
    show (x % 5 + 5 * (y % 5)) / 5 = y % 5 by omega]
theorem rotateLeft_zero (w : Lane) : w.rotateLeft 0 = w := by
  ext i hi; simp [BitVec.getElem_rotateLeft]
theorem iota_eq (c : Lane) (A : State) : iota c A = A.setIfInBounds 0 (lane A 0 ^^^ c) := by
  rw [iota, set_eq, lane_eq A 0 (by omega)]
theorem lane_iota (c : Lane) (A : State) (l : ℕ) : lane (iota c A) l = if l = 0 then lane A 0 ^^^ c else lane A l := by
  rw [iota_eq, lane_setIfInBounds]
  by_cases h : l = 0
  · simp [h]
  · simp [h, Ne.symm h]
theorem offsets : offset 0 0 = 0 ∧ offset 1 0 = 1 ∧ offset 2 0 = 62 ∧ offset 3 0 = 28 ∧ offset 4 0 = 27 ∧
    offset 0 1 = 36 ∧ offset 1 1 = 44 ∧ offset 2 1 = 6 ∧ offset 3 1 = 55 ∧ offset 4 1 = 20 ∧
    offset 0 2 = 3 ∧ offset 1 2 = 10 ∧ offset 2 2 = 43 ∧ offset 3 2 = 25 ∧ offset 4 2 = 39 ∧
    offset 0 3 = 41 ∧ offset 1 3 = 45 ∧ offset 2 3 = 15 ∧ offset 3 3 = 21 ∧ offset 4 3 = 8 ∧
    offset 0 4 = 18 ∧ offset 1 4 = 2 ∧ offset 2 4 = 61 ∧ offset 3 4 = 56 ∧ offset 4 4 = 14 := by decide +kernel

def flat (A : State) (k : Lane) : State :=
  let c0 := lane A 0 ^^^ lane A 5 ^^^ lane A 10 ^^^ lane A 15 ^^^ lane A 20
  let c1 := lane A 1 ^^^ lane A 6 ^^^ lane A 11 ^^^ lane A 16 ^^^ lane A 21
  let c2 := lane A 2 ^^^ lane A 7 ^^^ lane A 12 ^^^ lane A 17 ^^^ lane A 22
  let c3 := lane A 3 ^^^ lane A 8 ^^^ lane A 13 ^^^ lane A 18 ^^^ lane A 23
  let c4 := lane A 4 ^^^ lane A 9 ^^^ lane A 14 ^^^ lane A 19 ^^^ lane A 24
  let d0 := c4 ^^^ c1.rotateLeft 1
  let d1 := c0 ^^^ c2.rotateLeft 1
  let d2 := c1 ^^^ c3.rotateLeft 1
  let d3 := c2 ^^^ c4.rotateLeft 1
  let d4 := c3 ^^^ c0.rotateLeft 1
  let b00 := lane A 0 ^^^ d0
  let b01 := (lane A 6 ^^^ d1).rotateLeft 44
  let b02 := (lane A 12 ^^^ d2).rotateLeft 43
  let b03 := (lane A 18 ^^^ d3).rotateLeft 21
  let b04 := (lane A 24 ^^^ d4).rotateLeft 14
  let b10 := (lane A 3 ^^^ d3).rotateLeft 28
  let b11 := (lane A 9 ^^^ d4).rotateLeft 20
  let b12 := (lane A 10 ^^^ d0).rotateLeft 3
  let b13 := (lane A 16 ^^^ d1).rotateLeft 45
  let b14 := (lane A 22 ^^^ d2).rotateLeft 61
  let b20 := (lane A 1 ^^^ d1).rotateLeft 1
  let b21 := (lane A 7 ^^^ d2).rotateLeft 6
  let b22 := (lane A 13 ^^^ d3).rotateLeft 25
  let b23 := (lane A 19 ^^^ d4).rotateLeft 8
  let b24 := (lane A 20 ^^^ d0).rotateLeft 18
  let b30 := (lane A 4 ^^^ d4).rotateLeft 27
  let b31 := (lane A 5 ^^^ d0).rotateLeft 36
  let b32 := (lane A 11 ^^^ d1).rotateLeft 10
  let b33 := (lane A 17 ^^^ d2).rotateLeft 15
  let b34 := (lane A 23 ^^^ d3).rotateLeft 56
  let b40 := (lane A 2 ^^^ d2).rotateLeft 62
  let b41 := (lane A 8 ^^^ d3).rotateLeft 55
  let b42 := (lane A 14 ^^^ d4).rotateLeft 39
  let b43 := (lane A 15 ^^^ d0).rotateLeft 41
  let b44 := (lane A 21 ^^^ d1).rotateLeft 2
  #v[(b00 ^^^ (~~~b01 &&& b02)) ^^^ k,
    b01 ^^^ (~~~b02 &&& b03),
    b02 ^^^ (~~~b03 &&& b04),
    b03 ^^^ (~~~b04 &&& b00),
    b04 ^^^ (~~~b00 &&& b01),
    b10 ^^^ (~~~b11 &&& b12),
    b11 ^^^ (~~~b12 &&& b13),
    b12 ^^^ (~~~b13 &&& b14),
    b13 ^^^ (~~~b14 &&& b10),
    b14 ^^^ (~~~b10 &&& b11),
    b20 ^^^ (~~~b21 &&& b22),
    b21 ^^^ (~~~b22 &&& b23),
    b22 ^^^ (~~~b23 &&& b24),
    b23 ^^^ (~~~b24 &&& b20),
    b24 ^^^ (~~~b20 &&& b21),
    b30 ^^^ (~~~b31 &&& b32),
    b31 ^^^ (~~~b32 &&& b33),
    b32 ^^^ (~~~b33 &&& b34),
    b33 ^^^ (~~~b34 &&& b30),
    b34 ^^^ (~~~b30 &&& b31),
    b40 ^^^ (~~~b41 &&& b42),
    b41 ^^^ (~~~b42 &&& b43),
    b42 ^^^ (~~~b43 &&& b44),
    b43 ^^^ (~~~b44 &&& b40),
    b44 ^^^ (~~~b40 &&& b41)]
theorem round_eq_flat (A : State) (k : Lane) : round A k = flat A k := by
  refine lane_ext fun l hl => ?_
  rw [round, lane_iota]
  interval_cases l <;>
  · simp only [chi, pi, rho, theta, lane_cells, cell_cells, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceLT, OfNat.ofNat_ne_zero, one_ne_zero, if_true, if_false, offsets, rotateLeft_zero,
      Nat.zero_mod, Nat.zero_div, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    simp only [parity, cell, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.zero_mod, Nat.zero_add, Nat.mul_zero,
      Nat.add_zero, Nat.mul_one]
    rfl
def RC : List Lane :=
  [0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808a#64, 0x8000000080008000#64,
   0x000000000000808b#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64,
   0x000000000000008a#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000a#64,
   0x000000008000808b#64, 0x800000000000008b#64, 0x8000000000008089#64, 0x8000000000008003#64,
   0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800a#64, 0x800000008000000a#64,
   0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64]
theorem constants_eq : (List.range 24).map constant = RC := by decide +kernel
theorem keccakP_eq (n : ℕ) (h : n ≤ 24) (A : State) : keccakP n A = (RC.drop (24 - n)).foldl round A := by
  rw [keccakP, ← constants_eq, ← List.map_drop, List.range_eq_range', List.drop_range', Nat.zero_add, Nat.mul_one,
    show 24 - (24 - n) = n by omega]
end Refine.Aggregate.Math.Keccak
