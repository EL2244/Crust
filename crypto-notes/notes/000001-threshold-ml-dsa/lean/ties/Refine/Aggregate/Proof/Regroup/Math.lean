import Aeneas
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.FieldInstances
import Refine.Aggregate.Proof.Table.MathPoints
namespace Refine.Aggregate.Load.Lanes
open Finset

abbrev V := Aggregate.Iop.Fields.E4

theorem twice (x : V) : x + x = 0 := CharTwo.add_self_eq_zero x

def bitW (w : ℕ → ℕ) (y : ℕ) : Bool := (w (y / 64)).testBit (y % 64)
noncomputable def mSum (n : ℕ) (w : ℕ → ℕ) (φ : ℕ → V) : V := ∑ y ∈ range (n * n), if bitW w y then φ y else 0

variable {n : ℕ} {w a b : ℕ → ℕ}

theorem mSum_congr (hn : n * n ≤ 256) (h : ∀ j < 4, w j = a j) (φ) : mSum n w φ = mSum n a φ :=
  sum_congr rfl fun y hy => by rw [bitW, bitW, h _ (by have := mem_range.1 hy; omega)]

theorem mSum_zero (hn : n * n ≤ 256) (h : ∀ j < 4, w j = 0) (φ) : mSum n w φ = 0 :=
  sum_eq_zero fun y hy => by rw [bitW, h _ (by have := mem_range.1 hy; omega)]; simp

theorem mSum_xor (hn : n * n ≤ 256) (h : ∀ j < 4, w j = a j ^^^ b j) (φ) : mSum n w φ = mSum n a φ + mSum n b φ := by
  rw [mSum, mSum, mSum, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [bitW, bitW, bitW, h _ (by have := mem_range.1 hy; omega), Nat.testBit_xor]
  cases (a (y / 64)).testBit (y % 64) <;> cases (b (y / 64)).testBit (y % 64) <;> simp [twice]

theorem mSum_flip (hn : n * n ≤ 256) {y : ℕ} (h : ∀ j < 4, w j = if j = y / 64 then a j ^^^ 2 ^ (y % 64) else a j) (φ) :
    mSum n w φ = mSum n a φ + if y < n * n then φ y else 0 := by
  rw [mSum_xor hn (a := a) (b := fun j => if j = y / 64 then 2 ^ (y % 64) else 0)
    (fun j hj => by rw [h j hj]; split_ifs <;> simp)]
  congr 1
  rw [mSum, ← sum_ite_eq' (range (n * n)) y φ |>.trans (by simp : _ = if y < n * n then φ y else 0)]
  refine sum_congr rfl fun z _ => ?_
  have : bitW (fun j => if j = y / 64 then 2 ^ (y % 64) else 0) z = decide (z = y) := by
    simp only [bitW]
    split_ifs with h1
    · rw [Nat.testBit_two_pow]; simp only [decide_eq_decide]; omega
    · simp only [Nat.zero_testBit]; symm; simp only [decide_eq_false_iff_not]; rintro rfl; exact h1 rfl
  simp [this]

noncomputable def rSum (F : ℕ → ℕ → V) (r0 sr c0 sc len : ℕ) : V := ∑ s ∈ range len, F (r0 + sr * s) (c0 + sc * s)

theorem mSum_rSum (G : ℕ → ℕ → ℕ → V) (r0 sr c0 sc len : ℕ) :
    mSum n w (fun y => rSum (fun r c => G r c y) r0 sr c0 sc len) = rSum (fun r c => mSum n w (G r c)) r0 sr c0 sc len := by
  simp only [mSum, rSum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

noncomputable def cw (n : ℕ) (φ : ℕ → V) (y : ℕ) : V :=
  if 256 ≤ y then ∑ i ∈ range n, φ ((n + 1) * i) else if y < n * n then φ y else 0
noncomputable def runW (n : ℕ) (f : ℕ → ℕ → ℕ → V) (r0 sr c0 sc len : ℕ) : V :=
  rSum (fun x y => f (x / n) (y / n) (x % n + n * (y % n))) r0 sr c0 sc len

theorem runW_block (hn : 0 < n) (f : ℕ → ℕ → ℕ → V) (x y q : ℕ) :
    runW n f (n * x) 1 (n * y) 1 (n * q) = ∑ k ∈ range q, cw n (f (x + k) (y + k)) 256 := by
  induction q with
  | zero => simp [runW, rSum]
  | succ q ih =>
    rw [sum_range_succ, ← ih]
    simp only [runW, rSum, Nat.mul_succ, sum_range_add, cw, le_refl, if_true]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have e : ∀ z, n * z + 1 * (n * q + i) = i + n * (z + q) := fun z => by ring
    simp only [e, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    congr 1 <;> ring

theorem type_lt (hn : 0 < n) (x y : ℕ) : x % n + n * (y % n) < n * n := by
  have h1 := Nat.mod_lt x hn
  have h2 := Nat.mod_lt y hn
  nlinarith

theorem sum_list_range {α : Type} [Inhabited α] (l : List α) (F : α → V) :
    (l.map F).sum = ∑ i ∈ range l.length, F l[i]! := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [List.getElem?_append_left (mem_range.1 hi)]
    · simp

end Refine.Aggregate.Load.Lanes
