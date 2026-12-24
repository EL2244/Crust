import Refine.SeedEngineFirm.Statement.Prove
import Refine.SeedEngine.Proof.Ring.Base
/-! # The left factors of stars, by differences -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {R α : Type} [CommRing R]

/-- Lane b + i of the group of 256 that holds b, with its sign changed where it wraps. -/
def turned (x : List R) (b i : ℕ) : R := (if b % 256 + i < 256 then 1 else -1) * x.getD (b - b % 256 + (b + i) % 256) 0
/-- Group l, and then its negative. -/
def twice (x : List R) (l t : ℕ) : R := if t < 256 then x.getD (256 * l + t) 0 else -x.getD (256 * l + (t - 256)) 0
/-- The weights W less ζ times their turn. -/
def less (ζ : R) (W : ℕ → R) (i : ℕ) : R := if i = 0 then W 0 + ζ * W 255 else W i - ζ * W (i - 1)

theorem turned_twice (x : List R) (l : ℕ) {b i : ℕ} (hb : b < 256) (hi : i < 256) : turned x (256 * l + b) i = twice x l (b + i) := by
  rw [turned, twice, show (256 * l + b) % 256 = b by omega]
  split
  · rw [one_mul]; congr 1; omega
  · rw [neg_one_mul, show 256 * l + b - b + (256 * l + b + i) % 256 = 256 * l + (b + i - 256) by omega]
theorem less_sum (ζ : R) (W X : ℕ → R) (h : X 256 = -X 0) :
    ∑ i ∈ range 256, less ζ W i * X i = ∑ i ∈ range 256, W i * X i - ζ * ∑ i ∈ range 256, W i * X (i + 1) := by
  rw [sum_range_succ' _ 255, sum_range_succ' (fun i => W i * X i) 255, sum_range_succ (fun i => W i * X (i + 1)) 255, h]
  simp only [less, Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, sub_mul, sum_sub_distrib, mul_add, mul_sum, mul_assoc]
  ring
/-- The sum for lane b of group l, and past the group the negative of the first one. -/
def wound (W : ℕ → R) (x : List R) (l b : ℕ) : R := ∑ i ∈ range 256, W i * twice x l (b + i)
theorem wound_end (W : ℕ → R) (x : List R) (l : ℕ) : wound W x l 256 = -wound W x l 0 := by
  rw [wound, wound, ← sum_neg_distrib]
  exact sum_congr rfl fun i hi => by
    rw [twice, twice, if_neg (by omega), if_pos (by simpa using hi), Nat.add_sub_cancel_left, Nat.zero_add, mul_neg]
theorem wound_at (W : ℕ → R) (x : List R) (l : ℕ) {b : ℕ} (hb : b < 256) : wound W x l b = ∑ i ∈ range 256, W i * turned x (256 * l + b) i :=
  sum_congr rfl fun i hi => by rw [turned_twice x l hb (mem_range.1 hi)]
theorem less_wound (ζ : R) (W : ℕ → R) (x : List R) (l : ℕ) {b : ℕ} (hb : b < 256) :
    ∑ i ∈ range 256, less ζ W i * turned x (256 * l + b) i = wound W x l b - ζ * wound W x l (b + 1) := by
  rw [sum_congr rfl fun i hi => by rw [turned_twice x l hb (mem_range.1 hi)], less_sum ζ W (fun i => twice x l (b + i))
    (by rw [twice, twice, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, Nat.add_zero])]
  simp only [wound, Nat.add_assoc, Nat.add_comm 1]
theorem telescope (ζ : R) (L : ℕ → R) (n : ℕ) : ∑ b ∈ range n, ζ ^ b * (L b - ζ * L (b + 1)) = L 0 - ζ ^ n * L n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem sum_runs (l : List α) (f : α → ℕ → R) :
    ∑ k ∈ range (256 * l.length), l[k / 256]?.elim 0 (f · (k % 256)) = (l.map fun a => ∑ i ∈ range 256, f a i).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Nat.mul_succ, sum_range_add, List.map_append, List.sum_append, ← ih]
    congr 1
    · exact sum_congr rfl fun k hk => by rw [List.getElem?_append_left (by have := mem_range.1 hk; omega)]
    · simp only [List.map_singleton, List.sum_singleton]
      exact sum_congr rfl fun k hk => by
        have := mem_range.1 hk
        rw [show (256 * l.length + k) / 256 = l.length by omega, show (256 * l.length + k) % 256 = k by omega]; simp
theorem sum_kept (l : List α) (p : α → Prop) [DecidablePred p] (f : α → R) :
    ((l.filter (p ·)).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]

/-- Within a group of points the weight of a lane is ζ times that of the lane before. -/
theorem lane_step (y : Star) (w : List (Lam 17)) {k : ℕ} (h : (k + 1) % y.lin.length % 256 ≠ 0) : y.lane w (k + 1) = w.getD 0 0 * y.lane w k := by
  have e : (k + 1) % y.lin.length = k % y.lin.length + 1 ∧ (k + 1) / y.lin.length = k / y.lin.length := by
    rcases Nat.eq_zero_or_pos y.lin.length with z | z
    · simp [z]
    have n : ¬ y.lin.length ∣ k + 1 := fun d => h (by rw [Nat.mod_eq_zero_of_dvd d])
    have e2 : (k + 1) / y.lin.length = k / y.lin.length := by rw [Nat.succ_div, if_neg n, Nat.add_zero]
    have a := Nat.div_add_mod (k + 1) y.lin.length
    have b := Nat.div_add_mod k y.lin.length
    rw [e2] at a
    exact ⟨by omega, e2⟩
  rw [e.1] at h
  rw [Star.lane, Star.lane, Star.point, Star.point, e.1, e.2, show (k % y.lin.length + 1) / 256 = k % y.lin.length / 256 by omega,
    show (k % y.lin.length + 1) % 256 = k % y.lin.length % 256 + 1 by omega]
  ring

end Refine.SeedEngineFirm.Prove.Stars
