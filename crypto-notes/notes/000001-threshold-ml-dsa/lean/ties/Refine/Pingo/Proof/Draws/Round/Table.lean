import Refine.Pingo.Proof.Draws.Wide
import Refine.Glaze.Proof.Game.Laws.Words
import Refine.Pingo.Proof.Squares.Words
import Refine.Glaze.Proof.Fixed
/-! # The table of the rounding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Rn
open Refine.Glaze.Normal (mass)
open Rust.Scalar

theorem mono : Monotone mass := fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
theorem mirror (j : ℕ) (h : j ≤ 447) : mass j + mass (447 - j) = mass 448 := by
  unfold mass
  generalize nats glaze.tables.ROUND.val = R
  rw [show 448 + 1 = j + 1 + (447 - j + 1) by omega, Finset.sum_range_add _ (j + 1), ← Finset.sum_range_reflect _ (447 - j + 1), Nat.add_right_inj]
  refine Finset.sum_congr rfl fun y hy => ?_
  have := Finset.mem_range.1 hy
  congr 1; omega
theorem mass_zero : mass 12 = 0 := by unfold mass glaze.tables.ROUND; decide +kernel
theorem mass_all : mass 435 = mass 448 := by have := mirror 12 (by omega); rwa [mass_zero, Nat.zero_add] at this
theorem mass_pos : 0 < mass 223 := by unfold mass glaze.tables.ROUND; decide +kernel
theorem count_iff {S : ℕ → ℕ} (hS : Monotone S) (x n : ℕ) : (List.range n).countP (S · ≤ x) ≤ n ∧
    ∀ j < n, (S j ≤ x ↔ j < (List.range n).countP (S · ≤ x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases c : S n ≤ x
    · have e : (List.range n).countP (S · ≤ x) = n := by
        rw [List.countP_eq_length.2 fun j hj => decide_eq_true ((hS (List.mem_range.1 hj).le).trans c), List.length_range]
      simp only [e, c, decide_true, if_true]
      exact ⟨le_rfl, fun j hj => ⟨fun _ => hj, fun _ => (hS (by omega)).trans c⟩⟩
    · simp only [c, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact ih.2 j h
      · exact ⟨fun h => absurd h c, fun h => absurd h (by omega)⟩

/-- The table of the model at a word. -/
def tab (u : ℕ) : Option ℤ := JointTest.table (.ofNat _ u)
/-- The count that the code forms. -/
def under (u : ℕ) : ℕ := (List.range 212).countP fun i => mass (224 + i) ≤ if u < mass 223 then mass 448 - 1 - u else u
theorem tab_eq (u : ℕ) (hu : u < 2 ^ 128) : under u ≤ 212 ∧
    tab u = if under u < 212 then some (if u < mass 223 then -(under u : ℤ) else under u) else none := by
  have t := Glaze.Play.table_eq (.ofNat (2 ^ 128) u)
  have v : (Fin.ofNat (2 ^ 128) u).val = u := Nat.mod_eq_of_lt hu
  rw [v] at t
  rw [tab, t]
  clear t v
  obtain ⟨p1, p2⟩ := count_iff mono u 449
  obtain ⟨q1, q2⟩ := count_iff (S := fun i => mass (224 + i)) (fun _ _ h => mono (by omega)) (if u < mass 223 then mass 448 - 1 - u else u) 212
  change under u ≤ 212 at q1
  change ∀ j < 212, (_ ↔ j < under u) at q2
  refine ⟨q1, ?_⟩
  dsimp only
  generalize (List.range 449).countP (mass · ≤ u) = p at p1 p2
  generalize under u = y at q1 q2
  have z := mass_zero
  have a := mass_all
  have mi := mirror
  generalize mass = M at *
  by_cases c : u < M 223
  · simp only [c, if_true] at q2 ⊢
    have h1 := (p2 12 (by omega)).1 (by omega)
    have h2 : ¬ 223 < p := fun h => by have := (p2 223 (by omega)).2 h; omega
    have key : ∀ i < 212, (i < y ↔ i < 224 - p) := fun i hi => by
      have m := mi (223 - i) (by omega)
      rw [show 447 - (223 - i) = 224 + i by omega] at m
      have b := p2 (223 - i) (by omega)
      have m0 := mi 223 (by omega)
      rw [← q2 i hi]; constructor
      · intro h; have : ¬ 223 - i < p := fun h' => by have := b.2 h'; omega
        omega
      · intro h; have : ¬ M (223 - i) ≤ u := fun h' => by have := b.1 h'; omega
        omega
    have e : y = 224 - p := by
      have := key (224 - p) (by omega); have := key y
      rcases Nat.lt_trichotomy y (224 - p) with h | h | h <;> omega
    rw [if_pos (show p < 449 by omega), if_pos (show y < 212 by omega)]; exact congrArg some (by omega)
  · simp only [c, if_false] at q2 ⊢
    have h1 := (p2 223 (by omega)).1 (by omega)
    have key : ∀ i < 212, (i < y ↔ 224 + i < p) := fun i hi => by rw [← q2 i hi, ← p2 (224 + i) (by omega)]
    by_cases d : u < M 448
    · have h2 : ¬ 435 < p := fun h => by have := (p2 435 (by omega)).2 h; omega
      have e : y = p - 224 := by
        have := key (p - 224) (by omega); have := key y
        rcases Nat.lt_trichotomy y (p - 224) with h | h | h <;> omega
      rw [if_pos (show p < 449 by omega), if_pos (show y < 212 by omega)]; exact congrArg some (by omega)
    · have h2 := (p2 448 (by omega)).1 (by omega)
      have := key 211 (by omega)
      rw [if_neg (show ¬ p < 449 by omega), if_neg (show ¬ y < 212 by omega)]

/-- x holds the running sums, with the top bit of each word turned. -/
def IsRounder (x : round.Rounder) : Prop := x.below.val = mass 223 ∧ x.all.val = mass 448 ∧ ∀ i < 212,
  (x.high.val[i]!).val = (mass (224 + i) / 2 ^ 64 : ℕ) - 2 ^ 63 ∧ (x.low.val[i]!).val = (mass (224 + i) % 2 ^ 64 : ℕ) - 2 ^ 63
theorem PLACES_val : round.PLACES.val = 212 := by simp [round.PLACES]
theorem TOP_eq : round.TOP = ok 9223372036854775808#u64 := by unfold round.TOP; rfl
theorem flip (w : U64) : (UScalar.hcast .I64 (w ^^^ 9223372036854775808#u64)).val = w.val - 2 ^ 63 := by
  have h : w.bv.toNat < 2 ^ 64 := w.bv.isLt
  have e : (w ^^^ 9223372036854775808#u64).val = if w.val < 2 ^ 63 then w.val + 2 ^ 63 else w.val - 2 ^ 63 := by
    show (w.bv ^^^ 9223372036854775808#64).toNat = if w.bv.toNat < _ then w.bv.toNat + _ else w.bv.toNat - _
    rw [BitVec.toNat_xor]
    generalize w.bv.toNat = n at h
    show n ^^^ 2 ^ 63 = _
    have t := Nat.testBit_two_pow_add_eq
    split
    · next c => rw [Nat.xor_comm, ← Nat.two_pow_add_eq_or_of_lt c 1 |>.trans (by rw [Nat.mul_one]) |>.symm.symm |> fun e => (by
        rw [Nat.add_comm]
        refine Nat.eq_of_testBit_eq fun i => ?_
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases k : 63 = i
        · subst k; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow c]; simp
        · rcases Nat.lt_or_gt_of_ne k with k' | k'
          · rw [Nat.testBit_lt_two_pow (c.trans_le (Nat.pow_le_pow_right (by norm_num) k'.le)),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2 ^ 63 + n < 2 ^ 64 by omega) (Nat.pow_le_pow_right (by norm_num) k'))]; simp [k]
          · rw [Nat.testBit_two_pow_add_gt k']; simp [k] : n + 2 ^ 63 = 2 ^ 63 ^^^ n)]
    · next c =>
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 ^ 63 + m := ⟨n - 2 ^ 63, by omega⟩
      have hm : m < 2 ^ 63 := by omega
      rw [Nat.add_sub_cancel_left]
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases k : 63 = i
      · subst k; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]; simp
      · rcases Nat.lt_or_gt_of_ne k with k' | k'
        · rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) k'.le)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) k'))]; simp [k]
        · rw [Nat.testBit_two_pow_add_gt k']; simp [k]
  have h' : w.val < 2 ^ 64 := h
  rw [UScalar.hcast_val_eq, e]
  show Int.bmod _ (2 ^ 64) = _
  split
  · rw [Int.bmod_def]; push_cast; split <;> omega
  · rw [Int.bmod_def]; split <;> omega
end Rn

end Refine.Pingo
