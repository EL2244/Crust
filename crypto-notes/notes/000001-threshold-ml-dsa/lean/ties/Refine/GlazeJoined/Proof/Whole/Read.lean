import Refine.GlazeJoined.Proof.Commit.Finish
import Refine.GlazeJoined.Proof.Soft
/-! # Reading back what was written -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)

/-- The bits of B from place a on are v. -/
def Says (B : Bytes) (a : ℕ) (v : List Bool) : Prop := a + v.length ≤ 8 * B.length ∧ ∀ i < v.length, (number B).testBit (a + i) = v.getD i false
variable {B : Bytes} {a : ℕ}
theorem Says.split {u v : List Bool} (h : Says B a (u ++ v)) : Says B a u ∧ Says B (a + u.length) v := by
  obtain ⟨h1, h2⟩ := h
  rw [List.length_append] at h1 h2
  refine ⟨⟨by omega, fun i hi => ?_⟩, by omega, fun i hi => ?_⟩
  · rw [h2 i (by omega), List.getD_append _ _ _ _ hi]
  · rw [add_assoc, h2 _ (by omega), List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
theorem bits_len (x n : ℕ) : (integerToBits x n).length = n := by simp [integerToBits]
theorem Says.bits {x n : ℕ} (h : Says B a (integerToBits x n)) (hx : x < 2 ^ n) : bits B n a = some (x, a + n) := by
  obtain ⟨h1, h2⟩ := h
  rw [bits_len] at h1 h2
  rw [Glaze.Argument.bits, if_pos h1]
  congr 2
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < n
  · rw [add_comm, h2 i hi]; simp [integerToBits, hi, Nat.testBit_eq_decide_div_mod_eq]
  · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp [hi]
theorem soft_at {α : Type} {p : Glaze.Argument.Reads α} {d x : α} {b : ℕ} (h : p a = some (x, b)) : soft p d (some a) = (x, some b) := by simp [soft, h]
theorem Says.readN {x n : ℕ} (h : Says B a (integerToBits x n)) (hx : x < 2 ^ n) : readN B n (some a) = (x, some (a + n)) := soft_at (h.bits hx)
theorem Says.softs {α : Type} (p : Soft α) (enc : α → List Bool) (l : List α)
    (hp : ∀ x ∈ l, ∀ a, Says B a (enc x) → p (some a) = (x, some (a + (enc x).length))) (h : Says B a (l.flatMap enc)) {n : ℕ} (hn : n = l.length) :
    softs n p (some a) = (l, some (a + (l.flatMap enc).length)) := by
  subst hn
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at h ⊢
    rw [List.length_append, List.length_singleton, softs_succ, ih (fun y m => hp y (by simp [m])) h.split.1, hp x (by simp) _ h.split.2,
      List.length_append, add_assoc]
theorem val_lt (x : F) : x.val < 2 ^ 44 := (ZMod.val_lt x).trans (by decide)
theorem Says.readF {V : List F} (h : Says B a (bitsF V)) {n : ℕ} (hn : n = V.length) : readF B n (some a) = (V, some (a + (bitsF V).length)) :=
  h.softs _ _ V (fun x _ a h => soft_at (by
    show (Glaze.Argument.bits B 44 a).bind _ = _
    rw [h.bits (val_lt x), bits_len]
    simp only [Option.bind_some, if_pos (ZMod.val_lt x), ZMod.natCast_zmod_val]; rfl)) hn
theorem Says.readB {v : Bytes} (h : Says B a (bytesToBits v)) {n : ℕ} (hn : n = v.length) : readB B n (some a) = (v, some (a + (bytesToBits v).length)) := by
  rewrite [Fips204.bytesToBits_form] at h ⊢
  exact h.softs _ _ v (fun x _ a h => soft_at (by
    show (Glaze.Argument.bits B 8 a).bind _ = _
    rw [h.bits x.isLt, bits_len]
    exact congrArg (fun y => some (y, a + 8)) (Fin.ext (Nat.mod_eq_of_lt x.isLt)))) hn
theorem bitsF_flat (q : List (List F)) : bitsF q.flatten = q.flatMap bitsF := by
  induction q with
  | nil => rfl
  | cons x q ih => rw [List.flatten_cons, bitsF_append, ih, List.flatMap_cons]
theorem bytes_flat {α : Type} (q : List α) (f : α → Bytes) : bytesToBits (q.flatMap f) = (q.map f).flatMap bytesToBits := by
  induction q with
  | nil => exact Fips204.bytesToBits_form _
  | cons x q ih => rw [List.flatMap_cons, bytesToBits_append, ih, List.map_cons, List.flatMap_cons]

/-! ## The bytes of a string of bits, with zero bytes after them -/
theorem integer_bit (y : List Bool) (i : ℕ) : (bitsToInteger y).testBit i = y.getD i false := by
  induction y generalizing i with
  | nil => simp [bitsToInteger]
  | cons b y ih =>
    have e : bitsToInteger (b :: y) = 2 * bitsToInteger y + b.toNat := by rewrite [Fips204.bitsToInteger_fun]; rfl
    cases i with
    | zero => rw [e, Nat.testBit_zero]; cases b <;> simp <;> omega
    | succ i => rw [e, Nat.testBit_succ, List.getD_cons_succ, ← ih]; congr 1; cases b <;> simp <;> omega
theorem spelled (y : List Bool) (k i : ℕ) : (number (bitsToBytes y ++ zeros k)).testBit i = y.getD i false := by
  rw [zeros, number_zeros, Glaze.Argument.number_bit]
  by_cases h : i / 8 < (y.length + 7) / 8
  · rw [List.getD_eq_getElem _ _ (by simpa [bitsToBytes] using h)]
    simp only [bitsToBytes, List.getElem_map, List.getElem_range, Fin.val_ofNat]
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, integer_bit, decide_eq_true (Nat.mod_lt i (by norm_num)), Bool.true_and]
    simp only [Fips204.part, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (Nat.mod_lt i (show 0 < 8 by norm_num)), Nat.div_add_mod]
  · rw [List.getD_eq_default _ _ (by simp [bitsToBytes]; omega), List.getD_eq_default _ _ (by omega)]; simp
theorem bytes_len (y : List Bool) : (bitsToBytes y).length = (y.length + 7) / 8 := by simp [bitsToBytes]
theorem says_all (y : List Bool) (k n : ℕ) (h : y.length + n ≤ 8 * ((y.length + 7) / 8 + k)) :
    Says (bitsToBytes y ++ zeros k) 0 (y ++ .replicate n false) := by
  refine ⟨by simpa [bytes_len, zeros] using h, fun i _ => ?_⟩
  rw [zero_add, spelled]
  by_cases q : i < y.length
  · rw [List.getD_append _ _ _ _ q]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem ended (y : List Bool) (k a : ℕ) (h : y.length ≤ a) (e : (a + 7) / 8 = (y.length + 7) / 8 + k) : Ended (bitsToBytes y ++ zeros k) (some a) :=
  ⟨a, rfl, by simpa [bytes_len, zeros] using e, Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_div_two_pow, spelled, List.getD_eq_default _ _ (by omega), Nat.zero_testBit]⟩
theorem zero_bits (n : ℕ) : bytesToBits (zeros n) = .replicate (8 * n) false := by
  induction n with
  | zero => exact Fips204.bytesToBits_form _
  | succ n ih => rw [zeros, List.replicate_succ, bytesToBits, List.flatMap_cons, ← bytesToBits, ← zeros, ih, Nat.mul_succ, add_comm, List.replicate_add, integerToBits]; rfl

end Refine.GlazeJoined.Whole
