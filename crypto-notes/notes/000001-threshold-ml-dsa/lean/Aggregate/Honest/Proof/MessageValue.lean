import Aggregate.Honest.Proof.TableValue
import Aggregate.Honest.Statement.MessageValue
import Aggregate.Outer.Statement.MessageClaim
/-! # The weights of the bits of messages -/
open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.MessageClaim

open Finset

namespace Aggregate.Honest.Value

open Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie

theorem leNat_eq (c : List (Fin 256)) : leNat c = ∑ i ∈ range c.length, (c.getD i 0).val * 256 ^ i := by
  induction c with
  | nil => simp [leNat]
  | cons b l ih =>
    rw [leNat, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem chunks_eq (n : ℕ) (m : List (Fin 256)) (h : m.length ≤ n) : chunks n m = chunks8 m := by
  induction n generalizing m with
  | zero => obtain rfl : m = [] := List.length_eq_zero_iff.1 (by omega); simp [chunks, chunks8]
  | succ n ih =>
    cases m with
    | nil => simp [chunks, chunks8]
    | cons b l =>
      rw [chunks, chunks8, ih _ (by simp at h ⊢; omega), leNat_eq]; rfl

theorem wordsOf_eq (m : List (Fin 256)) : wordsOf m = selWords m := by
  rw [wordsOf, chunks_eq _ _ le_rfl]; rfl

theorem rowOf_eq (R : MsgList) (j i : ℕ) :
    (rowOf (R.map wordsOf).toArray j).getD i 0 = MessageClaim.word R j i := by
  simp only [rowOf, MessageClaim.word, List.size_toArray, List.length_map]
  split_ifs with a b
  all_goals
    simp only [sw, msgOf, ← wordsOf_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map, List.getD_eq_getElem?_getD, *, if_true, if_false]
  · cases R[0]? <;> rfl
  · cases R[j - 16]? <;> rfl
  · rfl

theorem emb_high (P : ℕ → Q) (o n : ℕ) :
    emb ((List.range n).foldr (fun k z => z * (1 + P (o + k))) 1) = eqv n (drop o fun k => emb (P k)) 0 := by
  have : ∀ (l : List ℕ), emb (l.foldr (fun k z => z * (1 + P (o + k))) 1) =
      (l.map fun k => 1 + emb (P (o + k))).prod := fun l => by
    induction l with
    | nil => simpa using emb_one
    | cons a l ih => simp [emb_mul, emb_add, emb_one, ih, mul_comm]
  rw [this, eqv]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp [drop]

theorem eqv_low (a n : ℕ) (p : ℕ → E4) {x : ℕ} (hx : x < 2 ^ a) (h : a ≤ n) :
    eqv n p x = eqv a p x * eqv (n - a) (drop a p) 0 := by
  have := eqv_split a (n - a) p 0 hx
  rwa [Nat.add_sub_cancel' h, mul_zero, zero_add] at this

theorem emb_bitWeights (MU M : ℕ) (hr : 11 ≤ M) (p : ℕ → Q) {i b : ℕ} (hi : i < 27) (hb : b < 64) :
    emb ((bitWeights MU M p).getD (64 * i + b) 0) = eqv 2 (drop (MU + M) fun n => emb (p n)) (b / 16) *
      eqv M (drop MU fun n => emb (p n)) (b % 16 + 16 * crOf i + 32 * idxOf i) := by
  have get := get_eqTable emb_add emb_mul emb_zero emb_one
  have x : b % 16 + 16 * crOf i + 32 * idxOf i < 2 ^ 11 := by
    unfold crOf idxOf; split_ifs <;> omega
  have d : (64 * i + b) / 64 = i := by omega
  have m : (64 * i + b) % 64 = b := by omega
  rw [bitWeights, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, d, m]
  rw [emb_mul, emb_mul, get, get, emb_high, if_pos (by omega), eqv_low 11 M _ x hr]
  have e : drop (MU + 11) (fun k => emb (p k)) = drop 11 (drop MU fun k => emb (p k)) := by
    funext k; simp [drop, add_assoc]
  rw [e]
  exact congrArg₂ _ rfl (congrArg₂ _ (if_pos x) rfl)

end Aggregate.Honest.Value
