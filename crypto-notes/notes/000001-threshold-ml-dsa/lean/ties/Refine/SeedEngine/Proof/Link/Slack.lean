import Refine.SeedEngine.Proof.Link.Layout
/-! # The quotient makes the slack zero -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {y : Linked} {x : Mem} {d : Dealer}

theorem getD_lt {l : List ℕ} {M : ℕ} (hM : 0 < M) (h : ∀ c ∈ l, c < M) (i : ℕ) : l.getD i 0 < M := by
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hM
theorem mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) : l[i]! ∈ l ∨ l[i]! = [] := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact .inl (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact .inr rfl
theorem factor_lt (h : LinkOk P) (hs : Shaped P y) {n : ℕ} (hn : n < P.numbers.val.length) (t i : ℕ) :
    factor P y n t i < modValue (numbersAt P n).modulus.val := by
  have ok := (numbersOk h hn).2.2.2.2.2
  unfold factor
  split
  · exact Nat.mod_lt _ (modValue_pos _)
  · rename_i s e
    rw [e] at ok
    rw [ok.2.2]
    refine getD_lt (modValue_pos 0) (fun c hc => ?_) _
    rcases mem_or_nil y.factors s.val with a | a
    · rcases mem_or_nil (y.factors[s.val]!) t with b | b
      · exact hs.1 _ a _ b c hc
      · rw [b] at hc; cases hc
    · rw [a] at hc; cases hc
theorem residue_lt (m : ℕ) (v : Vec) (t : ℕ) : residue m v t < modValue m := by
  refine getD_lt (modValue_pos m) (fun c hc => ?_) _
  unfold residues at hc
  unfold modValue
  split at hc <;> rename_i e <;> obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
  · rw [if_pos e]; exact ZMod.val_lt z
  · rw [if_neg e]; exact ZMod.val_lt z
theorem numberAt_le (n i : ℕ) : numberAt P x n i ≤ ((numbersAt P n).bits.val.map (·.2.val)).sum :=
  List.sum_le_sum fun b _ => by split_ifs <;> omega
theorem numberAt_lt' (h : LinkOk P) {n : ℕ} (hn : n < P.numbers.val.length) (i : ℕ) :
    numberAt P x n i < 2 ^ widthN (numbersAt P n).modulus.val := (numberAt_le n i).trans_lt (numbersOk h hn).2.2.2.2.1
theorem numberAt_lt (h : LinkOk P) {n : ℕ} (hn : n < P.numbers.val.length) (i : ℕ) : numberAt P x n i < 2 ^ 23 :=
  (numberAt_lt' h hn i).trans_le (Nat.pow_le_pow_right (by norm_num) (sizes (numbersOk h hn).1).2.2.2.1)
/-- The sum of factor times number over the lanes of vector n. -/
def sumN (P : Plan) (y : Linked) (x : Mem) (t n : ℕ) : ℕ := ∑ i ∈ range (numbersAt P n).count.val, factor P y n t i * numberAt P x n i
/-- The largest product of a factor and a number. -/
def termMax (m : ℕ) : ℕ := if m = 0 then 8380416 * 8388607 else 1020 * 1023
theorem term_le (h : LinkOk P) (hs : Shaped P y) {n : ℕ} (hn : n < P.numbers.val.length) (t i : ℕ) :
    factor P y n t i * numberAt P x n i ≤ termMax (numbersAt P n).modulus.val := by
  have a := factor_lt h hs hn t i
  have b := numberAt_lt' (x := x) h hn i
  unfold modValue at a
  unfold widthN at b
  unfold termMax
  split_ifs at a b ⊢
  · exact Nat.mul_le_mul (by unfold q at a; omega) (by omega)
  · exact Nat.mul_le_mul (by omega) (by omega)
theorem sumN_le (h : LinkOk P) (hs : Shaped P y) {n : ℕ} (hn : n < P.numbers.val.length) (t : ℕ) :
    sumN P y x t n ≤ (numbersAt P n).count.val * termMax (numbersAt P n).modulus.val := by
  have := Finset.sum_le_card_nsmul (range (numbersAt P n).count.val) _ _ fun i _ => term_le (x := x) h hs hn t i
  rwa [card_range, smul_eq_mul] at this
/-- The same under the modulus m, or zero. -/
def sumIn (P : Plan) (y : Linked) (x : Mem) (m t n : ℕ) : ℕ := if (numbersAt P n).modulus.val = m then sumN P y x t n else 0
theorem sumZ_eq (m t : ℕ) : sumZ P y x d m t = ((nats d.numbers.val).map (sumIn P y x m t)).sum := by
  unfold sumZ sumIn sumN
  induction nats d.numbers.val with
  | nil => rfl
  | cons a l ih => by_cases c : (numbersAt P a).modulus.val = m <;> simp [c, ih]
theorem sumZ_le (h : LinkOk P) (hs : Shaped P y) (hd : DealerOk P d) (m t : ℕ) : sumZ P y x d m t ≤ 2 ^ 20 * termMax m := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ hd.numbers.2.2.2)
  rw [sumZ_eq, ← List.sum_map_mul_right]
  refine List.sum_le_sum fun n hn => ?_
  unfold sumIn
  split
  · rename_i c; exact c ▸ sumN_le h hs (nats_lt hd hn) t
  · exact Nat.zero_le _
theorem quotient_facts (h : LinkOk P) (hs : Shaped P y) (hd : DealerOk P d) (u : Sums) (t : ℕ) :
    quotientK P y x d u t < 2 ^ widthK u.modulus.val ∧ noteE P y x d u t < modValue u.modulus.val ∧
    sumZ P y x d u.modulus.val t + modValue u.modulus.val =
      noteE P y x d u t + nuAt x u t + modValue u.modulus.val * quotientK P y x d u t := by
  have h1 := sumZ_le (x := x) h hs hd u.modulus.val t
  have h4 : nuAt x u t < modValue u.modulus.val := residue_lt ..
  unfold quotientK noteE
  generalize sumZ P y x d u.modulus.val t = Z at *
  generalize nuAt x u t = ν at *
  unfold termMax at h1
  unfold modValue widthK at *
  split_ifs at *
  · unfold q at *; omega
  · omega

theorem slacks : LinkSlack := fun P y x h hs d hd u _ t => by
  obtain ⟨h1, -, h2⟩ := quotient_facts (x := x) h hs (h.dealers d hd) u t
  refine ⟨h1, ?_⟩
  have := congrArg (Nat.cast : ℕ → ℤ) h2
  unfold slack
  push_cast at this ⊢
  linear_combination this

end Refine.SeedEngine.Batch.Proof.Link
