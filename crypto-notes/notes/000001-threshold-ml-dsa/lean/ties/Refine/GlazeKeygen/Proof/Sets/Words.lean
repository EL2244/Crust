import Refine.GlazeKeygen.Proof.Defs
/-! # Sets as words -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)


theorem mem_members {N S u : ℕ} : u ∈ Run.members N S ↔ u < N ∧ S.testBit u := by simp [Run.members]
theorem Sx.bits_word (S : Finset ℕ) : (word S).bitIndices.toFinset = S := Finset.toFinset_bitIndices_sum_two_pow S
theorem testBit_word (S : Finset ℕ) (u : ℕ) : (word S).testBit u ↔ u ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Sx.bits_word]
theorem Sx.bits_ext {a b : ℕ} (h : ∀ u, a.testBit u = true ↔ b.testBit u = true) : a = b := Nat.eq_of_testBit_eq fun u => Bool.eq_iff_iff.2 (h u)
theorem Sx.bit_lt {w n u : ℕ} (h : w < 2 ^ n) (b : w.testBit u) : u < n := by
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at b
  cases b
theorem Sx.lt_of_bits {w n : ℕ} (h : ∀ u, w.testBit u → u < n) : w < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun p hp => by rw [Bool.eq_false_iff]; exact fun b => by have := h p b; omega
theorem word_members {N S : ℕ} (h : S < 2 ^ N) : word (Run.members N S) = S :=
  Sx.bits_ext fun u => by rw [testBit_word, mem_members]; exact ⟨fun x => x.2, fun x => ⟨Sx.bit_lt h x, x⟩⟩
theorem members_word {N : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range N) : Run.members N (word S) = S ∧ word S < 2 ^ N :=
  ⟨Finset.ext fun u => by rw [mem_members, testBit_word]; exact ⟨fun x => x.2, fun x => ⟨Finset.mem_range.1 (h x), x⟩⟩,
    Sx.lt_of_bits fun u b => Finset.mem_range.1 (h ((testBit_word ..).1 b))⟩
theorem Sx.members_sub (N S : ℕ) : Run.members N S ⊆ Finset.range N := Finset.filter_subset ..
theorem Sx.pop_eq (w : ℕ) : pop w = (Run.members 32 w).card := by
  rw [pop, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext u; simp [mem_members]
theorem Sx.pop_members {n w : ℕ} (hn : n ≤ 32) (h : w < 2 ^ n) : pop w = (Run.members n w).card := by
  rw [Sx.pop_eq]; congr 1; ext u
  simp only [mem_members]
  exact ⟨fun x => ⟨Sx.bit_lt h x.2, x.2⟩, fun x => ⟨by omega, x.2⟩⟩
theorem pop_word {S : Finset ℕ} (h : S ⊆ Finset.range 32) : pop (word S) = S.card := by rw [Sx.pop_eq, (members_word h).1]
theorem pop_and_le (w I : ℕ) : pop (w &&& I) ≤ min (pop w) (pop I) := by
  simp only [Sx.pop_eq, le_min_iff]
  constructor <;> refine Finset.card_le_card fun u => ?_ <;> simp only [mem_members, Nat.testBit_and, Bool.and_eq_true]
  exacts [fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2.2⟩]

theorem Sx.lex_len (l : List ℕ) (c : ℕ) : (lex l c).length = l.length.choose c := by
  induction l generalizing c with
  | nil => cases c <;> simp [lex]
  | cons p l ih => cases c <;> simp [lex, ih, Nat.choose_succ_succ]
theorem lex_length (n a : ℕ) : (lex (range n) a).length = n.choose a := by rw [Sx.lex_len, List.length_range]
theorem Sx.mem_lex_word {l : List ℕ} (hl : l.Nodup) {c w : ℕ} : w ∈ lex l c ↔ ∃ U : Finset ℕ, U ⊆ l.toFinset ∧ U.card = c ∧ word U = w :=
  Pingo.Rp.mem_lex' l hl c w
theorem Sx.lex_bit {l : List ℕ} (hl : l.Nodup) {c w u : ℕ} (h : w ∈ lex l c) (b : w.testBit u) : u ∈ l := by
  obtain ⟨U, h1, -, rfl⟩ := (Sx.mem_lex_word hl).1 h
  exact List.mem_toFinset.1 (h1 ((testBit_word ..).1 b))
theorem mem_lex_range {n a w : ℕ} (hn : n ≤ 32) : w ∈ lex (range n) a ↔ w < 2 ^ n ∧ pop w = a := by
  rw [Sx.mem_lex_word List.nodup_range, List.toFinset_range]
  constructor
  · rintro ⟨U, h1, h2, rfl⟩
    exact ⟨(members_word h1).2, by rw [pop_word (h1.trans (Finset.range_mono hn)), h2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, Sx.members_sub n w, by rw [← Sx.pop_members hn h1, h2], word_members h1⟩
/-- A bit that is not set can be added. -/
theorem Sx.bit_add {w p : ℕ} (h : ¬ w.testBit p) (u : ℕ) : (2 ^ p + w).testBit u ↔ u = p ∨ w.testBit u := by
  have e : word w.bitIndices.toFinset = w := Sx.bits_ext fun u => by rw [testBit_word, List.mem_toFinset, Nat.mem_bitIndices]
  have n : p ∉ w.bitIndices.toFinset := by rwa [List.mem_toFinset, Nat.mem_bitIndices]
  have : 2 ^ p + w = word (insert p w.bitIndices.toFinset) := by rw [word, Finset.sum_insert n, ← word, e]
  rw [this, testBit_word, Finset.mem_insert, List.mem_toFinset, Nat.mem_bitIndices]

theorem Sx.other_ne (i p : ℕ) : other i p ≠ i := by unfold other; split <;> omega
theorem Sx.other_inj (i : ℕ) : Function.Injective (other i) := fun a b => by unfold other; split <;> split <;> omega
theorem Sx.other_lt {i n p : ℕ} (hi : i < n) : other i p < n ↔ p < n - 1 := by unfold other; split <;> omega
theorem Sx.other_onto {i u : ℕ} (h : u ≠ i) : ∃ p, other i p = u := by
  by_cases c : u < i
  · exact ⟨u, if_pos c⟩
  · exact ⟨u - 1, by rw [other, if_neg (by omega)]; omega⟩
theorem testBit_up (i w u : ℕ) : (up i w).testBit u ↔ u = i ∨ ∃ p, other i p = u ∧ w.testBit p := by
  have e : up i w = 2 ^ i * (2 * (w / 2 ^ i) + 1) + w % 2 ^ i := by rw [up, pow_succ]; ring
  rw [e, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  split
  · rename_i c
    rw [Nat.testBit_mod_two_pow, decide_eq_true c, Bool.true_and]
    refine ⟨fun b => .inr ⟨u, if_pos c, b⟩, ?_⟩
    rintro (rfl | ⟨p, rfl, b⟩)
    · omega
    · unfold other at c ⊢; split at c
      · rwa [if_pos ‹_›]
      · omega
  · rename_i c
    obtain ⟨d, rfl⟩ : ∃ d, u = i + d := ⟨u - i, by omega⟩
    rw [Nat.add_sub_cancel_left]
    cases d with
    | zero => simp [Nat.testBit_zero]
    | succ d =>
      rw [Nat.testBit_succ, show (2 * (w / 2 ^ i) + 1) / 2 = w / 2 ^ i by omega, Nat.testBit_div_two_pow]
      refine ⟨fun b => .inr ⟨d + i, by rw [other, if_neg (by omega)]; omega, b⟩, ?_⟩
      rintro (h | ⟨p, h, b⟩)
      · omega
      · unfold other at h; split at h
        · omega
        · rwa [show d + i = p by omega]
/-- The word of the parties f p, for the bits p of w. -/
def Sx.moved (f : ℕ → ℕ) (w : ℕ) : ℕ := word (w.bitIndices.toFinset.image f)
theorem Sx.testBit_moved (f : ℕ → ℕ) (w u : ℕ) : (Sx.moved f w).testBit u ↔ ∃ p, f p = u ∧ w.testBit p := by
  simp only [Sx.moved, testBit_word, Finset.mem_image, List.mem_toFinset, Nat.mem_bitIndices, and_comm]
theorem Sx.up_eq (i w : ℕ) : up i w = 2 ^ i + Sx.moved (other i) w := Sx.bits_ext fun u => by
  rw [testBit_up, Sx.bit_add, Sx.testBit_moved]
  rw [Sx.testBit_moved]; rintro ⟨p, h, -⟩; exact Sx.other_ne _ _ h
theorem Sx.lex_map {f : ℕ → ℕ} (hf : Function.Injective f) {l : List ℕ} (hl : l.Nodup) (c : ℕ) : lex (l.map f) c = (lex l c).map (Sx.moved f) := by
  induction l generalizing c with
  | nil => cases c <;> simp [lex, Sx.moved, word]
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
    cases c with
    | zero => simp [lex, Sx.moved, word]
    | succ c =>
      rw [List.map_cons, lex, lex, ih hl, ih hl, List.map_append, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun w hw => Sx.bits_ext fun u => ?_
      have n : ¬ w.testBit p := fun b => hp (Sx.lex_bit hl hw b)
      simp only [Function.comp]
      rw [Sx.bit_add, Sx.testBit_moved, Sx.testBit_moved]
      · simp only [Sx.bit_add n]
        exact ⟨fun | .inl e => ⟨p, e.symm, .inl rfl⟩ | .inr ⟨a, e, b⟩ => ⟨a, e, .inr b⟩,
          fun | ⟨_, e, .inl rfl⟩ => .inl e.symm | ⟨a, e, .inr b⟩ => .inr ⟨a, e, b⟩⟩
      · rw [Sx.testBit_moved]; rintro ⟨a, e, b⟩; exact n (hf e ▸ b)
/-- The sets with i are those of the other parties, with i added. -/
theorem Sx.lex_with {l : List ℕ} (hl : l.Nodup) {i : ℕ} (hi : i ∈ l) (c : ℕ) :
    (lex l (c + 1)).filter (·.testBit i) = (lex (l.filter (· ≠ i)) c).map (2 ^ i + ·) := by
  induction l generalizing c with
  | nil => cases hi
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
    have n {c w} (hw : w ∈ lex l c) : ¬ w.testBit p := fun b => hp (Sx.lex_bit hl hw b)
    rw [lex, List.filter_append, List.filter_map]
    by_cases e : p = i
    · subst e
      have a : l.filter (· ≠ p) = l := List.filter_eq_self.2 fun a ha => decide_eq_true fun e : a = p => hp (e ▸ ha)
      have b : (lex l c).filter ((·.testBit p) ∘ (2 ^ p + ·)) = lex l c := List.filter_eq_self.2 fun w hw => (Sx.bit_add (n hw) p).2 (.inl rfl)
      rw [List.filter_cons_of_neg (by simp), a, b, List.filter_eq_nil_iff.2 fun w hw => n hw, List.append_nil]
    · have hi : i ∈ l := (List.mem_cons.1 hi).resolve_left (Ne.symm e)
      rw [List.filter_cons_of_pos (by simpa using e), ih hl hi, List.filter_congr (q := (·.testBit i)) fun w hw => by
        rw [Bool.eq_iff_iff]; simp [Sx.bit_add (n hw), Ne.symm e]]
      cases c with
      | zero => simp [lex]
      | succ c => rw [ih hl hi, lex, List.map_append, List.map_map, List.map_map]; congr 2; funext w; simp only [Function.comp]; omega
/-- The place of a set, by its first party. -/
theorem Sx.lex_place {p : ℕ} {l : List ℕ} (hl : (p :: l).Nodup) {c R : ℕ} (h : R ∈ lex (p :: l) c) :
    if R.testBit p then 0 < c ∧ ∃ R' ∈ lex l (c - 1), R = 2 ^ p + R' ∧ (lex (p :: l) c).idxOf R = (lex l (c - 1)).idxOf R'
    else R ∈ lex l c ∧ (lex (p :: l) c).idxOf R = (if 0 < c then l.length.choose (c - 1) else 0) + (lex l c).idxOf R := by
  obtain ⟨hp, hl⟩ := List.nodup_cons.1 hl
  have n {c w} (hw : w ∈ lex l c) : ¬ w.testBit p := fun b => hp (Sx.lex_bit hl hw b)
  cases c with
  | zero =>
    have : R = 0 := by simpa [lex] using h
    subst this; cases l <;> simp [lex]
  | succ c =>
    rw [lex] at h ⊢
    rcases List.mem_append.1 h with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
      rw [if_pos ((Sx.bit_add (n hw) p).2 (.inl rfl))]
      refine ⟨by omega, w, hw, rfl, ?_⟩
      rw [List.idxOf_append_of_mem h, Nat.add_sub_cancel]
      generalize lex l c = L
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih, show (2 ^ p + a == 2 ^ p + w) = (a == w) by
          rw [Bool.eq_iff_iff]; simp]
    · have : R ∉ (lex l c).map (2 ^ p + ·) := fun x => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 x
        exact n h ((Sx.bit_add (n hw) p).2 (.inl rfl))
      rw [if_neg (n h), List.idxOf_append_of_notMem this]
      exact ⟨h, by simp [Sx.lex_len]⟩

end Refine.GlazeKeygen
