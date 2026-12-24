import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Witness.Run
import Refine.Freshet.Proof.Progress.Lists
/-! # A table of one view under the note of a term, and a holding of zeros that gives a row and a share -/
noncomputable section
namespace Refine.ChainLocked.Meeting
open Common Rust Spec Classical
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec Refine.Freshet.Run Refine.Freshet.Progress
open Refine.RangeKeys.Spec (zeros cut numbers Expands)

def zero : A48 := .repeat _ ⟨0⟩
def key : Bytes := ofTable 2035 1952
theorem l_key : key.length = 1952 := by rw [key, ← key_one, keyAt, Refine.RangeKeys.cut_length, l_keys]; rfl
attribute [irreducible] key
def terms : Terms := ⟨Spec.note (Refine.Chain.dig zero) 0, 1, 1, 1, key⟩
theorem l_note : terms.note.length = 56 := by simp [terms, Spec.note]
theorem count_one : terms.count = 1 := by simp [terms, Terms.count, l_key]
theorem l_bytes : terms.bytes.length = 2023 := by have := l_note; simp [Terms.bytes, this]; simp [terms, l_key]
def front : Bytes := zeros 64 ++ terms.bytes
theorem l_front : front.length = 2087 := by simp [front, l_bytes, zeros]
def sheet : Bytes := front ++ ([1, 2, 3] ++ zeros 774)
theorem l_sheet : sheet.length = 2864 := by simp [sheet, l_front, zeros, -List.reduceReplicate]
def T₁ (O : Oracles) : Table := ⟨four, bytesG O "freshet/table" (le 1 4 ++ sheet) 64, terms, [1, 2, 3], sheet, 2090⟩
theorem s_eq (O : Oracles) : (T₁ O).s = four := rfl
theorem terms_eq (O : Oracles) : (T₁ O).terms = terms := rfl
theorem entry_zero (a n : ℕ) (h : a + n ≤ 6) : numberAt sheet (2090 + a) n = 0 := by
  have : cut sheet (2090 + a) n = zeros n := by
    rw [cut, sheet, ← List.append_assoc, ← List.drop_drop, List.drop_left' (by simp [l_front]), zeros, zeros, List.drop_replicate,
      List.take_replicate, min_eq_left (by omega)]
  rw [numberAt, this, zeros, List.reverse_replicate]
  exact number_zeros [] n
theorem sheet_reads (O : Oracles) (ex : Expands key) : readTable O four sheet = .ok (T₁ O) := by
  have rt := readTerms_bytes (τ := terms) ⟨by rw [l_note]; omega, by rw [l_note]; omega, by rw [count_one]; simp [terms, keyCount]; decide,
    by rw [count_one]; exact l_key⟩
    four_ok (zeros 64) ([1, 2, 3] ++ zeros 774)
  rw [l_bytes, show (zeros 64).length = 64 from List.length_replicate] at rt
  have b : numbers (cut sheet 2087 3) = [1, 2, 3] := by rw [cut, sheet, List.drop_left' l_front]; rfl
  have fit : EntriesFit terms sheet 2090 := fun p hp _ => by
    obtain rfl : p = 0 := by have : p < 1 := hp; omega
    have a : (entryAt sheet 2090 0).nonce = 0 := entry_zero 0 4 (by omega)
    have b : (entryAt sheet 2090 0).shift = 0 := entry_zero 4 2 (by omega)
    simp [a, b]
  have expand : terms.Expand := fun k hk => by
    obtain rfl : k = 0 := by rw [count_one] at hk; omega
    have : keyAt terms.keys 0 = key := List.take_of_length_le l_key.le
    exact this ▸ ex
  rw [readTable, show readTerms four sheet 64 = _ from rt]
  simp only [bind, Except.bind]
  rw [show four.t = 3 from rfl, b, if_neg, if_neg (not_not.2 fit), if_neg (not_not.2 expand)]
  · rfl
  · exact not_or.2 ⟨not_not.2 l_sheet, not_not.2 (by unfold Setting.Rising Refine.Nilas.Rising; decide)⟩
def block : _root_.Consensus.Proposal := ⟨0, 1, 0, []⟩
def M : Bytes := message (Refine.Chain.dig zero) block
variable (O : Oracles)
theorem placed : (T₁ O).place 1 = .ok 0 ∧ (T₁ O).placeOf M = .ok 0 := by
  have p : (T₁ O).place 1 = .ok 0 := by
    have : ((T₁ O).entry 0).nonce = 0 := entry_zero 0 4 (by omega)
    have t : terms.place 1 = .ok 0 := by simp [Terms.place, terms]
    simp [Table.place, this, t, noNonce, bind, Except.bind, pure, Except.pure, terms_eq]
  have v : terms.viewOf M = .ok 1 := by
    rw [Terms.viewOf, show terms.note = Spec.note (Refine.Chain.dig zero) 0 from rfl, if_neg (by decide +kernel)]
    exact congrArg _ (by decide +kernel)
  exact ⟨p, by rw [Table.placeOf, terms_eq, v]; exact p⟩

variable [Lock]
def lead : Bytes := 1 :: ((T₁ O).tab ++ zeros 2240)
omit [Lock] in
theorem l_lead : (lead O).length = 2305 := by simp [lead, T₁, bytesG, Refine.Nilas.first, zeros, -List.reduceReplicate]
def kept : Bytes := lead O ++ (encs (.replicate 20 (0 : F)) ++ zeros 2208)
theorem l_kept : (kept O).length = 5033 := by simp [kept, l_lead, zeros, -List.reduceReplicate]
theorem loads : load (T₁ O) (kept O) = .ok ⟨1, (T₁ O).tab, kept O, [zeros 64], [zeros 64]⟩ := by
  have r : (T₁ O).recordAt (T₁ O).terms.views = 5033 := by rw [Table.recordAt, terms_eq, s_eq, count_one]; decide
  rw [load, r, if_neg (not_or.2 ⟨not_not.2 (l_kept O), by simp [kept, lead, T₁, four]⟩), if_neg (not_not.2 ?_)]
  · rfl
  · rw [kept, lead, cut, List.cons_append, List.drop_one, List.tail_cons, List.append_assoc]
    exact List.take_left' List.length_ofFn
theorem zero_elems (x y : Bytes) {i n m : ℕ} (h : i + n ≤ m) :
    readElems (x ++ (encs (.replicate m (0 : F)) ++ y)) (x.length + 26 * i) n = .ok (.replicate n 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine readElems_ok.2 ⟨List.length_replicate, ?_⟩
  have join (a b : List F) : encs (a ++ b) = encs a ++ encs b := List.flatMap_append
  rw [List.replicate_add, List.replicate_add, join, join, List.append_assoc, List.append_assoc, ← List.append_assoc x]
  exact (cut_middle _ _ _ (by rw [List.length_append]; exact congrArg _ ((encs_length _).trans (by simp)))
    ((encs_length _).trans (by simp))).symm
theorem has_parts (a b : List Bytes) (lock count : ℕ) (h : lock + count ≤ 4) : ∃ r,
    (⟨1, (T₁ O).tab, kept O, a, b⟩ : Holding).parts (T₁ O) 0 lock count = .ok r := by
  have r : (T₁ O).recordAt 0 = (lead O).length := by
    rw [l_lead, Table.recordAt, terms_eq, s_eq, count_one]; decide
  have one := zero_elems (lead O) (zeros 2208) (i := 2 * lock) (n := 2 * count) (m := 20) (by omega)
  have two := zero_elems (lead O) (zeros 2208) (i := 8 + 3 * lock) (n := 3 * count) (m := 20) (by omega)
  rw [Holding.parts, r, s_eq, show four.rowLen = 52 from rfl, show four.t = 3 from rfl, show four.f + 1 = 2 from rfl,
    show 52 * lock = 26 * (2 * lock) by ring, show (lead O).length + 52 * 4 + 26 * 3 * lock = (lead O).length + 26 * (8 + 3 * lock) by ring]
  exact ⟨_, by simp only [kept, one, two]; rfl⟩
def head : Bytes := (T₁ O).tab ++ (encs (.replicate 2 (0 : F)) ++ [])
theorem reads : ∃ c, readClaim O four M (head O) = .ok c ∧ c.tab = (T₁ O).tab ∧ c.message = M := by
  have l : (T₁ O).tab.length = 64 := List.length_ofFn
  have e := zero_elems (T₁ O).tab [] (i := 0) (n := 2) (m := 2) le_rfl
  rw [l] at e
  rw [readClaim, if_neg (not_not.2 (by simp [head, l]; rfl)), show four.f + 1 = 2 from rfl, show readElems (head O) 64 2 = _ from e]
  exact ⟨_, rfl, List.take_left' l, rfl⟩
/-- A row leaves, and then a share. -/
theorem votes_leave : ∃ c a y b z, readClaim O four M (head O) = .ok c ∧
    row O ⟨1, (T₁ O).tab, kept O, [zeros 64], [zeros 64]⟩ (T₁ O) 0 true 1 M = (some (some a), y) ∧
    share O four y (T₁ O) 0 1 M (some (head O, c.accept)) = (some (some b), z) := by
  obtain ⟨c, hc, tab, msg⟩ := reads O
  obtain ⟨p1, p2⟩ := placed O
  obtain ⟨r, hr⟩ := has_parts O [zeros 64] [zeros 64] 0 3 (by omega)
  have ch : ∃ ch, c.accept.challenge O (T₁ O) = .ok ch ∧ ch.place = 0 := by
    rw [Opened.challenge, if_neg (not_not.2 (show c.accept.tab = _ from tab)), show c.accept.message = M from msg, p2]; exact ⟨_, rfl, rfl⟩
  obtain ⟨ch, e, e0⟩ := ch
  have fin (a : List Bytes) (m : Bytes) (hm : m = zeros 64 ∨ m = ch.mu) : ∃ v, ∀ m', m' = zeros 64 ∨ m' = ch.mu →
      (⟨1, (T₁ O).tab, kept O, a, [m']⟩ : Holding).finalize O (T₁ O) M c.accept = .ok (v, ⟨1, (T₁ O).tab, kept O, a, [ch.mu]⟩) := by
    obtain ⟨s, hs⟩ := has_parts O a [] 3 1 (by omega)
    let h : Holding := ⟨1, (T₁ O).tab, kept O, a, []⟩
    refine ⟨h.ballot O (T₁ O) 1 c.accept.dig s.1 s.2 ++ Refine.RangeKeys.Spec.pack (.ofFn fun i =>
      (pad O c.accept.dig 1 ((T₁ O).across s.2 0) (T₁ O).s.width)[i.val]! +
        (h.nonceShare (T₁ O) 0 + scale ch.c (h.keyShare (T₁ O) 0)) i), fun m' hm' => ?_⟩
    have k : mark [m'] 0 ch.mu = .ok [ch.mu] := by rcases hm' with rfl | rfl <;> simp [mark]
    have hs : (⟨1, (T₁ O).tab, kept O, a, [m']⟩ : Holding).parts (T₁ O) 0 3 1 = .ok s := hs
    simp only [Holding.finalize, Holding.on, show c.accept.message = M from msg, e, e0, k, hs, if_true, ne_eq, not_true_eq_false,
      if_false, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨v, hv⟩ := fin [digest O (T₁ O).tab M] _ (.inl rfl)
  have one : ∃ a, row O ⟨1, (T₁ O).tab, kept O, [zeros 64], [zeros 64]⟩ (T₁ O) 0 true 1 M =
      (some (some a), ⟨1, (T₁ O).tab, kept O, [digest O (T₁ O).tab M], [zeros 64]⟩) := by
    have k : mark [zeros 64] 0 (digest O (T₁ O).tab M) = .ok [digest O (T₁ O).tab M] := by simp [mark]
    rw [row, if_pos ⟨rfl, rfl, by rw [p1]; rfl⟩]
    simp only [Holding.notarize, Holding.on, p2, hr, k, if_true, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := one
  refine ⟨c, a, _, v, ⟨1, (T₁ O).tab, kept O, [digest O (T₁ O).tab M], [ch.mu]⟩, hc, ha, ?_⟩
  · simp only [share, Option.filter_some, decide_true, if_true, hc, hv _ (.inl rfl), hv _ (.inr rfl), Spec.tried]
    simp

end Refine.ChainLocked.Meeting
