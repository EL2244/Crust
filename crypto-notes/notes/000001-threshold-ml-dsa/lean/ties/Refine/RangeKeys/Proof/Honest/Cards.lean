import Refine.RangeKeys.Proof.Honest.Greets
import Fips204.Proof.Model
/-! # The card of an honest run -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas.Std Common Rust Spec Bridge Classical
open Refine.Nilas (label byteList)
variable {R : Run} {g : Group}

theorem numbers_byteList {S : List ℕ} (h : ∀ j ∈ S, j < 256) : numbers (byteList S) = S := by
  rw [numbers, byteList, List.map_map]
  exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (h j hj)).trans (List.map_id _)
theorem terms_len (τ : Terms) : τ.bytes.length = 17 + τ.free.length := by
  simp only [Nilas.Terms.bytes, nilas_le, List.length_append, le_length]
/-- Terms written after p are read back. -/
theorem readTerms_at {τ : Terms} (p y : Bytes) (h1 : τ.notBefore < 2 ^ 64) (h2 : τ.notAfter < 2 ^ 64) (h3 : τ.free.length ≤ 255) :
    readTerms (p ++ τ.bytes ++ y) p.length = .ok (τ, p.length + τ.bytes.length) := by
  have c1 : cut (p ++ τ.bytes ++ y) p.length 8 = le 8 τ.notBefore := by
    simp only [Nilas.Terms.bytes, nilas_le, List.append_assoc]
    rw [← List.append_assoc]; exact cut_append _ _ _ rfl (le_length ..)
  have c2 : cut (p ++ τ.bytes ++ y) (p.length + 8) 8 = le 8 τ.notAfter := by
    simp only [Nilas.Terms.bytes, nilas_le, List.append_assoc]
    rw [← List.append_assoc, ← List.append_assoc]; exact cut_append _ _ _ (by simp) (le_length ..)
  have c3 : (p ++ τ.bytes ++ y)[p.length + 16]!.val = τ.free.length := by
    have e : p ++ τ.bytes ++ y = (p ++ le 8 τ.notBefore ++ le 8 τ.notAfter) ++ (le 1 τ.free.length ++ (τ.free ++ y)) := by
      simp only [Nilas.Terms.bytes, nilas_le, List.append_assoc]
    have l : (p ++ le 8 τ.notBefore ++ le 8 τ.notAfter).length = p.length + 16 := by simp
    rw [e, append_get!, l, if_neg (lt_irrefl _), Nat.sub_self]
    simpa [le] using Nat.mod_eq_of_lt (show τ.free.length < 256 by omega)
  have c4 : cut (p ++ τ.bytes ++ y) (p.length + 17) τ.free.length = τ.free := by
    rw [Nilas.Terms.bytes, ← List.append_assoc p]
    exact cut_append _ _ _ (by simp [nilas_le]) rfl
  have len := terms_len τ
  rw [readTerms]
  simp only [c1, c2, c3, Nat.add_sub_cancel_left, c4, number_le, List.length_append, len]
  rw [if_neg (by omega), Nat.mod_eq_of_lt (by norm_num; omega), Nat.mod_eq_of_lt (by norm_num; omega), Nat.add_assoc]
theorem pk_length (R : Run) : R.pk.length = 1952 := encode_length _
theorem pk_expands (h : R.Fair) (t : Vec 6 Fq) : Expands (PK.of R.g.a t).encode := by
  obtain ⟨A, hA, -⟩ := h.std.a
  have e : (Fips204.pkDecode Fips204.ml65 (PK.of R.g.a t).encode).1 = List.ofFn R.g.a.1 := by
    rw [Fips204.pkDecode_form, PK.encode_form]
    exact List.take_left' List.length_ofFn
  rw [Expands, e, hA]; rfl
theorem vouch_facts (h : R.Vouches) {l : ℕ} (hl : l ∈ R.S) : (got (R.vouchSign l)).length = R.g.sigLen ∧
    R.g.Signed R.O l "range-keys/vouch" (statement R.g R.pk R.τ) (got (R.vouchSign l)) := by
  have e := got_ok (h.vouch l hl)
  generalize got (R.vouchSign l) = σ at e
  unfold Run.vouchSign Identity.sign at e
  split at e <;> cases e
  rename_i c
  obtain ⟨a, -, b⟩ := h.ids l hl
  exact b _ _ _ (a ▸ c)

theorem cards (h : R.Vouches) : R.Cards := by
  have hs := h.sizes
  obtain ⟨-, -, -, -, f42, -, -, sl⟩ := group_sizes h.ok
  let T := R.S.take (R.g.f + 1)
  have lT : T.length = R.g.f + 1 := by rw [List.length_take]; omega
  have sub : ∀ l ∈ T, l ∈ R.S := fun l hl => List.mem_of_mem_take hl
  have ris : R.g.Rising T := ⟨h.rising.1.sublist (List.take_sublist ..), fun l hl => h.rising.2 l (sub l hl)⟩
  have lens : ∀ l ∈ T, (got (R.vouchSign l)).length = R.g.sigLen := fun l hl => (vouch_facts h (sub l hl)).1
  have lb : (byteList T).length = R.g.f + 1 := by rw [byteList, List.length_map, lT]
  have lf := length_flatMap lens
  have len : R.card.length = 1952 + R.τ.bytes.length + (R.g.f + 1) * (1 + R.g.sigLen) := by
    rw [Run.card, List.length_append, List.length_append, List.length_append, pk_length, lb, lf, lT]; ring
  refine ⟨?_, ?_, ?_⟩
  · have at' : ∀ l ∈ R.S, (R.all fun l => got (R.vouchSign l))[l - 1]! = got (R.vouchSign l) := fun l hl =>
      (fill_at _ (rising_mem h.rising hl)).trans (if_pos hl)
    unfold Key.card
    dsimp only
    rw [filter_eq h.rising (fun l hl => ?_), if_neg (by rw [lT]; exact lt_irrefl _),
      List.flatMap_congr fun l hl => at' l (sub l hl)]
    · rfl
    rw [decide_eq_true_iff, fill_length, fill_at _ hl]
    by_cases c : l ∈ R.S
    · rw [if_pos c]; exact iff_of_true ⟨(mem_parties.1 hl).2, (vouch_facts h c).2⟩ c
    · rw [if_neg c]; exact iff_of_false (fun e => Bool.false_ne_true ((h.std.empty ..).symm.trans e.2)) c
  · have d1 := h.allows.1; have d2 := h.allows.2.1; have d3 := h.ok.1.2.2.2.1
    have rt : readTerms R.card 1952 = .ok (R.τ, 1952 + R.τ.bytes.length) := by
      rw [Run.card, List.append_assoc (_ ++ _), ← pk_length R]
      exact readTerms_at _ _ (by omega) (by omega) h.allows.2.2
    have c1 : numbers (cut R.card (1952 + R.τ.bytes.length) (R.g.f + 1)) = T := by
      rw [Run.card, cut_append _ _ _ (by rw [List.length_append, pk_length]) lb]
      exact numbers_byteList fun j hj => by have := ris.2 j hj; omega
    have c2 : R.card.take 1952 = R.pk := by
      rw [Run.card, List.append_assoc, List.append_assoc]; exact List.take_left' (pk_length R)
    have c3 : ∀ j < R.g.f + 1, cut R.card (1952 + R.τ.bytes.length + (R.g.f + 1) + R.g.sigLen * j) R.g.sigLen =
        got (R.vouchSign T[j]!) := fun j hj => by
      rw [← cut_flatMap lens (lT ▸ hj), Run.card, cut, cut, ← List.drop_drop,
        List.drop_left' (by rw [List.length_append, List.length_append, pk_length, lb])]
    have sg : ∀ j < R.g.f + 1, R.g.Signed R.O T[j]! "range-keys/vouch" (statement R.g R.pk R.τ)
        (cut R.card (1952 + R.τ.bytes.length + (R.g.f + 1) + R.g.sigLen * j) R.g.sigLen) := fun j hj => by
      rw [c3 j hj]
      exact (vouch_facts h (sub _ (by rw [getElem!_pos T j (lT ▸ hj)]; exact List.getElem_mem _))).2
    have ρ : R.card.take 32 = List.ofFn R.g.a.1 := by
      rw [show R.card.take 32 = (R.card.take 1952).take 32 by rw [List.take_take]; rfl, c2, show R.pk = _ from PK.encode_form _]
      exact List.take_left' List.length_ofFn
    rw [checkCard, if_neg (by omega), rt]
    simp only [Bind.bind, Except.bind, c1, c2]
    rw [if_neg (not_or.2 ⟨nne len, not_not.2 ris⟩), if_neg (not_not.2 h.allows), if_neg (not_not.2 ρ),
      if_pos ⟨sg, pk_expands h.toFair _⟩]
  · have := terms_len R.τ
    have := h.allows.2.2
    have := Nat.mul_le_mul (show R.g.f + 1 ≤ 43 by omega) (show 1 + R.g.sigLen ≤ 4628 by omega)
    omega

end Refine.RangeKeys.Honest
