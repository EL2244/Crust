import Rime.Estimates.Repair.Proof.HashBytes.Base
import Rime.Estimates.Repair.Proof.HashBytes.OneSpec
noncomputable section
namespace Rime.Estimates.Repair.Encoding
open Rime.Estimates.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G}
theorem public_inj {P P' : Public G} (h : ∀ j, Listed j (P.ids j)) (h' : ∀ j, Listed j (P'.ids j))
    (e : publicBytes P = publicBytes P') : P = P' := by
  simp only [Listed] at h h'
  have len (j) : (digs (P.ids j)).length = (digs (P'.ids j)).length := by rw [digs_len, digs_len, h j, h' j]
  simp only [publicBytes, List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e (by simp)
  obtain ⟨b, e⟩ := List.append_inj e (by simp)
  obtain ⟨c, e⟩ := List.append_inj e (each_len _ _ _ len)
  have c := each_eq _ _ _ len c
  have e := each_eq _ _ _ (fun _ => by rw [wide_len, wide_len]) e
  have all (C : PieceSet G) : C ∈ pieceSets G := by
    refine List.mem_filterMap.2 ⟨setNo C.1, List.mem_range.2 ?_, ?_⟩
    · rw [setNo_map]; exact Nat.geomSum_lt le_rfl fun k hk => by obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk; exact i.2
    · have : (Finset.univ.filter fun i : Party G => (setNo C.1).testBit i) = C.1 := by
        ext i
        rw [Finset.mem_filter, setNo_map, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
        simp [Fin.val_inj]
      simp only [this, C.2, dif_pos]
  cases P; cases P'
  simp only [Public.mk.injEq]
  exact ⟨bytes_inj.1 a, bytes_inj.1 b, funext fun j => digs_inj (c j (List.mem_finRange _)),
    funext fun C => Wide.of_injective (wide_inj (e C (all C)))⟩
theorem entry_len (f : w.Fits) : ∀ e : Entry G, (entryBytes w e).length = match e with
    | .one e => 128 + 64 * e.deals.length | .two _ => 1600 | .four si => if si.isSome then 48 else 0
    | .third e => 64 * e.tags.length + 64 * e.pairIds.length + e.images.elim 0 fun x => 64 + 4416 * x.2.length
  | .one e => by simp [entryBytes, digs_len]; omega
  | .two e => by simp [entryBytes, f.ekLen]
  | .four si => by cases si <;> simp [entryBytes]
  | .third e => by
    simp only [entryBytes, List.length_append, digs_len]
    cases e.images with
    | none => rfl
    | some x => simp only [Option.elim, List.length_append, bytes_length, flat_len wide 4416 wide_len]
theorem big (x : ThirdEntry G) (hx : SizedEntry (.third x)) : x.tags.length < 10 ∧
    ((x.images = none ∧ x.pairIds = [] ∧ x.tags.length = 1) ∨ ∃ y, x.images = some y ∧ x.pairIds.length = y.2.length ∧ y.2 ≠ []) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  refine ⟨h₁, ?_⟩
  cases k : x.images with
  | none =>
    simp only [k, Option.elim] at h₂
    have i : x.pairIds = [] := List.eq_nil_of_length_eq_zero h₂
    refine .inl ⟨rfl, i, ?_⟩
    unfold Entry.three at h₄
    by_cases a : x.tags = []
    · rw [if_pos ⟨k, i, a⟩] at h₄; cases h₄
    · by_cases b : 2 ≤ x.tags.length
      · rw [if_neg (fun c => a c.2.2), if_pos ⟨k, i, b⟩] at h₄; cases h₄
      · have := List.length_pos_iff.2 a; omega
  | some y =>
    simp only [k, Option.elim] at h₂
    exact .inr ⟨y, rfl, h₂, h₃ y (by simp [k])⟩
theorem third_len (f : w.Fits) (x : ThirdEntry G) (hx : SizedEntry (.third x)) :
    (entryBytes w (.third x)).length = 64 ∨ 4544 ≤ (entryBytes w (.third x)).length := by
  rw [entry_len f]
  obtain ⟨-, ⟨i, d, t⟩ | ⟨y, i, d, n⟩⟩ := big x hx
  · left; simp [i, d, t]
  · right; have := List.length_pos_iff.2 n; simp only [i, d, Option.elim]; omega
theorem entry_inj (f : w.Fits) {e e' : Entry G} (h : SizedEntry e) (h' : SizedEntry e') (q : entryBytes w e = entryBytes w e') :
    e = e' := by
  have l := congrArg List.length q
  rw [entry_len f, entry_len f] at l
  cases e with
  | one e => cases e' with
    | one e' =>
      simp only [entryBytes, List.append_assoc] at q
      obtain ⟨a, q⟩ := List.append_inj q (by simp)
      obtain ⟨b, q⟩ := List.append_inj q (by simp)
      cases e; cases e'; simp_all [digs_inj.eq_iff]
    | two _ => have : e.deals.length < 18 := h; simp only at l; omega
    | four si => simp only at l; split_ifs at l <;> omega
    | third x =>
      have : e.deals.length < 18 := h
      have k := third_len f x h'; rw [← q, entry_len f] at k; simp only at k; omega
  | two e => cases e' with
    | one e => have : e.deals.length < 18 := h'; simp only at l; omega
    | two e' =>
      obtain ⟨a, b⟩ := List.append_inj q (by rw [f.ekLen, f.ekLen])
      cases e; cases e'; simp_all [f.ek.eq_iff]
    | four si => simp only at l; split_ifs at l; omega
    | third x =>
      have k := third_len f x h'; rw [← q, entry_len f] at k; simp only at k; omega
  | four s => cases e' with
    | one _ => simp only at l; split_ifs at l <;> omega
    | two _ => simp only at l; split_ifs at l; omega
    | four s' => cases s <;> cases s' <;> simp_all [entryBytes]
    | third x =>
      have k := third_len f x h'; rw [← q] at k
      have : (entryBytes w (.four s)).length = 0 ∨ (entryBytes w (.four s)).length = 48 := by cases s <;> simp [entryBytes]
      omega
  | third x =>
    have k := third_len f x h; rw [q] at k
    cases e' with
    | one e => have : e.deals.length < 18 := h'; rw [entry_len f] at k; simp only at k; omega
    | two _ => rw [entry_len f] at k; simp only at k; omega
    | four s' =>
      have : (entryBytes w (.four s')).length = 0 ∨ (entryBytes w (.four s')).length = 48 := by cases s' <;> simp [entryBytes]
      omega
    | third y =>
      obtain ⟨a₁, hx⟩ := big x h; obtain ⟨a₂, hy⟩ := big y h'
      have t : x.tags.length = y.tags.length ∧ x.pairIds.length = y.pairIds.length := by
        simp only at l
        rcases hx with ⟨i, d, t⟩ | ⟨u, i, d, n⟩ <;> rcases hy with ⟨i', d', t'⟩ | ⟨u', i', d', n'⟩
        · simp only [d, d', t, t', List.length_nil, and_self]
        · have := List.length_pos_iff.2 n'; simp only [i, i', d, d', t, Option.elim, List.length_nil] at l; omega
        · have := List.length_pos_iff.2 n; simp only [i, i', d, d', t', Option.elim, List.length_nil] at l; omega
        · simp only [i, i', Option.elim] at l; rw [d, d'] at l ⊢; omega
      simp only [entryBytes, List.append_assoc] at q
      obtain ⟨u, q⟩ := List.append_inj q (by rw [digs_len, digs_len, t.1])
      obtain ⟨v, q⟩ := List.append_inj q (by rw [digs_len, digs_len, t.2])
      have m : x.images = y.images := by
        have l := congrArg List.length q
        cases i : x.images <;> cases j : y.images <;> simp only [i, j, Option.elim] at q l ⊢
        · simp at l; omega
        · simp at l
        · obtain ⟨r, s⟩ := List.append_inj q (by simp)
          exact congrArg some (Prod.ext (bytes_inj.1 r) (flat_inj wide 4416 (by norm_num) wide_len wide_inj s))
      cases x; cases y
      simp_all [digs_inj.eq_iff]
end Rime.Estimates.Repair.Encoding
