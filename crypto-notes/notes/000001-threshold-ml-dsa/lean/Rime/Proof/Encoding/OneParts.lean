import Rime.Proof.Encoding.OneBase
import Rime.Proof.Encoding.OneSpec
import Rime.Proof.Functions
noncomputable section
namespace Rime.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G}
theorem party_inj (hn : G.n ≤ 5) {i j : Party G} (e : le16 (number i) = le16 (number j)) : i = j := by
  have := le16_inj (by unfold number; have := i.2; omega) (by unfold number; have := j.2; omega) e
  exact Fin.ext (by unfold number at this; omega)
theorem params_inj (f : w.Fits) {p p' : Description G} (h : p.name.length < 256) (h' : p'.name.length < 256)
    (e : paramsBytes w p = paramsBytes w p') : p = p' := by
  simp only [paramsBytes, List.append_assoc, List.cons_append, List.cons.injEq, true_and, List.append_cancel_left_eq,
    List.nil_append, Fin.ext_iff, Fin.val_ofNat] at e
  obtain ⟨u, v⟩ := List.append_inj e.2 (by omega)
  have := each_eq _ _ _ (fun j => by rw [f.vkLen, f.vkLen]) v
  cases p; cases p'
  simp only [Description.mk.injEq]
  exact ⟨u, funext fun j => f.vk (this j (List.mem_finRange _))⟩
theorem ids_len (f : w.Fits) (kid : Dig) (ids : List Dig) (vs : Option G.W.identity.VK) :
    (idsBytes w kid ids vs).length = 64 + 64 * ids.length + if vs.isSome then 2592 else 0 := by
  cases vs <;> simp [idsBytes, digs_len, f.vkLen, add_assoc]
theorem ids_inj (f : w.Fits) {kid kid' : Dig} {ids ids' : List Dig} {vs vs' : Option G.W.identity.VK} (h : ids.length = ids'.length)
    (e : idsBytes w kid ids vs = idsBytes w kid' ids' vs') : kid = kid' ∧ ids = ids' ∧ vs = vs' := by
  simp only [idsBytes, List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e (by simp)
  obtain ⟨b, e⟩ := List.append_inj e (by rw [digs_len, digs_len, h])
  refine ⟨bytes_inj.1 a, digs_inj b, ?_⟩
  have l := congrArg List.length e
  cases vs <;> cases vs' <;> simp [f.vkLen] at l e ⊢
  exact f.vk e
theorem public_inj (f : w.Fits) {P P' : Public G} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2)
    (h' : ∀ j, Listed j (P'.ids j).2.1 (P'.ids j).2.2) (e : publicBytes w P = publicBytes w P') : P = P' := by
  have len (j) : (idsBytes w (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2).length =
      (idsBytes w (P'.ids j).1 (P'.ids j).2.1 (P'.ids j).2.2).length := by
    rw [ids_len f, ids_len f, (h j).1, (h' j).1, if_congr ((h j).2.trans (h' j).2.symm) rfl rfl]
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
  refine ⟨bytes_inj.1 a, bytes_inj.1 b, funext fun j => ?_, funext fun C => Wide.of_injective (wide_inj (e C (all C)))⟩
  obtain ⟨x, y, z⟩ := ids_inj f ((h j).1.trans (h' j).1.symm) (c j (List.mem_finRange _))
  exact Prod.ext x (Prod.ext y z)
theorem entry_len (f : w.Fits) : ∀ e : Entry G, (entryBytes w e).length = match e with
    | .one e => 96 + 64 * e.deals.length | .two _ => 1600 | .four si => if si.isSome then 48 else 0
    | .three e => 64 * e.tags.length + (64 + 64 * e.pairIds.length + if e.sessionKey.isSome then 2592 else 0) +
        e.images.elim 0 fun x => 64 + 4416 * x.2.length
  | .one e => by simp [entryBytes, digs_len]; omega
  | .two e => by simp [entryBytes, f.ekLen]
  | .four si => by cases si <;> simp [entryBytes]
  | .three e => by
    simp only [entryBytes, List.length_append, digs_len, ids_len f]
    cases e.images with
    | none => rfl
    | some x => simp only [Option.elim, List.length_append, bytes_length, flat_len wide 4416 wide_len]
theorem entry_inj (f : w.Fits) {e e' : Entry G} (h : SizedEntry e) (h' : SizedEntry e') (q : entryBytes w e = entryBytes w e') :
    e = e' := by
  have l := congrArg List.length q
  rw [entry_len f, entry_len f] at l
  have big (x : ThirdEntry G) (hx : SizedEntry (.three x)) : ∃ a b c : ℕ, a < 5 ∧ x.tags.length = a ∧
      (x.images.elim 0 fun y => 64 + 4416 * y.2.length) = b ∧ (b = 0 ∨ b = 64 + 4416 * (c + 1)) ∧
      (64 + 64 * x.pairIds.length + if x.sessionKey.isSome then 2592 else 0) = if G.pairs then 64 + 64 * a else 2656 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
    refine ⟨_, _, (x.images.elim 0 fun y => y.2.length) - 1, h₁, rfl, rfl, ?_, ?_⟩
    · cases k : x.images with
      | none => exact .inl rfl
      | some y => have := List.length_pos_iff.2 (h₄ y k); right; simp only [Option.elim]; omega
    · by_cases p : G.pairs <;> simp_all
  cases e with
  | one e => cases e' with
    | one e' =>
      simp only [entryBytes, List.append_assoc] at q
      obtain ⟨a, q⟩ := List.append_inj q (by simp)
      obtain ⟨b, q⟩ := List.append_inj q (by simp)
      cases e; cases e'; simp_all [digs_inj.eq_iff]
    | two _ => simp only at l; omega
    | four si => simp only at l; split_ifs at l <;> omega
    | three x =>
      obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h'
      have : e.deals.length < 5 := h
      simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
  | two e => cases e' with
    | one _ => simp only at l; omega
    | two e' =>
      obtain ⟨a, b⟩ := List.append_inj q (by rw [f.ekLen, f.ekLen])
      cases e; cases e'; simp_all [f.ek.eq_iff]
    | four si => simp only at l; split_ifs at l <;> omega
    | three x =>
      obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h'
      simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
  | four s => cases e' with
    | one _ => simp only at l; split_ifs at l <;> omega
    | two _ => simp only at l; split_ifs at l <;> omega
    | four s' => cases s <;> cases s' <;> simp_all [entryBytes]
    | three x =>
      obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h'
      simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
  | three x =>
    obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h
    cases e' with
    | one e => have : e.deals.length < 5 := h'; simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
    | two _ => simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
    | four _ => simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
    | three y =>
      obtain ⟨a', b', c', k₁, k₂, k₃, k₄, k₅⟩ := big y h'
      have t : a = a' := by simp only [h₂, h₃, h₅, k₂, k₃, k₅] at l; split_ifs at l <;> omega
      simp only [entryBytes, List.append_assoc] at q
      obtain ⟨u, q⟩ := List.append_inj q (by rw [digs_len, digs_len, h₂, k₂, t])
      obtain ⟨v, q⟩ := List.append_inj q (by rw [ids_len f, ids_len f, h₅, k₅, t])
      obtain ⟨v₁, v₂, v₃⟩ := ids_inj f (by rw [h.2.1, h'.2.1, h₂, k₂, t]) v
      have m : x.images = y.images := by
        have l := congrArg List.length q
        cases i : x.images <;> cases j : y.images <;> simp only [i, j, Option.elim] at q l ⊢
        · simp at l; omega
        · simp at l
        · obtain ⟨r, s⟩ := List.append_inj q (by simp)
          exact congrArg some (Prod.ext (bytes_inj.1 r) (flat_inj wide 4416 (by norm_num) wide_len wide_inj s))
      cases x; cases y
      simp_all [digs_inj.eq_iff]
end Rime.Encoding
