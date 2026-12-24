import Rime.BoundSessions.Model.KeyEncoding
import Rime.BoundSessions.Proof.Encoding.OneSpec
import Rime.Proof.Encoding.OneParts
open Common
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire bytes_inj bytes_length digs digs_inj digs_len idsBytes flat_inj flat_len ids_inj ids_len wide wide_inj wide_len)
end Rime.BoundSessions.Encoding
noncomputable section
namespace Rime.BoundSessions.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G}
theorem entry_len (f : w.Fits) : ∀ e : Entry G, (entryBytes w e).length = match e with
    | .one e => 96 + 64 * e.deals.length | .two _ => 1600 | .four l => 48 * l.length
    | .three e => 64 * e.tags.length + (64 + 64 * e.pairIds.length + if e.sessionKey.isSome then 2592 else 0) +
        e.images.elim 0 fun x => 64 + 4416 * x.2.length
  | .one e => by simp [entryBytes, digs_len]; omega
  | .two e => by simp [entryBytes, f.ekLen]
  | .four l => flat_len _ 48 bytes_length l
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
    | four si => obtain ⟨u, v, -⟩ := h'; simp only at l; omega
    | three x =>
      obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h'
      have : e.deals.length < 5 := h
      simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
  | two e => cases e' with
    | one _ => simp only at l; omega
    | two e' =>
      obtain ⟨a, b⟩ := List.append_inj q (by rw [f.ekLen, f.ekLen])
      cases e; cases e'; simp_all [f.ek.eq_iff]
    | four si => simp only at l; omega
    | three x =>
      obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h'
      simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
  | four s => cases e' with
    | one _ => obtain ⟨u, v, -⟩ := h; simp only at l; omega
    | two _ => simp only at l; omega
    | four s' => exact congrArg _ (flat_inj _ 48 (by norm_num) bytes_length (fun _ _ => bytes_inj.1) q)
    | three x =>
      obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h'
      obtain ⟨u, v, z⟩ := h
      simp only [h₂, h₃, h₅] at l; split_ifs at l with p
      · have : ¬ s.length = 4 := fun e => z ⟨e, p⟩
        omega
      · omega
  | three x =>
    obtain ⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩ := big x h
    cases e' with
    | one e => have : e.deals.length < 5 := h'; simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
    | two _ => simp only [h₂, h₃, h₅] at l; split_ifs at l <;> omega
    | four s =>
      obtain ⟨u, v, z⟩ := h'
      simp only [h₂, h₃, h₅] at l; split_ifs at l with p
      · have : ¬ s.length = 4 := fun e => z ⟨e, p⟩
        omega
      · omega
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
theorem cutAt_bytes {x : Bytes} {a m : ℕ} (h : a + m ≤ x.length) : (cutAt x a m).bytes = (x.drop a).take m := by
  refine List.ext_getElem (by simp [B.bytes]; omega) fun i h₁ h₂ => ?_
  have : i < m := by simpa [B.bytes] using h₁
  simp [B.bytes, cutAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a + i < x.length by omega)]
theorem entryBytes_ofFour (w : Wire G) (l : List Seed) : entryBytes w (.ofFour l) = l.flatMap B.bytes := by
  have n : (l.flatMap B.bytes).length = 48 * l.length := flat_len _ 48 bytes_length l
  unfold Entry.ofFour
  dsimp only
  split_ifs with a b
  rotate_left 2
  · rfl
  all_goals generalize l.flatMap B.bytes = x at n
  · simp only [entryBytes, digs, List.flatMap_nil, List.append_nil]
    rw [cutAt_bytes (by omega), cutAt_bytes (by omega), List.drop_zero, List.take_of_length_le (l := x.drop 32) (by simp; omega),
      List.take_append_drop]
  · simp only [entryBytes, digs, idsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.elim]
    rw [cutAt_bytes (by omega), cutAt_bytes (by omega), cutAt_bytes (by omega), List.drop_zero,
      List.take_of_length_le (l := x.drop 128) (by simp; omega), show x.drop 128 = (x.drop 64).drop 64 by simp,
      List.take_append_drop, List.take_append_drop]
theorem sized_ofFour {l : List Seed} (h : l.length ≤ 5) : SizedEntry (G := G) (.ofFour l) := by
  unfold Entry.ofFour
  dsimp only
  split_ifs with a b
  · exact Nat.zero_lt_succ _
  · exact ⟨by simp, by simp [b.2], by simp [b.2], nofun⟩
  · exact ⟨h, a, b⟩
end Rime.BoundSessions.Encoding
