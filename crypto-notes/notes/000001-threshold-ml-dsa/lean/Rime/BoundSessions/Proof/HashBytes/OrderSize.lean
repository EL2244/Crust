import Rime.BoundSessions.Proof.HashBytes.OrderBase
import Rime.Proof.HashBytes.OrderSize
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire boxBytes bytes_length dealParts digs_len flat_len idsBytes ids_len le16_length nameParts paramsBytes publicBytes wide wide_len)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Whole
export Rime.Whole (Sizes flat_le frame_small ids_len keys_len listed_len parts_len proper_call parties_len)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Encoding
variable {G : Setting} {T : Signer G} {C : Coding T}
def Small : Point G → Prop
  | .other _ => False
  | .description p => p.name.length < 256
  | .entry (.one e) => e.deals.length < 5
  | .entry (.three e) => SizedEntry (.three e) ∧ ∀ x ∈ e.images, x.2.length < 2 ^ 40
  | .entry (.four l) => SizedEntry (G := G) (.four l)
  | .draw _ _ (.m j _) => j < 2 ^ 16
  | .round _ i j _ | .pair _ _ i j _ => i < 2 ^ 16 ∧ j < 2 ^ 16
  | .view _ k es c => k < 2 ^ 16 ∧ es.length < 2 ^ 50 ∧ c.length < 2 ^ 60
  | .tag _ x | .dealDigest _ _ _ x => x.length < 2 ^ 40
  | .publicValues P => ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  | .mac _ _ j x => j < 2 ^ 16 ∧ x.length < 2 ^ 61
  | .certify _ j b => j < 2 ^ 16 ∧ b.1.length < 2 ^ 61
  | _ => True
theorem entry_len {w : Wire G} (z : Sizes w) {e : Entry G} (h : Small (.entry e)) : (entryBytes w e).length < 2 ^ 60 := by
  cases e with
  | one e => have : e.deals.length < 5 := h; simp only [entryBytes, List.length_append, bytes_length, digs_len]; omega
  | two e => simp only [entryBytes, List.length_append, bytes_length, z.fits.ekLen]; omega
  | three e =>
    obtain ⟨⟨a, b, -⟩, c⟩ := h
    have := ids_len z e.rootId (ids := e.pairIds) (vs := e.sessionKey) (by rw [b]; split_ifs <;> omega)
    have : (e.images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide).length < 2 ^ 59 := by
      cases i : e.images with
      | none => simp
      | some x => have := c x i; simp only [Option.elim, List.length_append, bytes_length, flat_len _ _ wide_len]; omega
    simp only [entryBytes, List.length_append, digs_len]; omega
  | four l => have : l.length ≤ 5 := h.1; simp only [entryBytes, flat_len _ 48 bytes_length]; omega
theorem small_length {w : Wire G} (z : Sizes w) {x : Point G} (h : Small x) : (input w x).length < 2 ^ 64 := by
  have pre := z.pre; have few := z.few
  have hd (s : String) (l : s.length ≤ 48) : (w.pre ++ s).length ≤ 64 := by rw [String.length_append]; omega
  cases x with
  | other => exact h.elim
  | description p =>
    have : p.name.length < 256 := h
    have := w.attempts_le
    have := flat_len (fun j => w.vk (p.keys j)) 2592 (fun _ => z.fits.vkLen _) (parties G)
    refine frame_small (by decide) (by simp) ?_
    simp only [List.mem_singleton, forall_eq, paramsBytes, List.length_append, List.length_cons, le16_length, this, parties_len, List.length_nil]
    omega
  | entry e => have := entry_len z h; exact frame_small (by decide) (by simp) (by simp only [List.mem_singleton, forall_eq]; omega)
  | publicValues P =>
    have := flat_le (fun j => idsBytes w (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2) 3000 (parties G) fun j => ids_len z _ (listed_len few (h j))
    have := flat_len (fun C => wide (Wide.of (P.img C))) 4416 (fun _ => wide_len _) (pieceSets G)
    have := parts_len few; have := parties_len (G := G)
    refine frame_small (by decide) (by simp) ?_
    simp only [List.mem_singleton, forall_eq, publicBytes, List.length_append, bytes_length]; omega
  | draw _ _ x => cases x <;> exact frame_small (by decide) (by simp [nameParts]) (by simp [nameParts, ascii, z.fits.ekLen])
  | dealDraw _ x => cases x <;> exact frame_small (hd _ (by decide)) (by simp [dealParts]) (by simp [dealParts, ascii])
  | view _ _ es c => obtain ⟨-, a, b⟩ := h; exact frame_small (by decide) (by simp) (by simp [digs_len]; omega)
  | pair => exact frame_small (by decide) (by simp) (by simp [z.ct])
  | tag _ x => have : x.length < 2 ^ 40 := h; exact frame_small (by decide) (by simp) (by simp [keys_len]; omega)
  | dealDigest _ _ _ x => have : x.length < 2 ^ 40 := h; exact frame_small (hd _ (by decide)) (by simp) (by simp [keys_len]; omega)
  | mac => obtain ⟨-, a⟩ := h; exact frame_small (by decide) (by simp) (by simp; omega)
  | certify => obtain ⟨-, a⟩ := h; exact frame_small (by decide) (by simp) (by simp [boxBytes]; omega)
  | rho => exact frame_small (hd _ (by decide)) (by simp) (by simp [keys_len]; omega)
  | identity | run | round | pad | give | group | box => exact frame_small (by decide) (by simp) (by simp)
  | lock => exact frame_small (by decide) (by simp) (by simp)
  | id | piece | pieceKey | rootKey | coin | pairKey | image => exact frame_small (hd _ (by decide)) (by simp) (by simp)
theorem fourLength_le (few : G.n ≤ 5) (j : Party G) : fourLength j ≤ 5 := by
  have : (below j).length ≤ 4 := by
    have h : ((List.finRange G.n).filter (· < j)).length < (List.finRange G.n).length :=
      List.length_filter_lt_length_iff_exists.2 ⟨j, List.mem_finRange _, by simp⟩
    unfold below; simp only [List.length_finRange] at h; omega
  have := List.length_filter_le (dealtBy · ≠ []) (below j)
  unfold fourLength dealers; split_ifs <;> omega
theorem small_ofFour {l : List Seed} (h : l.length ≤ 5) : Small (G := G) (.entry (.ofFour l)) := by
  unfold Entry.ofFour
  dsimp only
  split_ifs with a b
  · show ([] : List Dig).length < 5; simp
  · exact ⟨⟨by simp, by simp [b.2], by simp [b.2], nofun⟩, nofun⟩
  · exact ⟨h, a, b⟩
theorem small_sized {x : Point G} (h : Small x) : Sized x := by
  cases x with
  | entry e => cases e <;> first | exact h | exact h.1 | trivial
  | draw _ _ x => cases x <;> exact h
  | view | mac | certify => exact h.1
  | tag | dealDigest => trivial
  | _ => exact h
theorem good_own (S : C.Sound) {z : Ora T} (h : C.Own z) : Good C z := by
  have e : ∃ z', C.Own z' ∧ C.code z' = C.code z := ⟨z, h, rfl⟩
  exact .inr (by rw [Coding.sort, dif_pos e]; exact S.one e.choose_spec.1 h e.choose_spec.2)
theorem good_small (S : C.Sound) (z : Sizes C.w) {x : Point G} (h : Small x) : Good C (.h x) :=
  good_own S (z := .h x) ⟨small_sized h, small_length z h⟩
theorem good_root {y : Bytes} (h : C.Rooted y) : Good C (.h (.other y)) :=
  .inr (by show C.sort y = _; rw [Coding.sort, dif_neg h.2, if_pos h])
theorem good_bare (S : C.Sound) {y : Bytes} (h : ¬ Headed y) : Good C (.f y) := by
  have a : ¬ ∃ z, C.Own z ∧ C.code z = y := fun ⟨z, o, e⟩ => h (e ▸ S.head z o)
  have b : ¬ C.Rooted y := fun r => h (r.1.elim (fun e => ⟨_, by decide, e⟩) fun e => ⟨_, by decide, e⟩)
  exact .inr (by show C.sort y = _; rw [Coding.sort, dif_neg a, if_neg b])
theorem fine_ora (S : C.Sound) : Fine (Good C) Rare fun y => (call (Ora.f y) : X T Out) :=
  fun _ h => proper_call (good_bare S h) fun _ => Classical.em _
end Rime.BoundSessions.Whole
