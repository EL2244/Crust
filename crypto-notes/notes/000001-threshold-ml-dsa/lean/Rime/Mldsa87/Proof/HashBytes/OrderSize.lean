import Rime.Mldsa87.Proof.HashBytes.OrderBase
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Encoding
variable {G : Setting} {T : Signer G} {C : Coding T}
def Small : Point G → Prop
  | .other _ => False
  | .description p => p.name.length < 256
  | .entry (.one e) => e.deals.length < 8
  | .entry (.three e) => SizedEntry (.three e) ∧ ∀ x ∈ e.images, x.2.length < 2 ^ 40
  | .draw _ _ (.m j _) => j < 2 ^ 16
  | .round _ i j _ | .pair _ _ i j _ => i < 2 ^ 16 ∧ j < 2 ^ 16
  | .view _ k es c => k < 2 ^ 16 ∧ es.length < 2 ^ 50 ∧ c.length < 2 ^ 60
  | .tag _ x | .dealDigest _ _ _ x => x.length < 2 ^ 40
  | .publicValues P => ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  | .mac _ _ j x => j < 2 ^ 16 ∧ x.length < 2 ^ 61
  | .certify _ j b => j < 2 ^ 16 ∧ b.1.length < 2 ^ 61
  | _ => True
theorem frame_small {s : String} {p : List Bytes} (h : s.length ≤ 64) (n : p.length ≤ 6) (a : ∀ x ∈ p, x.length < 2 ^ 61 + 2 ^ 10) :
    (frame s p).length < 2 ^ 64 := by
  have : (p.flatMap fun x => le64 x.length ++ x).length ≤ p.length * (2 ^ 61 + 2 ^ 11) := by
    clear n
    induction p with
    | nil => simp
    | cons x l ih =>
      have := ih fun y m => a y (by simp [m]); have := a x (by simp)
      rw [List.flatMap_cons, List.length_append, List.length_append, le64_length, List.length_cons]; omega
  have e : (ascii s).length = s.length := by simp [ascii, String.length_toList]
  rw [frame, List.length_append, List.length_append, e, List.length_replicate]; omega
theorem flat_le {α : Type} (f : α → Bytes) (m : ℕ) (l : List α) (h : ∀ x, (f x).length ≤ m) : (l.flatMap f).length ≤ m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; rw [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith
theorem keys_len (l : List Key) : (flat l).length = 32 * l.length := flat_len _ 32 bytes_length l
theorem parties_len : (parties G).length = G.n := List.length_finRange
theorem parts_len (h : G.n ≤ 8) : (pieceSets G).length ≤ 256 :=
  (List.length_filterMap_le ..).trans (by rw [List.length_range]; exact Nat.pow_le_pow_right (by omega) h)
theorem above_len (h : G.n ≤ 8) (i : Party G) : (above i).length < 8 := by
  have : (above i).length < (List.finRange G.n).length :=
    List.length_filter_lt_length_iff_exists.2 ⟨i, List.mem_finRange i, by simp⟩
  rw [List.length_finRange] at this; omega
theorem ids_len {w : Wire G} (z : Sizes w) (kid) {ids vs} (h : ids.length < 8) : (idsBytes w kid ids vs).length ≤ 3200 := by
  have : (vs.elim [] w.vk).length ≤ 2592 := by cases vs <;> simp [z.fits.vkLen]
  simp only [idsBytes, List.length_append, bytes_length, digs_len]; omega
theorem listed_len (h : G.n ≤ 8) {j : Party G} {ids vs} (l : Listed j ids vs) : ids.length < 8 := by
  have := above_len h j; rw [l.1]; split_ifs <;> omega
theorem entry_len {w : Wire G} (z : Sizes w) {e : Entry G} (h : Small (.entry e)) : (entryBytes w e).length < 2 ^ 60 := by
  cases e with
  | one e => have : e.deals.length < 8 := h; simp only [entryBytes, List.length_append, bytes_length, digs_len]; omega
  | two e => simp only [entryBytes, List.length_append, bytes_length, z.fits.ekLen]; omega
  | three e =>
    obtain ⟨⟨a, b, -⟩, c⟩ := h
    have := ids_len z e.rootId (ids := e.pairIds) (vs := e.sessionKey) (by rw [b]; split_ifs <;> omega)
    have : (e.images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide).length < 2 ^ 59 := by
      cases i : e.images with
      | none => simp
      | some x => have := c x i; simp only [Option.elim, List.length_append, bytes_length, flat_len _ _ wide_len]; omega
    simp only [entryBytes, List.length_append, digs_len]; omega
  | four e => cases e <;> simp [entryBytes]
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
    have := flat_le (fun j => idsBytes w (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2) 3200 (parties G) fun j => ids_len z _ (listed_len few (h j))
    have := flat_len (fun C => wide (Wide.of (P.img C))) 5888 (fun _ => wide_len _) (pieceSets G)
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
  | id | piece | pieceKey | rootKey | coin | pairKey | image => exact frame_small (hd _ (by decide)) (by simp) (by simp)
theorem small_sized {x : Point G} (h : Small x) : Sized x := by
  cases x with
  | entry e => cases e <;> first | exact h | exact h.1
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
  have b : ¬ C.Rooted y := fun r => h ⟨r.1.1, r.1.2.elim (fun e => ⟨_, by decide, e⟩) fun e => ⟨_, by decide, e⟩⟩
  exact .inr (by show C.sort y = _; rw [Coding.sort, dif_neg a, if_neg b])
theorem fine_ora (S : C.Sound) : Fine (Good C) Rare fun y => (call (Ora.f y) : X T Out) :=
  fun _ h => proper_call (good_bare S h) fun _ => Classical.em _
end Rime.Mldsa87.Whole
