import Rime.Estimates.Proof.HashBytes.OneLen
import Rime.Estimates.Proof.HashBytes.OrderSize
import Rime.Estimates.Repair.Proof.HashBytes.OrderBase
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G} {C : Coding T}
def Small : Point G → Prop
  | .other _ => False
  | .description p => p.name.length < 256
  | .entry (.one e) => e.deals.length < 18
  | .entry (.third e) => SizedEntry (.third e) ∧ ∀ x ∈ e.images, x.2.length < 2 ^ 40
  | .draw _ _ (.m j _) | .mend _ _ (.kem j) => j < 2 ^ 16
  | .round _ i j _ | .pair _ _ i j _ | .wrap _ _ i j _ | .mend _ _ (.coin i j _) => i < 2 ^ 16 ∧ j < 2 ^ 16
  | .view _ k es c => k < 2 ^ 16 ∧ es.length < 2 ^ 50 ∧ c.length < 2 ^ 60
  | .tag _ x | .dealDigest _ _ _ x | .partyKey _ _ x => x.length < 2 ^ 40
  | .publicValues P => ∀ j, Listed j (P.ids j)
  | .mac _ _ j x => j < 2 ^ 16 ∧ x.length < 2 ^ 61
  | .certify _ j b => j < 2 ^ 16 ∧ b.1.length < 2 ^ 61
  | _ => True
theorem small_three {e : ThirdEntry G} (a : e.tags.length < 10) (b : e.pairIds.length = e.images.elim 0 (·.2.length))
    (d : ∀ x ∈ e.images, x.2 ≠ [] ∧ x.2.length < 2 ^ 40) : Small (.entry (.three e)) := by
  have u := Entry.three (G := G) e
  unfold Entry.three
  split_ifs with h h'
  · trivial
  · show (e.tags.drop 2).length < 18
    simp only [List.length_drop]; omega
  · refine ⟨⟨a, b, fun x m => (d x m).1, ?_⟩, fun x m => (d x m).2⟩
    unfold Entry.three; rw [if_neg h, if_neg h']
export Rime.Estimates.Whole (frame_small flat_le keys_len parties_len parts_len above_len)
theorem led_len (h : G.n ≤ 10) (j : Party G) : (dealtBy j).length ≤ 1024 := (List.length_filter_le ..).trans (parts_len h)
theorem entry_len {w : Wire G} (z : Sizes w) {e : Entry G} (h : Small (.entry e)) : (entryBytes w e).length < 2 ^ 60 := by
  cases e with
  | one e => have : e.deals.length < 18 := h; simp only [entryBytes, List.length_append, bytes_length, digs_len]; omega
  | two e => simp only [entryBytes, List.length_append, bytes_length, z.fits.ekLen]; omega
  | third e =>
    obtain ⟨⟨a, b, -⟩, c⟩ := h
    have k : e.pairIds.length < 2 ^ 40 := by
      rw [b]; cases i : e.images with
      | none => simp
      | some x => exact c x (by simp [i])
    have : (e.images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide).length < 2 ^ 59 := by
      cases i : e.images with
      | none => simp
      | some x =>
        have := c x (by simp [i]); simp only [Option.elim, List.length_append, bytes_length, flat_len _ _ wide_len]; omega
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
    have := flat_le (fun j => digs (P.ids j)) (64 * 1024) (parties G) fun j => by
      have := led_len few j; have e : (P.ids j).length = (dealtBy j).length := h j; rw [digs_len]; omega
    have := flat_len (fun C => wide (Wide.of (P.img C))) 4416 (fun _ => wide_len _) (pieceSets G)
    have := parts_len few; have := parties_len (G := G)
    refine frame_small (by decide) (by simp) ?_
    simp only [List.mem_singleton, forall_eq, publicBytes, List.length_append, bytes_length]; omega
  | draw _ _ x => cases x <;> exact frame_small (by decide) (by simp [nameParts]) (by simp [nameParts, ascii, z.fits.ekLen])
  | dealDraw _ x => cases x <;> exact frame_small (hd _ (by decide)) (by simp [dealParts]) (by simp [dealParts, ascii])
  | mend _ _ x => cases x <;> exact frame_small (by decide) (by simp [mendParts]) (by simp [mendParts, z.fits.ekLen])
  | view _ _ es c => obtain ⟨-, a, b⟩ := h; exact frame_small (by decide) (by simp) (by simp [digs_len]; omega)
  | pair | wrap => exact frame_small (by decide) (by simp) (by simp [z.ct])
  | tag _ x => have : x.length < 2 ^ 40 := h; exact frame_small (by decide) (by simp) (by simp [keys_len]; omega)
  | dealDigest _ _ _ x => have : x.length < 2 ^ 40 := h; exact frame_small (hd _ (by decide)) (by simp) (by simp [keys_len]; omega)
  | partyKey _ _ x =>
    have : x.length < 2 ^ 40 := h
    have h40 : ((x.map B.bytes).map fun y => 8 + y.length).sum = 40 * x.length := by
      simp [List.map_map, Function.comp_def, bytes_length, mul_comm]
    rw [input, Encoding.frame_length (hd _ (by decide))]
    simp only [List.map_cons, List.sum_cons, bytes_length, le16_length, h40]; omega
  | mac => obtain ⟨-, a⟩ := h; exact frame_small (by decide) (by simp) (by simp; omega)
  | certify => obtain ⟨-, a⟩ := h; exact frame_small (by decide) (by simp) (by simp [boxBytes]; omega)
  | rho => exact frame_small (hd _ (by decide)) (by simp) (by simp [keys_len]; omega)
  | identity | run | round | pad | give | group | box => exact frame_small (by decide) (by simp) (by simp)
  | piece | pieceKey | coin | image => exact frame_small (hd _ (by decide)) (by simp) (by simp)
theorem small_sized {x : Point G} (h : Small x) : Sized x := by
  cases x with
  | entry e => cases e <;> first | exact h | exact h.1
  | draw _ _ x => cases x <;> exact h
  | mend _ _ x => cases x <;> exact h
  | view | mac | certify => exact h.1
  | tag | dealDigest | partyKey => trivial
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
end Rime.Estimates.Repair.Whole
