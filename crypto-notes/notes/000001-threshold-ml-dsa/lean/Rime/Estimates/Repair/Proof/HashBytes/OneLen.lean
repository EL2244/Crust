import Rime.Estimates.Proof.HashBytes.OneLen
import Rime.Estimates.Repair.Proof.HashBytes.One
noncomputable section
namespace Rime.Estimates.Repair.Encoding
open Rime.Estimates.Encoding
open Function Shared.Games Finset
variable {G : Setting} {w : Wire G}
export Rime.Estimates.Encoding (bytes_get digs_get)
theorem aliased : Alias := fun G w e => by
  unfold Entry.three
  split_ifs with c c'
  · obtain ⟨i, v, t⟩ := c
    obtain ⟨tags, ids, img⟩ := e
    simp only at i v t; subst i v t
    simp [entryBytes, digs]
  · obtain ⟨i, v, n⟩ := c'
    obtain ⟨tags, ids, img⟩ := e
    simp only at i v n; subst i v
    simp only [entryBytes, Option.elim, List.append_nil]
    have e : digs tags ++ digs [] = digs tags := by simp [digs]
    rw [e]
    apply List.ext_getElem? fun p => ?_
    rw [digs_get tags, List.append_assoc, List.getElem?_append, bytes_length, bytes_get, List.getElem?_append,
      bytes_length, bytes_get, digs_get]
    simp only [List.length_drop]
    by_cases a : p < 32
    · simp [a, show p < 64 * tags.length by omega, Fin.ofNat, Nat.mod_eq_of_lt (show p < 64 by omega)]
    by_cases b : p - 32 < 96
    · simp [a, b, show p < 64 * tags.length by omega, show 32 + (p - 32) = p by omega]
    · simp only [a, b, dite_false, if_false]
      by_cases d : p - 32 - 96 < 64 * (tags.length - 2)
      · rw [if_pos d, if_pos (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [show 2 + (p - 32 - 96) / 64 = p / 64 by omega,
          show (Fin.ofNat 64 (p - 32 - 96) : Fin 64) = Fin.ofNat 64 p from Fin.ext (by simp [Fin.ofNat]; omega)]
      · rw [if_neg d, if_neg (by omega)]
  · rfl
export Rime.Estimates.Encoding (frame_length dvd_flat)
theorem public_dvd (P : Public G) : 32 ∣ (publicBytes P).length := by
  simp only [publicBytes, List.length_append, bytes_length]
  refine dvd_add (dvd_add (by norm_num) (dvd_flat _ 32 (fun j => ?_) _)) (dvd_flat _ 32 (fun C => ?_) _)
  · rw [digs_len]; omega
  · rw [wide_len]; norm_num
export Rime.Estimates.Encoding (members_dvd)
theorem entry_dvd (f : w.Fits) (e : Entry G) : 16 ∣ (entryBytes w e).length := by
  rw [entry_len f]
  cases e with
  | one e => simp only; omega
  | two e => simp only; omega
  | four s => simp only; split_ifs <;> omega
  | third x =>
    simp only
    have : 16 ∣ x.images.elim 0 fun x => 64 + 4416 * x.2.length := by cases x.images <;> simp only [Option.elim] <;> omega
    omega
export Rime.Estimates.Encoding (unbarred longer ascii_len flat_length params_len)
def Usual' : Point G → Prop
  | .mac _ _ _ x => 32 ∣ x.length | .certify _ _ b => 32 ∣ b.1.length | .view _ _ _ c => c = [] | _ => True
theorem key_len (f : w.Fits) (hct : ∀ x, (w.ct x).length = 1568) (hp : w.pre = "rime/flags-65/") (hn : 1 ≤ G.n) (x : Point G)
    (s : Sized x) (u : Usual' x) : 72 ≤ (input w x).length ∧ (input w x).length ∉ barred := by
  have S := fun (s : String) (h : s.length ≤ 64) => frame_length h
  cases x <;> simp only [input, hp] <;> (try exact s.elim) <;> rw [frame_length (by decide)] <;>
    simp only [List.map, List.sum_cons, List.sum_nil, bytes_length, le16_length, List.length_append, List.length_cons,
      List.length_nil, digs_len, flat_length, List.length_ofFn, hct, boxBytes, Usual'] at u ⊢
  case description p => rw [params_len f]; exact ⟨by omega, longer (by nlinarith)⟩
  case draw x => cases x <;> simp [nameParts, ascii_len, f.ekLen] <;> exact ⟨by decide, unbarred (by decide)⟩
  case dealDraw x => cases x <;> simp [dealParts, ascii_len] <;> exact ⟨by decide, unbarred (by decide)⟩
  case mend x => cases x <;> simp [mendParts, f.ekLen] <;> exact unbarred (by decide)
  case partyKey seeds =>
    have h40 : ((seeds.map B.bytes).map fun x => 8 + x.length).sum = 40 * seeds.length := by
      simp [List.map_map, Function.comp_def, bytes_length, mul_comm]
    rw [h40]; exact ⟨by omega, unbarred (by omega)⟩
  case entry e => have := entry_dvd f e; refine ⟨by omega, unbarred ?_⟩; omega
  case publicValues P => have := public_dvd P; refine ⟨by omega, unbarred ?_⟩; omega
  case view c => subst u; simp; refine ⟨by omega, unbarred ?_⟩; omega
  all_goals refine ⟨by omega, unbarred ?_⟩; omega
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Encoding (wrap_len)
theorem session_len (hK : ρ.K ≠ 51) (x : Masked.Point ρ W) (s : SizedFlags x) (u : Usual (.inr x)) :
    72 ≤ (inputFlags x).length ∧ (inputFlags x).length ∉ barred := by
  cases x <;> simp only [inputFlags] <;> rw [frame_length (by decide)] <;>
    simp only [List.map, List.sum_cons, List.sum_nil, bytes_length, le16_length, Usual, SizedFlags] at u s ⊢
  case session gid mu S cms sealed =>
    have a := members_dvd S.1 cms
    have b : (wraps sealed).length = 1920 * ρ.K := by rw [wraps, flat_len _ 1920 wrap_len, List.length_ofFn]
    rw [b]; refine ⟨by omega, unbarred ?_⟩; omega
  case challenges ct cts =>
    have b : (List.ofFn cts).flatten.length = 48 * ρ.K := by
      simp [List.length_flatten, List.map_ofFn, Function.comp_def, s, mul_comm]
    rw [b]; refine ⟨by omega, fun m => ?_⟩; simp only [barred, List.mem_cons, List.not_mem_nil, or_false] at m; omega
  all_goals refine ⟨by omega, unbarred ?_⟩; omega
theorem lengths : Lengths := by
  intro ρ hρ W w f hct hp x hs hu
  obtain ⟨hK, hn⟩ := (by decide : ∀ ρ ∈ rows, ρ.K ≠ 51 ∧ 1 ≤ ρ.n) ρ hρ
  rcases x with x | x
  · exact key_len f hct hp hn x hs (by cases x <;> exact hu)
  · exact session_len hK x hs hu
theorem needed : Needed := by
  refine ⟨fun G w => ⟨⟨⟨[0], [], none⟩, ⟨[], [0], none⟩, by simp, by simp [Entry.three], by simp [Entry.three],
    by simp [input, entryBytes, digs]⟩, ⟨0, 0, [0]⟩, ⟨[0, 0], [0], none⟩, rfl, rfl, rfl, rfl, ?_⟩, fun ρ W k => ?_⟩
  · simp only [input, entryBytes, Option.elim, List.append_nil]
    congr 2
  · refine ⟨.challenges 0 fun _ => List.replicate 48 0, fun _ => List.length_replicate, ?_⟩
    have b : (List.ofFn fun _ : Fin ρ.K => List.replicate 48 (0 : Fin 256)).flatten.length = 48 * ρ.K := by
      simp [List.length_flatten, mul_comm]
    simp only [inputFlags]; rw [frame_length (by decide)]
    simp only [List.map, List.sum_cons, List.sum_nil, bytes_length]
    rw [b, k]; decide
export Rime.Estimates.Encoding (strings bytes_injective)
theorem fitting_at (a b : ℕ) (ha : a = 2592) (hb : b = 1568) (ρ : Row) (h : 0 < ρ.n) :
    ∃ w : Wire (Masked.setting ρ (strings _ h a b)), w.Fits ∧ (∀ x, (w.ct x).length = 1568) ∧ w.pre = "rime/flags-65/" :=
  ⟨⟨7, _, B.bytes (n := a), B.bytes (n := b), B.bytes (n := b), none⟩, ⟨bytes_injective a, bytes_injective b,
    bytes_injective b, fun x => (bytes_length (n := a) x).trans ha, fun x => (bytes_length (n := b) x).trans hb⟩,
    fun x => (bytes_length (n := b) x).trans hb, rfl⟩
theorem fitting : Fitting := fun ρ h =>
  ⟨_, fitting_at _ _ rfl rfl ρ ((by decide : ∀ ρ ∈ rows, 0 < ρ.n) ρ h)⟩
theorem apart : Apart := fun ρ W w x hp hx pre m => by
  have k (i) (hi : i < 35) (p) : (frame (head i) p).take pre.length ≠ ascii pre := by
    rw [frame_eq, List.take_append_of_le_length (by rw [(heads_apart i hi).1]; revert pre; decide)]
    exact (by decide +kernel : ∀ i < 35, ∀ pre ∈ ["rime/masked-65/", "rime/open-65/"], (padded (head i)).take pre.length ≠ ascii pre)
      i hi pre m
  rcases x with x | x
  · obtain ⟨a, p, e⟩ := framedFlags hp x fun z h => hx z (congrArg _ h)
    exact (congrArg (·.take pre.length ≠ ascii pre) e).mpr (k _ (by omega) p)
  · obtain ⟨a, p, e⟩ := sessionFlags x
    exact (congrArg (·.take pre.length ≠ ascii pre) e).mpr (k _ (by omega) p)
theorem oneToOne : OneToOne := ⟨oneFlags, aliased, lengths, apart, needed, fitting⟩
end Rime.Estimates.Repair.Encoding
