import Rime.Counted.Proof.Bytes.Parts
import Rime.Counted.Proof.Bytes.Read
import Rime.Counted.Proof.Plan
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Strings
open Classical Cost.Val
open Rime
open Common (Bytes)
open Cost.Data (code)
variable {x : Caps} (h : x.ρ ∈ Rime.rows)
include h

theorem pack_at : Made (2 ^ 14) fun c => ∀ E g i d (r : Dig × Masked.Wraps x.ρ),
    Ev E (code r) (Whole.packMasked (W := x.W) (.commit g i d) r) (sized (cmBits x)) c 752000000 := by
  have := row_small h
  have hb : 0 < bits 1 ∧ bits 1 ≤ 13 := by omega
  have hK : x.ρ.K ≤ 244 := by omega
  apply Exists.intro; refine ⟨fun E g i d ⟨a, b⟩ => ?_, ?_⟩
  · have A : Ev E (pair (code a) (code b)) a.bytes (sized 514) .fst 1 := ⟨_, _, rfl, ⟨rfl, Small.out a⟩, le_rfl⟩
    have B : Ev E (pair (code a) (code b)) (wraps b) _ _ _ := evAfter (c' := .snd) ((wraps_made hb hK).spec E b) rfl
    exact (inferInstance : Ev E (pair (code a) (code b)) (a.bytes ++ wraps b) (sized _) _ _).mono (fun _ u => sized_pack.2 ⟨u.1, by
      rw [List.length_append, bytes_length, wraps_len, cmBits]⟩) (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem image_at : Made (2 ^ 14) fun c => ∀ E V i si (r : Dig × (Fin (dealtBy i).length → Wide)),
    Ev E (code r) (Whole.packPt (G := x.G) (.image V i si) r) (sized (2 ^ 18)) c 35000000 := by
  apply Exists.intro; refine ⟨fun E V i si ⟨a, b⟩ => ?_, ?_⟩
  · have l := led_le h i
    have A : Ev E (pair (code a) (code b)) a.bytes (sized 514) .fst 1 := ⟨_, _, rfl, ⟨rfl, Small.out a⟩, le_rfl⟩
    have B : Ev E (pair (code a) (code b)) (List.ofFn b) (many (sized _) 10) .snd 1 := ev_snd (hasFun b (l.trans (by decide))).out
    exact (inferInstance : Ev E (pair (code a) (code b)) (a.bytes ++ (List.ofFn b).flatMap Encoding.wide) (sized _) _ _).mono
      (fun _ u => sized_pack.2 ⟨u.1, by
        rw [List.length_append, bytes_length, Encoding.flat_len _ _ wide_len, List.length_ofFn]; omega⟩) (by decide)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Strings
