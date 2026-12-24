import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFields
open Common
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.wideClaims (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    c'.wide.claims = c0.wide.claims ∧ c'.wide.received.val = c0.wide.claims.val.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, fW, -, -, -, -, cW, -⟩ := H.fields
  obtain ⟨e1, e2⟩ := H.later.claims
  rw [fW, e1, e2]
  exact ⟨by rw [H.wide.2.2.1, cW], by rw [H.wide.2.2.2, cW]⟩

theorem LandCtx.isRecords (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    (∀ rr ∈ c'.wide.claims.val, 0 < rr.len.val) ∧ c'.wide.received.val = c'.reveals.val.length ∧
      (c'.wide.claims.val.take c'.wide.received.val).map (·.len.val) = c'.reveals.val.map (·.covers.val.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, cS, -, -, -, -, -, -, -, -, -, rS, -, -⟩ := H.fields
  obtain ⟨eC, eL⟩ := H.wideClaims
  have I := H.hI0
  have hl0 := I.records.2.1
  have hle : c0.wide.received.val ≤ c0.wide.claims.val.length := I.wide.1.landed.1
  have hsh : c'.reveals.val = c0.reveals.val ++ c.in_transit.val.map (·.2.1) := by rw [H.shows, rS, cS]
  rw [eC, eL, hsh]
  refine ⟨I.records.1, ?_, ?_⟩
  · rw [List.length_append, List.length_map, H.hfl, ← hl0]; omega
  · rw [List.take_of_length_le le_rfl, List.map_append, ← I.records.2.2, List.map_map]
    have hw := H.hlens
    conv_lhs => rw [← List.take_append_drop c0.wide.received.val c0.wide.claims.val]
    rw [List.map_append]
    congr 1
    rw [show ((fun x : Reveal => x.covers.val.length) ∘ fun x : Usize × Reveal × packed.program.Ends => x.2.1) =
      (fun x => x.2.1.covers.val.length) from rfl, hw]; rfl
end Refine.MoulinMajorityFull.Packed
