import Refine.MoulinMajorityFull.Proof.PackedProgLandOutAgree
import Refine.MoulinMajorityFull.Proof.PackedProgLandOutRounds
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFields
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandRoots
open Common
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.oldWords
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {i : ℕ} (hi : i < c0.reveals.val.length) :
    wordsP (r.outputs.val.getD i default) = match (placed 0 c0.reveals.val)[i]? with
      | none => []
      | some (p, s) => if seat = false ∨ (keeps = false ∧ (s.kind = .Nx ∨ s.kind = .Tie)) then []
          else outsOf t V' γ s.kind (roundAt t p).1 (roundAt t p).2 s.covers.val.length := by
  have I := ctx.hI0
  have ht := I.okT
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hco, -⟩ := ctx.fields
  have hcl : c.outputs.val.length = c0.reveals.val.length := by rw [hco]; exact I.outputs.1
  have hne : ∀ j < (laterOf latV).length, c.outputs.val.length + ((laterOf latV).getD j (.Receives, 0, 0, 0)).2.2.2 ≠ i := by
    intro j hj e; rw [hcl] at e; omega
  rw [ctx.later.outputs.2.1 i hne]
  show wordsP ((v5.val).getD i default) = _
  rw [ctx.v5_eq, List.getD_append _ _ _ _ (by omega), hco, I.outputs.2 i hi]
  rcases hp : (placed 0 c0.reveals.val)[i]? with _ | ⟨p, s⟩
  · rfl
  · simp only
    split_ifs with hc
    · rfl
    · have hmem : (p, s) ∈ placed 0 c0.reveals.val := List.mem_of_getElem? hp
      rcases Nat.eq_zero_or_pos s.covers.val.length with h0 | hpos
      · rw [h0]; cases s.kind <;> simp [outsOf]
      · obtain ⟨h3, hfn, hw, hk⟩ := I.placedShow hmem hpos
        exact (outsOf_agree ht ctx.hV γ h3 hfn ctx.hn hk hw hpos).symm

end Refine.MoulinMajorityFull.Packed
