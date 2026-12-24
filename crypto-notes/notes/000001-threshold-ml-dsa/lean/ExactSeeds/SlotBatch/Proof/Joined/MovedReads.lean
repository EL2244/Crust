import ExactSeeds.SlotBatch.Proof.Joined.Deploy
import ExactSeeds.Joined.Proof.MovedReads
/-! # Moved streams are read as near to uniform, and at no greater price -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Moved
open Classical Finset Function Common Move
open SeedEngine (Setting Sets)
open SeedEngine.Setting (hiddenKeys perKey)
open SlotRuns (Engine)
open scoped BigOperators

export ExactSeeds.Joined.Proof.Moved (near_of_bijective near_move alike_move readCost_move)

variable {Γ : Profile} {G : Engine Γ} (U : Sets G.H Γ.f)
theorem places_bijective : Bijective (places (G := G) U) :=
  bijective_iff_has_inverse.2 ⟨places (G := toward G U) G.plus, fun y => funext fun x => by cases x <;> rfl,
    fun y => funext fun x => by cases x <;> rfl⟩
theorem runValue_bijective (u : Use (toward G U)) : Bijective (runValue U u) := by
  cases u with
  | seed => exact (places_bijective U).prodMap bijective_id
  | pad => exact (places_bijective U).comp_left
  | verdict => exact bijective_id
  | mac => exact bijective_id
  | cover r g B =>
    exact bijective_iff_has_inverse.2 ⟨runValue (G := toward G U) G.plus (.cover r g B), fun y => funext fun c => by cases c <;> rfl,
      fun y => funext fun c => by cases c <;> rfl⟩

variable {S : Suite Γ G} {Y : S.Keyring} (C : Finset G.H) {δ : ℝ} {apart : ℕ}
theorem key_move (h : Y.keying.Reads S.X δ apart) : (Y.under C U).keying.Reads (S.under C U).X δ apart := by
  refine ⟨h.pos, fun x z e u => ?_, h.one.imp_right fun ⟨P, a⟩ => ⟨program (E := S.E) _ P, fun x z e => ?_⟩⟩ <;>
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · exact near_move (E := S.E) (C.map S.holder.toEmbedding) Y.keying z.prog u (h.near x z e' _)
  · exact alike_move (E := S.E) (C.map S.holder.toEmbedding) Y.keying (a x z e')
theorem batches_move (A) (h : (Y.batches A).Reads (S.J A).X δ apart) :
    ((Y.under C U).batches A).Reads ((S.under C U).J A).X δ apart := by
  refine ⟨h.pos, fun x z e u => ?_, h.one.imp_right fun ⟨P, a⟩ => ⟨program (E := (S.J A).E) _ P, fun x z e => ?_⟩⟩ <;>
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  · exact near_move (E := (S.J A).E) (C.map (S.J A).holder.toEmbedding) (Y.batches A) z.prog u (h.near x z e' _)
  · exact alike_move (E := (S.J A).E) (C.map (S.J A).holder.toEmbedding) (Y.batches A) (a x z e')
theorem reads_move (h : Y.Reads δ apart) : (Y.under C U).Reads δ apart :=
  ⟨key_move U C h.key, fun A => batches_move U C A (h.batches A), fun u => near_of_bijective (runValue_bijective U u) (h.runs _),
    h.covers, h.family⟩
end ExactSeeds.SlotBatch.Joined.Proof.Moved
