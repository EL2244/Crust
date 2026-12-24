import ExactSeeds.SlotBatch.Witness.PlayedBesideMet
import ExactSeeds.SlotBatch.Proof.Joined.MovedKey
import ExactSeeds.Joined.Witness.DeployedSigns
/-! # A session under another pair of sets -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Setup
open Proof.Deploy
open Prep.Design (program)
open SlotRuns.Engine (Mem)
set_option maxRecDepth 4000

namespace Moving
export ExactSeeds.Joined.Witness.Moving (msg_forth)
export ExactSeeds.Joined.Move (msg)
section Gen
variable {Γ : Profile} {G : SlotRuns.Engine Γ} {J : Setup Γ G} (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) (x : J.Session)
/-- A session under another pair of sets. -/
def moved : (J.under C U).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Move.order _ _ x.y
  name := x.name
  write r m := x.write r (msg (E := Move.setting J.E (C.map J.holder.toEmbedding)) J.E.corrupt m)
  back := x.back
  O := x.O
  S := x.S
  msg := x.msg
  plan := ⟨x.plan.attempts, x.plan.gates⟩
theorem moved_program : program (moved C U x).y = Move.program (E := J.E) (C.map J.holder.toEmbedding) (program x.y) :=
  program_move x.y
theorem needs_back {reqs r} {l : G.Plan} {d d' c w t} (h : (Mem.first { Mem.start (toward G U) noRule with reqs := reqs } r
    ⟨l.attempts, l.gates⟩ d).Needs c w t) : (Mem.first { Mem.start G noRule with reqs := reqs } r l d').Needs c w t := by
  obtain ⟨a, la, g, lg, x, r₁, r₂⟩ := h
  refine ⟨a, la, g, lg, x, ?_, ?_⟩
  · cases c <;> cases x <;> exact r₁
  · cases c <;> cases x <;> cases w <;> exact r₂
theorem moved_fits {k} (f : x.Fits ∅ k) (read : ∀ r m, J.X.read (program x.y) r (x.write r m) = some m) :
    (moved C U x).Fits ∅ k := by
  refine ⟨fun ν => ?_, fun r m _ _ _ => ?_, ?_, fun c w t need => ?_, disjoint_empty_right _, f.sets, f.attempts, f.sizes⟩
  · obtain ⟨z, e, salts, get, onl⟩ := f.parse ν
    exact ⟨⟨Move.program (E := J.E) _ z.prog, z.salt, z.source⟩, congrArg (Option.map _) e, salts,
      (get_move _ _ J.π z.prog).trans (congrArg (Option.map _) get), onl⟩
  · rw [moved_program]
    have back := program_back (E := J.E) (C := C.map J.holder.toEmbedding) (program x.y)
    refine Eq.trans (congrArg (fun P => (J.X.read P r _).map (msg (E := J.E) (C.map J.holder.toEmbedding))) back) ?_
    exact (congrArg (Option.map _) (read r _)).trans (congrArg some (msg_forth (E := J.E) _ m))
  · rw [moved_program]
    exact f.back
  · have := f.held c w t (needs_back U need)
    rw [moved_program]
    split_ifs at this ⊢
    exacts [this, let ⟨o, a, n⟩ := this; ⟨o, a, fun e => n (Option.map_eq_none_iff.1 e)⟩]
theorem moved_node : (program (moved C U x).y).nodeChance = (program x.y).nodeChance := by
  rw [moved_program]
  exact sum_congr rfl fun c _ => by cases c <;> rfl
theorem moved_loss (n k k') : (moved C U x).loss n k k' = x.loss n k k' := by
  unfold Session.loss
  rw [moved_node, term_move]; rfl
theorem moved_short (k) : short (moved C U x).y k = short x.y k := rfl
end Gen

end Moving
end ExactSeeds.SlotBatch.Joined.Witness
