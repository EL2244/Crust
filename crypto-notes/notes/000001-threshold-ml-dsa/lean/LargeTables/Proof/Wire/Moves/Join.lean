import LargeTables.Proof.Wire.Moves.Defs
import LargeTables.Proof.Wire.Rare.Probes

/-! # From pads to locks on the second host, from its steps -/
noncomputable section
namespace LargeTables.Wire.Moves
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_each)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}

theorem reads_check (q : Probe R) : Reads Probed (q.check C C') := by
  cases q with
  | key c k => exact Reads.map _ ⟨trivial, fun _ => trivial⟩
  | keeper g v π J chals =>
    refine Reads.bind (p := coversWith (fun κ => cell (.cover κ)) v) (reads_each fun i => ?_) fun z => Rare.reads_holds fun _ _ => trivial
    split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem reads_anyTrue (l : List (Probe R)) : Reads Probed (anyTrue C C' l) := by
  induction l with
  | nil => trivial
  | cons q l ih => exact (reads_check q).bind fun _ => ih.bind fun _ => trivial

theorem moves_of (flat : StepFlat) (dead : StepDead) (blinds : StepBlinds) (streams : StepStreams) : Moves := fun p R C C' D F fair => by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := flat p R C C' D
  have le (test) (h : ∀ a S, Reads Probed (test a S)) : score C C' (padSend C C') D test ≤ score C C' (lockSend C C' byCovers) D test :=
    (dead p R C C' F D fair test h).trans ((blinds p R C C' F D fair test h).trans (streams p R C C' F D fair test h))
  rw [a₁, a₂, b₁, b₂]
  exact ⟨le _ fun _ _ => trivial, le _ fun _ S => reads_anyTrue S.log⟩

end LargeTables.Wire.Moves
