import Steps.BatchCoordJoin
import MoulinBinary.OutSettle
import MoulinBinary.BatchCoordEnd
import AdaptiveBinary.EndSide
/-! The end theorems on shares, encrypted shares of the response, parts, claims and batches. -/
namespace Threshold.Moulin.Out.Free
open Skel Skel.Dist Classical Lang Orc Processor On S
variable {ι ι' ε : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {R J : Coordinator} {ask : Lang.Proc} {U : Callee ι Entry} {V : Callee ι' ε}
attribute [local irreducible] hearAt
theorem settles_on (hU : Plays B code U) (hV : Plays D phaseEntry V) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) (hE : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], ∃ e, phaseEntry e = p)
    {red} (g : Settles (fun e => opened (code e)) R J ask red) : Settled B code D phaseEntry U V R J ask (reduceOn tr (noDocket, []) red) := by
  refine bounded_on hU hB hT hV hD hN _ g (fun O W c w X x P hW hw hX hx hs hP => ?_) fun O W c w _ f => ?_
  all_goals simp only [unsettled_eq, playS, bind_map', bind_bind, map_bind']
  · have k : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], Mimic O x p := fun p m => (hE p m).elim fun e q => q ▸ hx e
    simp only [List.forall_mem_cons] at k hs
    obtain ⟨a, b, d, e, f, g, i, j, k, -⟩ := k
    exact opening_le (sue_apes ⟨b, d, e⟩ f ⟨g, i, j, k⟩ (Nat.le_trans (hW _).2.2.2.1 (by decide)) hs.1
      (serve_apes hU hB hT hX _ (hs.2 _ (.tail _ (.head _)))) (answer_apes hU hB hT hX hw)) (fun r _ => (last_equal r.2).le) (fun _ => last_one) hP a
      (partySlots_slim hw) hs.2
  · exact opening_one (fun _ => last_one) f _
end Threshold.Moulin.Out.Free
namespace Threshold.Moulin.Free
open Lang Processor Out JCode On
variable {X : Callee Bool Entry} (hX : Plays (moulin JCode.entry) JCode.entry X)
include hX
theorem aligned : Aligned (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceA (On.shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => aligned_on hX (fun i => (On.carried i).1) h.1 tidy
theorem locked : Locked (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceL (On.shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => locked_on hX (fun i => (On.carried i).1) h.1 tidy
theorem parted : Parted (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceP (On.shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => parted_on hX (fun i => (On.carried i).1) h.1 tidy
theorem alignedA : AlignedA (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnA :=
  Adaptive.blindOn.elim fun _ h => alignedA_on hX (fun i => (On.carried i).1) tidy (Adaptive.aligned_of h.1 h.2)
theorem lockedA : LockedA (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnL :=
  Adaptive.blindOn.elim fun _ h => lockedA_on hX (fun i => (On.carried i).1) tidy (Adaptive.locked_of h.1 h.2)
theorem partedA : PartedA (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) Adaptive.reductionOnP :=
  Adaptive.blindOn.elim fun _ h => partedA_on hX (fun i => (On.carried i).1) tidy (Adaptive.parted_of h.1 h.2)
theorem settles {V : Callee Bool PhaseEntry} (hV : Plays (phaseCoord phaseEntry) phaseEntry V) :
    Out.Free.Settled (moulin JCode.entry) JCode.entry (phaseCoord phaseEntry) phaseEntry X V coordinator disputeCoord JCode.claims On.reductionE :=
  Out.Free.settles_on hX hV (fun i => (On.carried i).1) tidy (fun i => (On.coordinator_carried i).1) phaseEntry_tidy phaseEntry_all
    (S.settles_of (refines_opened (room_eq ▸ JPf.refines)) (laid_opened laid) RPf.serves_keep F.firsts F.found S.bytewise JPf.sits)
theorem viaBatchCoord {V : Callee Bool BatchEntry} (hV : Plays (Processor.batchCoords batchEntry) batchEntry V) :
    Out.Free.ViaBatchCoord (moulin JCode.entry) JCode.entry (Processor.batchCoords batchEntry) batchEntry X V batchCoord On.reductionT (On.reductionB (noRaw, noDocket))
      (On.reductionB []) (On.reductionB ⟨0, noRaw, []⟩) :=
  have r := refines_opened (room_eq ▸ JPf.refines)
  Out.Free.batchCoord_on hX hV (fun i => (On.carried i).1) tidy (fun i => (On.batchCoord_carried i).1) batchEntry_tidy (by
      simp only [List.forall_mem_cons]
      exact ⟨⟨.l_open, rfl⟩, ⟨.l_note, rfl⟩, ⟨.l_sheet, rfl⟩, ⟨.l_form, rfl⟩, ⟨.l_load, rfl⟩, ⟨.l_list, rfl⟩, ⟨.l_tell, rfl⟩, ⟨.l_step, rfl⟩,
        ⟨.l_same, rfl⟩, nofun⟩) _
    (C.tables_of r) (L.agrees_of r (laid_opened laid) L.laidB JPf.Ln.batchCoord_runs) (L.lines_of r L.ids (fun _ _ _ _ => id) JPf.Ln.batchCoord_runs)
    (L.lists_of r L.laidB JPf.Ln.batchCoord_runs)
end Threshold.Moulin.Free
