-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpStart`.
import MoulinMajority.Adaptive.Static.Proof.FlowMove
import MoulinMajority.Adaptive.Static.Proof.Invariants.Run
import MoulinMajority.Adaptive.Static.Proof.Soundness.RarePlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G}

theorem Stop.host_start_help (w : World G) (s : U.σ) (j : Party G) (t : Task G) :
    Stop.host ρ U aim (.start j t) (w, s) = PMF.pure (if w.Starts j t (U.takes t j s)
      then ((Response.sent {} : Response G), w.begun ρ j t, s) else (.quiet, w, s)) := by
  simp only [Stop.host, step, answer_start, mode', StateT.run_bind]
  rw [show StateT.run (fun s' : U.σ => (pure (U.takes t j s', s') : PMF (Bool × U.σ))) s =
    (pure (U.takes t j s, s) : PMF (Bool × U.σ)) from rfl, pure_bind, StateT.run_pure]
  show PMF.map _ (PMF.pure _) = _
  rw [PMF.pure_map]
  split_ifs with h <;> rfl
theorem Stop.lock_head_help {w : World G} (hw : w.Sane ρ) {a : PrepRun G} (ha : a ∈ w.runs) (hl : a.Locked) :
    ∃ y ∈ a.log.head?, y.1.step matches .commit := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  exact locked_head hw.toTidy hc hl
end MoulinMajority.Adaptive
