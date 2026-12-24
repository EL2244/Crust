import MoulinMajority.Sealed.Adaptive.Late.Proof.Base
import MoulinMajority.Adaptive.Static.Proof.Simulation.All
/-! # The late names keep the facts that the simulation reads -/
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {x : Move G} {a b : PrepRun G}

theorem renames_eq_of_locked {c : ℕ} (r : Renames a b) (f : w.Fine ρ c a) (l : a.Locked) : b = a := r.same.resolve_right fun h => by
  obtain ⟨i, ⟨t, past⟩, own, log, wait, res⟩ := a
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 h.1
  have k : t.slots = 0 := by cases t <;> first | rfl | exact absurd rfl h.2.2
  have s := f.sent
  simp only [steps, Plan.party, Transcript.gots, exchange, bind, PartySteps.bind, k, List.reverse_singleton, List.map_singleton, PartySteps.sent,
    ne_eq, not_true, if_false] at s
  obtain ⟨y, m, e⟩ := l
  have : y.1 ∈ log.reverse.map (·.1) := List.mem_map_of_mem (List.mem_reverse.2 m)
  rw [s] at this
  rcases List.mem_pair.1 this with u | u <;> rw [u] at e <;> cases e
theorem late_mate {d : Transcript G} {j : Party G} (h : w.peerRun d j = some a) : ∃ b, (w.late ρ x).peerRun d j = some b ∧ Renames a b := by
  have := late_peer (ρ := ρ) (x := x) (w := w) d j
  rw [h] at this
  generalize (w.late ρ x).peerRun d j = u at this
  cases this with | some r => exact ⟨_, rfl, r⟩
theorem late_entered (d : Transcript G) (j : Party G) : (w.late ρ x).Entered d j ↔ w.Entered d j := by
  have := late_peer (ρ := ρ) (x := x) (w := w) d j
  unfold World.Entered
  generalize w.peerRun d j = u at this
  generalize (w.late ρ x).peerRun d j = u' at this
  cases this with
  | none => simp
  | some r => simp [r.result]
theorem late_goes (hw : w.Tidy ρ) (tk : Task G → Party G → Bool) : w.Goes tk (w.late ρ x) := by
  have fine {d j a} (h : w.peerRun d j = some a) : ∃ c, w.Fine ρ c a :=
    let ⟨c, e⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some h); ⟨c, hw.runs c a e⟩
  refine ⟨late_committed, fun D p => ⟨p.ok, p.long, p.told, fun j hj => ?_, p.packed⟩, fun d j => (late_entered d j).2,
    fun d j ⟨i, hi, a, ha, k⟩ => ?_, fun b m => ?_⟩
  · obtain ⟨a, ha, l, rest⟩ := p.seats j hj
    obtain ⟨b, hb, r⟩ := late_mate (ρ := ρ) (x := x) ha
    obtain ⟨c, f⟩ := fine ha
    cases renames_eq_of_locked r f l
    exact ⟨a, hb, l, by simpa only [own_late] using rest⟩
  · obtain ⟨b, hb, r⟩ := late_mate (ρ := ρ) (x := x) ha
    obtain ⟨c, f⟩ := fine ha
    exact ⟨i, hi, b, hb, (late_differ r (mem_sdiff.1 f.task.2).2 (mem_sdiff.1 hi).2).2 k⟩
  · obtain ⟨a, m', r⟩ := late_mem_back m
    exact .inr ⟨a, m', r.party.symm, by rw [r.transcript]⟩
theorem late_keyed : (w.late ρ x).keyed = w.keyed := late_countP _ fun a b r => by rw [r.transcript, r.party, r.result]
theorem late_pending : (w.late ρ x).Pending = w.Pending := funext fun no => by simp only [World.Pending, late_committed, late_entered]
theorem late_put_committed (p) : World.late ρ { w with committed := p } x = { w.late ρ x with committed := p } := by cases x <;> rfl
theorem late_noised (z) : (w.noised z).late ρ x = (w.late ρ x).noised z := by cases x <;> rfl
theorem late_shift (ε) : (Hand.shiftW ε w).late ρ x = Hand.shiftW ε (w.late ρ x) := by cases x <;> rfl
theorem late_well (hG : G.Ok) {g s ds} (W : Well w g s ds) : Well (w.late Task.plan x) g s ds :=
  ((kept_holds G g hG).2 w s ds W).1 _ (late_sane W.sane) (late_goes W.sane.toTidy _)
end MoulinMajority.Adaptive.Late
