-- Counterpart under static corruption: `MoulinMajority.Proof.Invariants.T4`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Passed
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w : World G} {a : PrepRun G} {j : Party G}

theorem tagged_mate (hG : G.Ok) (_hρ : Fitting ρ) (hw : w.Sane ρ) (ha : a ∈ w.runs) {n : ℕ} {r : Broadcast G} {y}
    (hr : a.transcript.past.reverse[n]? = some r) (hy : a.log.reverse[n]? = some y) (hj : j ∈ y.1.echo.erase a.party \ G.corrupt) :
    ∃ b ∈ w.peerRun a.transcript j, b.transcript.upto n = a.transcript.upto n ∧ ∃ y' ∈ b.log.reverse[n]?, (a.transcript.task.slots = 0 → y'.1.echo = y.1.echo) ∧
      y'.1.step = y.1.step ∧ y'.2.entry a.party = r.list j := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨-, z, cz, hcz, hm, -, hzt, e2, yy, hyy, e3⟩ := tagged_run hw.toTidy hc hr hy hj
  refine ⟨z, hm, e2, yy, hyy, ?_⟩
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨σ, hσ, hyσ⟩ := fine_stage hw.toTidy hc h0 hy
    obtain ⟨σz, hσz, hyσz⟩ := fine_stage hw.toTidy hcz (hzt ▸ h0) hyy
    rw [e2, hzt, hσ] at hσz; cases hσz
    have se := sentAt_echo (P := ρ a.transcript.task) (t := a.transcript.task) (i := z.party) a.party (n + 1) σ
    exact ⟨fun _ => by rw [hyσz, hyσ, hzt]; exact se.1, by rw [hyσz, hyσ, hzt]; exact se.2, e3⟩
  · refine ⟨fun e => absurd e h0, ?_, e3⟩
    rw [(fine_sent hG hw.toTidy hc h0 hy).2.2, (fine_sent hG hw.toTidy hcz (hzt ▸ h0) hyy).2.2, sentAt_step, sentAt_step]
end MoulinMajority.Adaptive
