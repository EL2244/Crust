-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.StayMate`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.T4
import MoulinMajority.Adaptive.Static.Proof.PostPlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G}

theorem Stop.member_third {t : Task G} (hk : t.slots = 0) (hn : t.receivers = ∅) (P : Plan) (i : Party G) (g₁ g₂ : Got G) :
    ∃ s k, (P.party t i).after [g₁, g₂] = .send s k ∧ s.echo = t.parties := by
  have e : (P.party t i).after [g₁, g₂] = P.engine t i := by
    simp only [Plan.party, if_pos hn, if_neg (not_not.2 hk)]
    rfl
  rw [e]
  exact ⟨_, _, rfl, rfl⟩
theorem Stop.flight_three (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) (hk0 : a.transcript.task.slots = 0)
    (hn : a.transcript.task.receivers = ∅) (h3 : 3 ≤ a.transcript.past.length) : ∃ y, a.log.reverse[2]? = some y ∧ y.1.echo = a.transcript.task.parties := by
  have f := hw.runs c a hc
  have hl : 3 ≤ a.transcript.gots.length := by simp only [Transcript.gots, List.length_map, List.length_reverse]; omega
  obtain ⟨s, k, hk, hs⟩ : ∃ s k, (steps ρ a).after (a.transcript.gots.take 2) = .send s k ∧ s.echo = a.transcript.task.parties := by
    rcases e : a.transcript.gots with _ | ⟨g₁, _ | ⟨g₂, rest⟩⟩
    · rw [e] at hl; simp at hl
    · rw [e] at hl; simp at hl
    · exact Stop.member_third hk0 hn _ _ g₁ g₂
  have hg : ((steps ρ a).sent a.transcript.gots)[2]? = some s := PartySteps.sent_get.2 ⟨by omega, k, hk⟩
  rw [← f.sent, List.getElem?_map] at hg
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hg
  exact ⟨y, hy, hs⟩

theorem Stop.task_of_rid {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at h
  obtain ⟨r, -, rfl⟩ := h
  rfl
theorem Stop.three_of_heard {a : PrepRun G} {y} (hy : y ∈ Stop.heard ρ a) : 3 ≤ a.transcript.past.length := by
  by_cases hk : a.transcript.task.slots = 0
  swap
  · rw [Stop.heard_packed ρ hk] at hy
    split_ifs at hy with h
    exacts [by omega, by cases hy]
  simp only [Stop.heard_plain ρ hk, Option.mem_def, Option.map_eq_some_iff] at hy
  obtain ⟨z, hz, -⟩ := hy
  unfold Plan.trace at hz
  split_ifs at hz with h
  exact h
theorem Stop.flight_held (hG : G.Ok) (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) (hk : a.transcript.task.slots ≠ 0)
    (hi : a.party ∈ a.transcript.task.signers) (h11 : 11 ≤ a.transcript.past.length) : ∃ y, a.log.reverse[10]? = some y ∧ y.1.echo = a.transcript.task.parties := by
  obtain ⟨y, hy⟩ : ∃ y, a.log.reverse[10]? = some y := by
    have := (hw.runs c a hc).length
    exact ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  refine ⟨y, hy, ?_⟩
  rw [(fine_sent hG hw.toTidy hc hk hy).2.2]
  exact if_pos hi
theorem Stop.mates_of_lister (hG : G.Ok) (hρ : Fitting ρ) (hw : w.Sane ρ) {I : SessionId G} {v : ℕ} {a : PrepRun G}
    (hL : w.Lister ρ I v a) : ∀ j ∈ I.1.parties \ G.corrupt, ∃ b ∈ w.peerRun a.transcript j, 2 ≤ b.transcript.past.length ∧ (I.1.slots ≠ 0 → 10 ≤ b.transcript.past.length) := by
  obtain ⟨hn, ha, hr, hd, -, y, hy, hp⟩ := hL
  have h3 := Stop.three_of_heard hy
  have ht : I.1 = a.transcript.task := Stop.task_of_rid hr
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨m, hm, hm2, hm10, y3, hy3, he⟩ : ∃ m < a.transcript.past.length, 2 ≤ m ∧ (I.1.slots ≠ 0 → 10 ≤ m) ∧
      ∃ y, a.log.reverse[m]? = some y ∧ y.1.echo = a.transcript.task.parties := by
    by_cases hk : a.transcript.task.slots = 0
    · exact ⟨2, h3, le_rfl, fun e => absurd (ht ▸ hk) e, Stop.flight_three hw hc hk (ht ▸ hn) h3⟩
    · have h11 := (Stop.came_packed ρ hk).1 ⟨y, hy, hp⟩
      exact ⟨10, by omega, by omega, fun _ => le_rfl,
        Stop.flight_held hG hw hc hk ((Task.mem_listers hk).1 (ht ▸ hd)) (by omega)⟩
  obtain ⟨r3, hr3⟩ : ∃ r, a.transcript.past.reverse[m]? = some r :=
    ⟨_, List.getElem?_eq_getElem (by simp only [List.length_reverse]; omega)⟩
  have hrs : a.transcript.sid.isSome := by rw [hr]; rfl
  intro j hj
  by_cases hja : j = a.party
  · exact ⟨a, mate_eq hw.toTidy ha hja.symm hrs rfl, by omega, fun e => by have := hm10 e; omega⟩
  · have hj' : j ∈ y3.1.echo.erase a.party \ G.corrupt := by
      rw [he, ← ht]
      simp only [Finset.mem_sdiff, Finset.mem_erase] at hj ⊢
      exact ⟨⟨hja, hj.1⟩, hj.2⟩
    obtain ⟨b, hb, hu, -⟩ := tagged_mate hG hρ hw ha hr3 hy3 hj'
    refine ⟨b, hb, ?_⟩
    have e := congrArg (fun d : Transcript G => d.past.length) hu
    simp only [Transcript.upto, List.length_drop] at e
    exact ⟨by omega, fun e' => by have := hm10 e'; omega⟩
end MoulinMajority.Adaptive
