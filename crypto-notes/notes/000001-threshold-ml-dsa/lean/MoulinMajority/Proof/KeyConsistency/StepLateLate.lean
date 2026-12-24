import MoulinMajority.Proof.KeyConsistency.StepLateRecsBase
noncomputable section
namespace MoulinMajority.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem make_echo {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} (hi : i ∈ C.t.parties) {d : Transcript G} (h1 : 1 ≤ C.at d)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (h : (C.flow g i d).head g = .send f k) :
    i ∈ f.echo := by
  rw [ht] at hi
  simp only [Crowd.flow, ht] at h
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | n <;> simp only [hn] at h
  · omega
  all_goals (simp only [map_eq_bind, PartySteps.bind_eq, openChecked, listing, exchange, keyMid, keyEnd, openBatched, spreadRest, fitted,
    storing, ask, require] at h)
  all_goals (try split_ifs at h)
  all_goals (simp [PartySteps.bind, PartySteps.head, pure_eq', bind_assoc'] at h)
  all_goals (obtain ⟨rfl, -⟩ := h; simp [hi])
theorem make_next {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} (hi : i ∈ C.t.parties) {d : Transcript G} (h0 : C.at d = 0)
    {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (h : (C.flow g i d).head g = .send f k) :
    ∀ r l, ∃ s k', k r l = .send s k' ∧ i ∈ s.echo := by
  rw [ht] at hi
  simp only [Crowd.flow, ht, h0, map_eq_bind, PartySteps.bind_eq, keygenFinish, exchange, PartySteps.bind, PartySteps.head] at h
  obtain ⟨rfl, rfl⟩ := h
  intro r l
  simp only [openChecked, listing, exchange, map_eq_bind, PartySteps.bind_eq, PartySteps.bind]
  exact ⟨_, _, rfl, by simpa using hi⟩
theorem wellLate_of : WellLate := fun G g z ok h => by
  obtain ⟨ds, hw⟩ := h.well
  refine ⟨fun no I v hp _ => ⟨fun hpend => hpend I v hp, fun hnone I v' hp' => by
    rw [hp] at hp'; cases hp'; exact hnone⟩, ?_⟩
  intro no I v hp hmk hpend a ha hown
  obtain ⟨C, hC, hfine⟩ := hw.tidy.runs a ha
  rw [hown] at hC
  obtain ⟨-, -, hbl, I, v', hp', hb⟩ := crowd_at hw hC
  rw [hp, Option.some.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl⟩ := hp'
  obtain ⟨ρ, hρ⟩ : ∃ ρ, I.1 = Task.keygen ρ := by
    revert hmk; cases I.1 <;> simp
  replace hb := hb (.inr (.inr ⟨ρ, hρ⟩))
  have ht0 : C.t = I.1 := (rid_fst hb).symm
  have ht : C.t = .keygen ρ := ht0.trans hρ
  have hrid : a.transcript.sid = some I := by rw [under_rid hbl hfine.under.1, hb]
  have hnone : z.2.1.firstTag I = none := hpend I v hp
  have hnotag : ∀ τ ∈ z.2.1.tags, τ.2.1.sid ≠ some I := fun τ hτ he => by
    simp only [State.firstTag, Option.map_eq_none_iff, List.find?_eq_none] at hnone
    exact hnone τ (List.mem_reverse.2 hτ) (by simpa using he)
  refine ⟨hrid, fun p hk => ?_, fun k hk r l => ?_⟩
  · obtain ⟨-, -, -, S, key, K, hbatch, -⟩ := hfine.kept p hk
    rw [ht] at hbatch; cases hbatch
  · obtain ⟨hR, f, hhead, -, htag⟩ := hfine.wait k hk
    have hi : a.party ∈ C.t.parties := by
      have hs := hR.seat; rw [ht] at hs ⊢; simpa [Task.parties, Task.receivers] using (Finset.mem_sdiff.1 hs).1
    by_cases h0 : C.at a.transcript = 0
    · exact make_next ht hi h0 hhead r l
    · exfalso
      obtain ⟨τ, hτ, -, hτ2⟩ := htag (make_echo ht hi (by omega) hhead)
      exact hnotag τ hτ (by rw [hτ2, hrid])
end MoulinMajority.Key
