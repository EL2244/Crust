import Refine.MoulinMajorityFull.Proof.LevelPaceCalls
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

theorem mc_opening (h : Session G) (hf : SFit h) : MC h.opening (jobCost 33) fun r => ∀ h', r = some h' → SFit h' := by
  unfold Session.opening
  exact (mc_turn h hf).map_all' _ fun r hr h' e => by
    simp only [Option.map_eq_some_iff] at e; obtain ⟨_, _, rfl⟩ := e; exact hr
theorem mc_online (h : Session G) (hf : SFit h) (ts : List ℕ) (m : Bytes) (hts : ts.length ≤ 32) :
    MC (h.sign ts m) 1 fun r => SFit r.2 ∧ ∀ w, r.1 = some w → SFit w.1 := by
  obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := hf
  unfold Session.sign
  split
  · exact mc_pure ⟨⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩, fun w e => by simp at e⟩
  · rename_i D p eD
    split_ifs
    · exact mc_pure ⟨⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩, fun w e => by simp at e⟩
    · refine (MC.bind (c := 1) (c' := 0) (Q := fun _ => True) (mc_compute (cost_hashAt _ _)) fun dg _ => ?_).mono le_rfl
        (fun _ e => e)
      refine mc_pure ⟨⟨hT, hJ, hO, hTa, hL, hLog, hI, fun D' p' e => ?_⟩, fun w e => ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact hR D p eD
      · simp only [Option.some.injEq] at e; subst e
        exact ⟨hT, ⟨hR D p eD, hts⟩, by simp, by simp, fun _ => by simp, fun L e => by simp at e, fun I e => by simp at e,
          fun D p e => by simp at e⟩
theorem olds_batch_le (ok : G.Ok) (key : KeyInfo) (points : List ℕ) (tries : Size) :
    (Task.batch ((G.members key.committee).filter (G.point · ∈ points)) key tries).partyList.length ≤ 128 := by
  rw [Task.partyList, length_sort]
  exact (card_le_card (filter_subset _ _)).trans (Linking.Count.card_on ok key.committee)
theorem mc_opens (ok : G.Ok) (key : KeyInfo) (roster report : Bytes) (points : List ℕ) (tries : Size) (htr : tries.attempts ≤ 32)
    (fresh : Bytes × Bytes) : MC (opens (G := G) key roster report points tries fresh) (4 + jobCost 33)
    fun r => ∀ w, r = some w → SFit w.1 := by
  unfold opens
  dsimp only
  split
  rotate_left
  · exact mc_pure fun w e => by simp at e
  · rename_i i rest e
    have hT : TSmall (Task.batch ((G.members key.committee).filter (G.point · ∈ points)) key tries) :=
      ⟨olds_batch_le ok key points tries, rfl, htr⟩
    refine (MC.bind (c := 3) (c' := 1 + jobCost 33) (Q := fun _ => True) ?_ fun y _ => ?_).mono (by omega) (fun _ e => e)
    · exact mc_compute ((cost_ora _).next (c' := 2) (fun A => (cost_hashAt _ _).next (c' := 1)
        (fun _ => cost_hashAt _ _) le_rfl) le_rfl)
    · refine (MC.bind (c := 1) (c' := jobCost 33) (Q := fun _ => True) (mc_compute (cost_hashAt _ _)) fun r _ => ?_)
      refine (mc_opening _ ?_).map_all' _ fun o ho w e' => ?_
      · refine ⟨hT, ⟨hT.1, hT.2.2⟩, by simp, by simp, fun _ => by simp, fun L e => ?_, fun I e => by simp at e,
          fun D p e => by simp at e⟩
        simp only [Option.some.injEq] at e; subst e; simp
      · simp only [Option.map_eq_some_iff] at e'; obtain ⟨h', hh', rfl⟩ := e'; exact ho h' hh'
end Refine.MoulinMajorityFull.Level
