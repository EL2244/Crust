import Refine.StatelessKeygen.Witness.Run
import Refine.StatelessKeygen.Proof.Restart
/-! # The premises of the claim on restarts are met -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Common Rust Classical

/-- A calm run under sound calls reaches a final state with no colliding sets, so restore takes its disk back. -/
def RestartMet : Prop := ∃ (C : Calls) (j : ℕ) (u : Purpose) (sk : Bytes) (p : Party), C.Sound j u sk ∧
  Reached C j u sk Calm p ∧ p.final.isSome ∧ ¬ (C.env u).SetsCollide p
theorem restartMet : RestartMet := by
  obtain ⟨-, f, hf, -⟩ := repaired [] (zeros 64) (v := .replicate 20 0) List.length_replicate
  refine ⟨calls, 0, purpose, [], (env.onRepair (fresh [] (zeros 64)) list deals [] (replies (.replicate 20 0)) (sigs [1, 2])
    (sigs [0, 1, 2])).2, ⟨by decide, fun _ _ => zeros_length _, fun _ _ e => by cases e; exact ⟨zeros_length _, rfl⟩⟩,
    .next (.new (drawn [] [])) ⟨(repairing (.replicate 20 0)).bytes, .inl ?_⟩ nofun, Option.isSome_iff_exists.2 ⟨f, hf⟩, ?_⟩
  · simp only [Setting.answer, roundTrips_hold.request _ (repairing_whole List.length_replicate)]; rfl
  · rintro ⟨g, -, k, hk, W, i, -, x, hx, -⟩
    have none {q : Party} (h : q.disk.last = none) (f r s) : ∀ k ∈ (env.ending q f r s).2.disk.last, x ∉ k.sets W i := by
      simp only [Setting.ending, sig_eq, h]
      split_ifs <;> simp [h]
    simp only [Setting.onRepair] at hk
    split_ifs at hk
    · cases hk
    · split at hk
      iterate 2 cases hk
      exact none rfl _ _ _ k hk hx
    all_goals cases hk

end Refine.StatelessKeygen.Witness
