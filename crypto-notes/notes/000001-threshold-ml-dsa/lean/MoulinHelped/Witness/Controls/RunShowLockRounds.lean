import MoulinHelped.Witness.Controls.RunShowLockEnds
import MoulinHelped.Witness.Controls.RunShowLockRound
open Common.Hop MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem val_rounds_skip (T : Table G3) (δ : Party G3 → ℕ → Pair)
    (fin : Moulin.Fp → World G3 × (U1 G3).σ → ENNReal) (s : (U1 G3).σ) {N : ℕ} (hcalm : CalmC t3 T δ walkR N)
    (w : World G3) (hw : HalfC t3 T δ walkR cIdx 0 ∅ w) (hlen : w.runs.length = 3) :
    ∀ i, i + 2 ≤ N → ∀ k, ∃ w', HalfC t3 T δ walkR cIdx i ∅ w' ∧ w'.runs.length = 3 ∧ w'.committed = w.committed ∧
      Hop.val (stepC (memberC false true true) true Task.plan (copyMode T δ)) fin (walkRounds (k + i) 0 (bodies T δ 0))
        (skipW w, s) =
      Hop.val (stepC (memberC false true true) true Task.plan (copyMode T δ)) fin (walkRounds k i (bodies T δ i))
        (skipW w', s)
  | 0, _, k => ⟨w, hw, hlen, rfl, rfl⟩
  | i + 1, hi, k => by
    obtain ⟨w₁, hw₁, hl₁, hp₁, hv₁⟩ := val_rounds_skip T δ fin s hcalm w hw hlen i (by omega) (k + 1)
    have hfly (j : Party G3) : ∃ m k, Witness.after t3 j (LC t3 T δ walkR (i + 1)) = .send m k := by
      obtain ⟨m, k, h, -, -⟩ := hcalm.fly (i + 1) (by omega) j (by simp [t3_old])
      exact ⟨m, k, h⟩
    have hnl (j : Party G3) (m : Outgoing G3 (PartyState G3)) (k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3))
        (h : Witness.after t3 j (LC t3 T δ walkR (i + 1)) = .send m k) : ¬ m.step matches .commit :=
      no_lock_before hcalm (by omega) (by simp [t3_old]) h
    obtain ⟨w₂, hw₂, hl₂, hp₂, hv₂⟩ := val_round_skip T δ fin s (N := N) (n := i) (by omega) hcalm hw₁ hl₁ hfly hnl k
    refine ⟨w₂, hw₂, hl₂, hp₂.trans hp₁, ?_⟩
    rw [show k + (i + 1) = k + 1 + i by omega, hv₁, hv₂]
end MoulinHelped.Ablation.Game
