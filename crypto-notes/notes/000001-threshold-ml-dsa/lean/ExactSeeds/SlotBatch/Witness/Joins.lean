import ExactSeeds.SlotBatch.Witness.JoinDeployed
import ExactSeeds.SlotBatch.Proof.Joined.Size
import ExactSeeds.Joined.Witness.Joins
/-! # The names of 25 callers that count their own joins -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Common Joined
open SlotRuns (Engine)

/-- Counts of real size with `m` names. -/
def joining (m : ℕ) : Counts := ⟨⟨2 ^ 127, 2 ^ 100, 2 ^ 128, 2 ^ 72, m⟩, 2 ^ 127, 2 ^ 127, 7 * 2 ^ 70, 2 ^ 80⟩
/-- **25 callers with `2⁶²` joins each pass the cap of `Sized`,** and the figure holds up to `2⁶⁸` names. At `2⁷¹` the terms for
whole verdicts pass `2⁻¹²⁰`. -/
theorem joins_met (lever brief : Bool) : ∃ Γ : Profile, Wide Γ ∧ ∃ P : Deployment Γ, P.Ok (Engine.least brief) ∧
    Sized P.J 256 (joining (2 ^ 64)) brief ∧ ¬ Sized P.J 256 (joining (25 * 2 ^ 62)) brief ∧
    (∀ m ≤ 2 ^ 68, ∀ A, (P.J A).term (joining m) (Engine.least brief) + P.G.bound (joining m).runs (Engine.least brief) < machinery brief) ∧
    ∀ A, machinery false < (P.J A).term (joining (2 ^ 71)) (Engine.least false) := by
  obtain ⟨Γ, wide, P, ok, -, -, sized, -⟩ := deployed_met lever brief
  have cap (m : ℕ) (hm : m ≤ 2 ^ 64) : Sized P.J 256 (joining m) brief :=
    sized _ le_rfl le_rfl le_rfl le_rfl hm (by simp only [joining]; omega) le_rfl le_rfl
  have s := cap 0 (Nat.zero_le _)
  refine ⟨Γ, wide, P, ok, cap _ le_rfl, fun h => absurd (h.batches 0).2.2.1.2.1 (by simp only [joining]; omega), fun m hm A => ?_,
    fun A => ?_⟩
  · exact Joined.Proof.sizeAtJoins _ _ _ 256 (joining m) brief (s.batches A).1 (s.batches A).2.1 (ok.2 A).rings.2.2.1 s.runs
      (s.batches A).2.2 hm
  · exact (ExactSeeds.Joined.Witness.link_passes (s.batches A).1 _ _ _ rfl).trans_le
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
end ExactSeeds.SlotBatch.Witness.Join
