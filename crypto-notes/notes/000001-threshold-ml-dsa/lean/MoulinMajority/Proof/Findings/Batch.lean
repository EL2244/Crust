import MoulinMajority.Proof.Findings.Late
import MoulinMajority.Proof.Findings.UnionBase
import MoulinMajority.Proof.PostPut
open Shared.Gauss
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem avg_zero_of_support {β : Type} (p : PMF β) (φ : β → ℝ≥0∞) (hz : ∀ r ∈ p.support, φ r = 0) : avg p φ = 0 := by
  unfold avg
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ p.support
  · rw [hz r hr, mul_zero]
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr, zero_mul]

theorem batch_le_early (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) (m : CoordRuns G)
    (b : B.σ) (z : St (later G g)) :
    hubChance g B (batch S i key K n) m b (fun y => ∃ f ∈ y.1, ¬ f.Nonempty) z ≤
      hubChance g B (coordBeforeCommit (.batch S.toFinset key K) key ((Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i)
        {} {} 0) m b (fun y => ∃ f, y = .inl f ∧ ¬ f.Nonempty) z := by
  unfold hubChance runsBeside
  rw [batch_eq, StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
  unfold Hop.val
  refine Tool.Hyb.avg_mono _ fun r => ?_
  rcases r with ⟨⟨⟨a, m'⟩, b'⟩, z'⟩
  cases a with
  | inl f =>
    dsimp only
    have e : StateT.run (batchTail (Task.batch S.toFinset key K) i key n (Sum.inl f)) m' = pure ((some f, false), m') := rfl
    rw [e]
    show avg (PMF.pure _) _ ≤ _
    rw [avg_pure]
    by_cases hf : f.Nonempty <;> simp [hf]
  | inr k =>
    refine le_trans (le_of_eq ?_) zero_le
    dsimp only
    refine avg_zero_of_support _ _ fun r hr => ?_
    have hw := Wp.sound B (batchTail_some (μ := realMode G g) (Task.batch S.toFinset key K) i key n (.inr k) m' z') b' r hr
    rw [if_neg]
    push Not
    intro f hf
    exact (hw f hf).resolve_right (by simp)

end MoulinMajority.Find
