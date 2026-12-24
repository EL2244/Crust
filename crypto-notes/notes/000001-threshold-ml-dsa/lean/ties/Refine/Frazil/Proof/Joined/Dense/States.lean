import Refine.Frazil.Proof.Joined.Dense.Machine
import Refine.Frazil.Proof.Chained.Keygens
/-! # Batches and key generation on dense streams -/
noncomputable section
namespace Refine.Frazil.Joined.Dry
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Refine.Frazil.Batch
open seed_engine.run (Run)

theorem gives_plan (l : List (seed_engine.program.Wire × List ℕ)) (r : Run) : (l.foldl give r).plan = r.plan := by
  induction l generalizing r with
  | nil => rfl
  | cons g l ih => exact ih _
theorem worked_plan (sh B d r) : (worked sh B d r).run.plan = r.plan := by
  unfold worked; dsimp only; split
  exacts [rfl, gives_plan ..]
variable [X : Ext]
theorem taken_plan {k b r₀ a r} (e : Run.take r₀ k b = .ok (a, r)) (f : r₀.firm = none) : r.plan = r₀.plan :=
  (((Chained.counts_holds k b).2 r₀ f).1 a r e).1.1
/-- The claim, if the plans of the states that are reached have no link. -/
theorem wets_of (E : Engine)
    (batches : ∀ aes, Real X aes → Aligns X.toSeedEngine → ∀ sh k B, ShareOn Eleven sh → Either k → MadeOn sh k → Reaches aes sh k B →
      B.run.plan.link = none ∧ B.run.firm = none)
    (keys : ∀ aes, Real X aes → Aligns X.toSeedEngine → ∀ k K, Either k → Makes aes k K → ∀ r ∈ K.run, r.plan.link = none ∧ r.firm = none) : Wets := by
  refine ⟨zero_dense, fun D aes A Al k => ?_⟩
  have M {r x} (h : Reached aes x) (R : Runs r x) (n : r.plan.link = none) := machine (k := k) D E A.words h (R.fixed.1 ▸ n)
  refine ⟨fun x h n => machine D E A.words h n, fun hk => ⟨fun sh B b hs on h => ?_, fun K b h r₀ e₀ => ?_⟩⟩
  · obtain ⟨n, f⟩ := batches aes A Al sh k B hs hk on h
    exact ⟨fun x h R => (M h R n).2 _, fun r d y e _ h R => (M h R (by rw [worked_plan, taken_plan e f]; exact n)).1⟩
  · obtain ⟨n, f⟩ := keys aes A Al k K hk h r₀ e₀
    exact ⟨fun x h R => (M h R n).2 _, fun r σ g z y e _ w h R => (M h R (by rw [(Chained.between_frame w).1.1, taken_plan e f]; exact n)).1⟩

end Refine.Frazil.Joined.Dry
