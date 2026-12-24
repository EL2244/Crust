import ExactSeeds.SlotBatch.Proof.Joined.SignsTop
import ExactSeeds.SlotBatch.Proof.Joined.SignsReal
import ExactSeeds.SlotBatch.Proof.Joined.SignsRun
import ExactSeeds.SlotBatch.Proof.Joined.SignsPage
import ExactSeeds.SlotBatch.Proof.Joined.Final
/-! # Honest parties sign, on a part of the batch and on all of it -/
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Common Setup

theorem signsPart : SignsPart :=
  signs_of_steps toWatched clashRare guessRare noMiss playCounts relabel marks (runs_of steps stays starts) stays realPasses pageLaw
    (runGood_of steps stays responseTrue)

variable {Γ : Profile} {G : SlotRuns.Engine Γ} {J : Setup Γ G} {C : Finset G.H} {x : J.Session} {k : ℕ}
theorem length_of_fits (X : x.Fits C k) : x.y.r.attempts.length = k := by rw [X.attempts.1]; simp
/-- A run on all attempts and gates is a run on a part. -/
theorem takes_of_fits (X : x.Fits C x.y.r.attempts.length) : x.Takes C x.y.r.attempts.length x.y.r.attempts.length x.y.r.gates :=
  ⟨⟨X.parse, X.read, X.back, X.honest, X.sets, X.attempts⟩, X.held, by have := X.sizes; omega⟩
theorem looped_whole {H a s g} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (le : k ≤ g) : x.looped H k g a s = (do
    let o ← Batch.openings J.D.batch x.y.r
    if ∀ i < k, o.Gives J.D.batch 0 x.y.r .low i then
      Completes.expected H a s x.msg fun mu => firstSome (Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu) k
    else pure (none, ∅, ∅)) := by
  simp only [Session.looped, ExactSeeds.Proof.Loop.expected_eq, ExactSeeds.Proof.Gated.gatedLoop H Γ.σ a.2 s _ k g h1 h2 le]

theorem signs : Signs := fun H Γ G J C a s x k k' n f g X h1 h2 keeps => by
  obtain rfl := length_of_fits X
  exact looped_whole (x := x) h1 h2 X.sizes.2.1 ▸ signsPart H Γ G J C a s x _ _ _ k' n f g (takes_of_fits X) h1 h2 keeps
end ExactSeeds.SlotBatch.Joined.Proof
