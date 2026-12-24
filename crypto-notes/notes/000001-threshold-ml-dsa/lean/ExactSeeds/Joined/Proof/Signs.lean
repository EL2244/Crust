import ExactSeeds.Joined.Proof.SignsTop
import ExactSeeds.Joined.Proof.SignsReal
import ExactSeeds.Joined.Proof.SignsRun
import ExactSeeds.Joined.Proof.SignsPage
import ExactSeeds.Joined.Proof.Final
/-! # Honest parties sign -/
namespace ExactSeeds.Joined.Proof

theorem signsPart : SignsPart :=
  signs_of_steps toWatched clashRare guessRare noMiss playCounts relabel marks (runs_of steps stays starts) stays realPasses pageLaw
    (runGood_of steps stays responseTrue)
open Classical Common in
/-- With a gate for each attempt, the loop is that of the standard. -/
theorem looped_all {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} {x : J.Session} {C k} (X : x.Fits C k) (H : Bytes → Out)
    {a : Rho × Mat} {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) : x.looped H x.y.r.attempts.length x.y.r.gates a s = (do
      let o ← Batch.openings J.D.batch x.y.r
      if ∀ i < k, o.Gives J.D.batch 0 x.y.r .low i then
        Completes.expected H a s x.msg fun mu => firstSome (Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu) k
      else pure (none, ∅, ∅)) := by
  rw [Setup.Session.looped, X.lays.length, ExactSeeds.Proof.Loop.expected_eq, ExactSeeds.Proof.Loop.expected_eq,
    ExactSeeds.Proof.Gated.gatedLoop _ _ _ _ _ _ _ h1 h2 X.sizes.2.1]
theorem signs : Signs := fun H Γ G J C a s x k k' n f g X h1 h2 keeps => by
  rw [show x.sign H _ = x.signPart H _ x.y.r.attempts.length x.y.r.gates from rfl] at keeps ⊢
  rw [← looped_all X H h1 h2]
  exact (signsPart H Γ G J C a s x k _ _ k' n f g X.takes h1 h2 keeps).trans_eq (by rw [X.lays.length]; rfl)
end ExactSeeds.Joined.Proof
