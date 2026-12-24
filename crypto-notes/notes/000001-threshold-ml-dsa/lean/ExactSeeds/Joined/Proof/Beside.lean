import ExactSeeds.Joined.Proof.BesideTop
import ExactSeeds.Joined.Proof.BesidePage
import ExactSeeds.Joined.Proof.BesideReal
import ExactSeeds.Joined.Proof.BesideRun
import ExactSeeds.Joined.Proof.Signs
/-! # Honest parties sign beside corrupt ones that follow the code -/
namespace ExactSeeds.Joined.Proof

theorem signsPartBeside : SignsPartBeside :=
  Aside.signs_of_steps toWatched clashRare guessRare noMiss playCounts relabel marks (runs_of steps stays starts) stays
    Aside.realPasses Aside.pageLaw (Aside.runGood_of steps stays responseTrue pointsTrue)
theorem signsBeside : SignsBeside := fun H Γ G J C a s x lead salt k k' n f g X h1 h2 keeps => by
  rw [show x.signBeside H C _ lead salt = x.signPartBeside H C _ x.y.r.attempts.length x.y.r.gates lead salt from rfl] at keeps ⊢
  rw [← looped_all X H h1 h2]
  exact (signsPartBeside H Γ G J C a s x lead salt k _ _ k' n f g X.takes h1 h2 keeps).trans_eq (by rw [X.lays.length])
end ExactSeeds.Joined.Proof
