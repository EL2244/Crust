import ExactSeeds.Proof.GuessTop
import ExactSeeds.Proof.GuessRun
import ExactSeeds.Proof.ValuesTests
/-! # A guess of an answer that no release gave -/
namespace ExactSeeds.Proof
open ExactSeeds.Online

theorem guessAmong (N : ℕ) : GuessAmong N := Guess.guessAmong_of lowTest guessRun N
end ExactSeeds.Proof
