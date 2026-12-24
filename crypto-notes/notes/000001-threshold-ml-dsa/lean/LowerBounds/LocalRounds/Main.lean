import LowerBounds.LocalRounds.Proof.Table
import LowerBounds.LocalRounds.Proof.Hull
/-! # Rounds of local tests: the theorems -/
namespace LowerBounds.LocalRounds

/-- Theorem K1. -/
theorem bytes : ClaimBytes := bytes_holds

/-- The second line of Table K1. -/
theorem table : ClaimTable := table_holds

/-- Lemma K2. -/
theorem blocks : ClaimBlocks := blocks_holds

/-- Lemma K2, line by line. -/
theorem lines : ClaimLines := lines_holds

/-- Attempts for a mean of rounds. -/
theorem attempts : ClaimAttempts := attempts_holds

end LowerBounds.LocalRounds
