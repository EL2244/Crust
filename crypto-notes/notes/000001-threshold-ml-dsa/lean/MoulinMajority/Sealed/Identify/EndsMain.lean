import MoulinMajority.Sealed.Identify.Proof.EndsSign
/-! # The theorems on loads and phases that end with no finding -/
namespace MoulinMajority.Sealed.Identify
theorem log_changes_nothing : Same := Sure.same
theorem ends_true : EndsTrue := Sure.endsTrue
theorem ends_sign : EndsSign := Sure.endsSign
theorem ends_sign_alone : EndsSignAlone := Sure.signAlone ends_sign
theorem sign_figures : SignFigures := Sure.signFigures
theorem log_costs_nothing : KeptTied := Sure.keptTied
theorem batch_logs : BatchLogs := Sure.batchLogs
end MoulinMajority.Sealed.Identify
