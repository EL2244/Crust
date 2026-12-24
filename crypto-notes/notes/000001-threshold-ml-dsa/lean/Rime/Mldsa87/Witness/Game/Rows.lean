import Rime.Mldsa87.Model.FewerAttempts
/-! # Rime at ML-DSA-87: the rows at which the witnesses run the game -/
namespace Rime.Mldsa87.MaskedForm
/-- The 20 listed rows with stock pieces. -/
def stockAll : List Row := rows.filter (·.dist = .uniform)
/-- The first two listed rows, 2 of 2 and 2 of 3 with Gaussian pieces, and the rows with stock pieces. -/
def liveListed : List Row := rows.take 2 ++ stockAll
/-- The same rows, each with its own K or fewer attempts. -/
def liveRows : List Row := liveListed.flatMap Row.fewer
end Rime.Mldsa87.MaskedForm
