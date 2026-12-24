import Rime.Model.FewerAttempts
/-! # Rime: the rows at which the witnesses run the game -/
namespace Rime
/-- The 20 listed rows with stock pieces. -/
def stockAll : List Row := rows.filter (·.dist = .uniform)
/-- All listed rows, each with its own K or fewer attempts. -/
def liveRows : List Row := allowed
end Rime
