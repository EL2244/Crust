import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
-- A copy of `Pingo.Squares.Statement.Scan`, cut to what is used here, with no constant changed.
/-! # The integer root

This is a tool for the proof of `Game.SpecNearHaar`, and no claim of Glaze reads it, while those of `Ml87/Pingo` do. -/
namespace Pingo.Squares

/-- The integer root `⌊√x⌋`. It is zero on negative numbers, where nothing here reads it. -/
def isqrt (x : ℤ) : ℤ := Int.sqrt x

end Pingo.Squares
