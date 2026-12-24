import Common.Hops.Statement.Boxes
/-! # The tools as one hypothesis

Long proofs take the tools for game hopping as one hypothesis, which `Proof/ToolsHold` meets. -/
namespace Common.Hop
/-- The claims of `Statement/Layers` and `Statement/Boxes`, together. -/
structure Tools : Prop where
  (composes : Composes) (plays : Plays) (owns : Owns) (passes : Passes) (meets : Meets) (hides : Hides) (valued : Valued)
  (simulates : Simulates) (fixes : Fixes) (renyi : Renyi) (tables : Tables) (keyed : Keys) (redraws : Redraws)
  (factors : Factors) (collides : Collides) (splits : Splits) (renames : Renames) (birthdays : Birthdays) (solves : Solves)
  (steps : StepsCompose)
end Common.Hop
