import Mathlib.Data.ZMod.Basic
/-!
# Functions on data

Data are described by lists of numbers (`../../Small/Ideal.lean`).
-/
namespace NistP.SmallBase.Trace

/-- What the functions on data give, and when they may be called. -/
structure Ideal where
  fn : String → List (List ℕ) → List (List ℕ)
  pre : String → List (List ℕ) → Prop

end NistP.SmallBase.Trace
