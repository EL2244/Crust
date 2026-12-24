import NistP.Small.Clang.Any
/-! # The point inside the key or peer, for all values of cpu: the driver (part of the statements) -/
namespace NistP.Small.Clang
open NistP.Small.Text

/-- As anyPreparer, with the point from word j of the key or peer on. -/
def insider (D : Dump) (head : List ℕ) (skew i mask value j : ℕ) (objects : ℕ) : String :=
  let at' := 36 + Seam.words D i + workWords
  edits (preparer D head (head.getD stampAt 0) skew i (some j) objects) [(s!"int fastp_prepare{i}(", pace ++ s!"int fastp_prepare{i}("),
    (", copy(words, was,", s!";\n  {lay "was" at' mask value}  was[CHOICE] = in[{at' + 2}];\n  copy(words, was,")]

end NistP.Small.Clang
