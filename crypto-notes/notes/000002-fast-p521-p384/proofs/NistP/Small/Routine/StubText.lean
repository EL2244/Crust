import NistP.Small.X86.StubText
import NistP.Small.Check.Routine
/-! # The text of the stubs of the programs with routines -/
namespace NistP.Small.Reading

/-- The lines of Routine.file after its heading, as `stubLines`. -/
def routineLines (l : List (Nat × String × Dump × Nat × List Nat)) : List String :=
  (((X86.Routine.file l).splitOn "\n").drop 2).filterMap fun l => if l.startsWith "FASTP_TEXT " then none else some (l.replace "FASTP_FUNC " "FASTP_LOCAL ")

end NistP.Small.Reading
