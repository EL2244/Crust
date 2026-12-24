import NistP.Small.Reading.Sound
import NistP.Small.Check.Stub
/-! # The text of the stubs, read line by line -/
namespace NistP.Small.Reading
open Isa Isa.Core Isa.X86

/-- The lines of Stub.file after its heading.  FASTP_TEXT places nothing, and FASTP_FUNC a name and endbr64 as FASTP_LOCAL does. -/
def stubLines (f : String) (D : Dump) : List String :=
  (((Stub.file f D).splitOn "\n").drop 2).filterMap fun l => if l.startsWith "FASTP_TEXT " then none else some (l.replace "FASTP_FUNC " "FASTP_LOCAL ")

/-- The lines hold the code and the labels that follow those of p. -/
def Follows (text : List String) (p : Program) (code : List Instr) (names : List (String × Nat)) : Prop :=
  Reads (parseRaw true) (symbols (p.labels ++ names) []) { placed := p.code.length } text ⟨code, names, [], []⟩

end NistP.Small.Reading
