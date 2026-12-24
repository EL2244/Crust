import NistP.Small.Reading.Sound
import NistP.Small.X86.Cleared
/-! # The text of the functions with faults -/
namespace NistP.Small.Reading
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

text_lines cleared "../X86/cleared.S"
/-- FASTP_FUNC places a name and endbr64, as FASTP_LOCAL does. -/
def asLocal (l : Str) : Str := if begins "FASTP_FUNC " l then "FASTP_LOCAL ".toList ++ l.drop 11 else l
found clearedChars : List (List ℕ) := cleared.map (·.toList.map Char.toNat)
found localChars : List (List ℕ) := cleared.map fun l => (asLocal l.toList).map Char.toNat
found localTail : List (List ℕ) := localChars.drop 3
found clearedMarks : List Mark := (marks (parseRaw true) {} ((chars localChars).map .ofList) [3, cleared.length]).1
found clearedKeys : Table := keyed (symbols Small.X86.Cleared.prog.labels [])
found clearedSpelled : List (List ℕ) := spelled clearedKeys

/-- STATUS: the program of X86/Cleared is the one in the text of X86/cleared.S. -/
theorem cleared_holds : Holds (parseRaw true) (cleared.take 2 ++ ["FASTP_TEXT cleared_code"]) (cleared.map fun l => .ofList (asLocal l.toList)) Small.X86.Cleared.prog := by
  have a : cleared = (chars clearedChars).map .ofList := by kernel_rfl
  have b : (chars clearedChars).map asLocal = chars localChars := by decide +kernel
  have c : (cleared.map fun l => String.ofList (asLocal l.toList)) = (chars localChars).map .ofList := by rw [a, ← b]; simp [Function.comp_def]
  rw [c]
  exact ⟨by kernel_rfl, [], reads (k := clearedKeys) (m := clearedMarks) (n := 1) (j := 3) (by kernel_rfl) (named (chars clearedSpelled) (by kernel_rfl) (by decide +kernel)) (by kernel_rfl) (by kernel_rfl)
    (by decide +kernel) fun | 0, _ => ⟨chars localTail, by kernel_rfl, by rw [parseRaw.t_eq]; decide +kernel⟩⟩

end NistP.Small.Reading
