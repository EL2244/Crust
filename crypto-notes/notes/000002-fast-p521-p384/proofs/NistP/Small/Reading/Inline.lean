import NistP.Small.Reading.Sound
import NistP.Small.A64.Inline
/-! # The text of the crate's inline assembly -/
namespace NistP.Small.Reading
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

text_lines inline "../A64/inline.S"
found inlineMarks : List Mark := (marks (A64.parseRaw · A64.anyVl) {} inline [4, inline.length]).1
found inlineKeys : Table := keyed (symbols Small.A64.rest.labels [])
found inlineSpelled : List (List ℕ) := spelled inlineKeys
found inlineChars : List (List ℕ) := (inline.drop 4).map (·.toList.map Char.toNat)

/-- STATUS: the program `rest` of registers_cleared is the one in the text of A64/inline.S. -/
theorem inline_holds : Holds (A64.parseRaw · A64.anyVl) ["#include \"fastp_asm_a64.h\"", "/* Written by returns.py; do not edit. */", "#@ vl any", "FASTP_TEXT small_inline"] inline Small.A64.rest :=
  ⟨by decide +kernel, [], reads (k := inlineKeys) (m := inlineMarks) (n := 1) (j := 4) (by kernel_rfl) (named (chars inlineSpelled) (by kernel_rfl) (by decide +kernel)) (by decide +kernel) (by kernel_rfl)
    (by decide +kernel) fun | 0, _ => ⟨chars inlineChars, by kernel_rfl, by rw [A64.parseRaw.t_eq]; decide +kernel⟩⟩

end NistP.Small.Reading
