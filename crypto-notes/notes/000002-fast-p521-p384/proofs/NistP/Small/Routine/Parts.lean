import NistP.Small.Tuned.GlueCode
import NistP.Small.Routine.CutCode
import NistP.Small.Check.Routine
/-! # The words that the handlers convert -/
namespace NistP.Small.X86.Routine
open Isa

def parts521 : Parts := ⟨cut.scalar, Tuned.parts.limbs, Tuned.parts.words⟩
def parts384 : Parts := ⟨{ cut.scalar with outs := cut.scalar.outs.take 6 }, ⟨9, [], (List.range 6).map .n⟩, ⟨6, [], (List.range 6).map .n ++ [.c 0, .c 0, .c 0]⟩⟩

end NistP.Small.X86.Routine
