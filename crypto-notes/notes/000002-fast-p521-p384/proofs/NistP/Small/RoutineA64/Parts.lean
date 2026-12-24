import NistP.Small.Tuned.GlueCode
import NistP.Small.RoutineA64.CutCode
import NistP.Small.Check.RoutineA64
/-! # The words that the handler converts -/
namespace NistP.Small.A64.Routed
open Isa NistP.Small.X86

def parts521 : Parts := ⟨cut.scalar, Tuned.parts.limbs, cut.words⟩
def parts384 : Parts := ⟨{ cut.scalar with outs := cut.scalar.outs.take 6 }, ⟨9, [], (List.range 6).map .n⟩, ⟨6, [], (List.range 6).map .n ++ [.c 0, .c 0, .c 0]⟩⟩

end NistP.Small.A64.Routed
