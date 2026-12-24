import NistP.Small.Reading.Sound
namespace NistP.Small.Reading
open Isa Isa.Core Isa.X86

/-- The check, on the text with a replaced by b. -/
def accepts (raw : Str → P RawInstr) (text : List String) (k : Table) (m : List Mark) (r : Read) (a b : String) : Bool :=
  let l := text.map fun x => (x.replace a b).toList
  (m.zip m.tail).all fun x => part raw k r x.1 x.2 (slice l (x.1.at 0) (x.2.at 0))

end NistP.Small.Reading
