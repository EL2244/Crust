import Isa.Word.Text
import NistP.GoSmall.Check.Sixes
/-! # The functions of the subroutines of words384 -/
namespace NistP.GoSmall.Asm.Arm

fn_table sixes from "sixes.fn"

def sixTable : Isa.Sym.Trie Isa.Fn := [sixes.mul, sixes.mulAdd, sixes.sqr, sixes.add, sixes.sub].zipIdx.foldl (fun t x => t.set x.2 x.1) .nil

end NistP.GoSmall.Asm.Arm
