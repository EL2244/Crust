import NistP.Small.X86.Main
import NistP.Small.Dump.All
/-! # The runs of a writer show the whole table -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

def whole (D : Dump) : Bool := [0, 1, 3].all fun i =>
  ((D.pieces i).map (·.2.length)).sum == 1 + 2 * (Expect.places (D.consts.shape i) false).length && D.places' i == Expect.places (D.consts.shape i) false

/-- STATUS: the groups that the runs of a writer show are as many as the values of `Spread`, and the calls of table put them at the places that it names. -/
theorem writers_whole : [Dumps.ifma384, Dumps.ifma521, Dumps.ifma128384, Dumps.ifma128521, Dumps.avx2384, Dumps.avx2521, Dumps.mulx384, Dumps.mulx521].all whole = true := by kernel_decide
end NistP.Small.X86
