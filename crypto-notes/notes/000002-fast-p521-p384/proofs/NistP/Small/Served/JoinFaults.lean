import NistP.Small.Served.Joined
import NistP.Small.Prep.Joined
import NistP.Small.Init.Joined
import NistP.Small.Init.Chain
import NistP.Small.Dump.Data
import NistP.Small.X86.Machine
import NistP.Small.A64.Setup384
import NistP.Small.A64.Machine
import NistP.Kernel.Written
/-! # Controls: the checks on which the joins rest refuse dumps, layouts and lists that do not fit -/
namespace NistP.Small.JoinFaults
open Isa Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

def shape (D : Dump) (i : ℕ) (f : SmallBase.Shape → SmallBase.Shape) : Dump := { D with combs := D.combs.modify i fun c => { c with shape := f c.shape } }
def asked (call : Run → Call) (free : List ℕ) (D : Dump) : Bool := D.numbers.all fun i =>
  let r := D.runOf i; (call r).consts.filter (·.1 != 169) == r.consts.filter (!(169 :: free).contains ·.1) && (!free.contains 119 || (call r).keeps.contains 119)
def x86 (f : String) := X86.call X86.machine (X86.field f)
def a64 := A64.call A64.machine A64.field384

#control passes : (Text.fit mulx384 && Text.fit ifma521 && Prep.fit mulx521 (X86.state mulx521) (X86.inState mulx521) 3 && Prep.fit Dumps.neon384 A64.state A64.inState 0 && Init.fit mulx384 && Init.laid mulx384 &&
    asked (x86 "mulx384") [109, 119, 129] mulx384 && asked (x86 "ifma384") [109, 129] ifma384 && asked a64 [109, 119] Dumps.neon384) = true

/-- a constant more or fewer among those that are free. -/
#control free : [asked (x86 "mulx384") [109, 129] mulx384, asked (x86 "mulx384") [109, 119, 129, 0] mulx384, asked (x86 "ifma384") [109, 119, 129] ifma384, asked a64 [109, 119, 129] Dumps.neon384, asked a64 [109] Dumps.neon384].any id = false

/-- the state of another field, cells outside the scratch and the elements, the scratch one word off, arguments left in place, elements in twelve words where they fill them. -/
#control states : [Prep.fit mulx521 (X86.state ifma521) (X86.inState mulx521) 3, Prep.fit mulx521 (X86.state mulx521) (X86.inState ifma521) 3, Prep.fit mulx384 (X86.state mulx384 ++ [109]) (X86.inState mulx384) 0,
    Prep.fit mulx384 (X86.state mulx384).tail (X86.inState mulx384) 0, Prep.fit mulx384 (X86.state mulx384) id 0, Prep.fit ifma521 (X86.state mulx521) (X86.inState mulx521) 1].any id = false

/-- too many tables, a peer's comb with other tables than the second comb of G, a writer without pieces. -/
#control layouts : [Init.laid (shape mulx384 0 ({ · with count := 50 })), Init.laid { mulx384 with combs := mulx384.combs.modify 3 fun c => { c with at' := c.at'.dropLast } }, Init.fit { mulx384 with writers := [[], [], [], []] }].any id = false

/-- joins_seeded.py tells dumps by their names: they differ in their programs or constants. -/
#control distinct : ([ifma384, ifma521, ifma128384, ifma128521, mulx384, mulx521, avx2384, avx2521, Dumps.neon384, Dumps.neon521, Dumps.sve384, Dumps.sve521, Dumps.words384].map fun D : Dump => (D.programs, D.constants)).Nodup

end NistP.Small.JoinFaults
