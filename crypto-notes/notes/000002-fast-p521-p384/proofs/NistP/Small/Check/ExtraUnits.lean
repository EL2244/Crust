import NistP.Small.Check.Settle
import NistP.Small.Check.ExtraBounds
/-! # Further units for the programs of fastp_extend (searches) -/
namespace NistP.Small

/-- The units of d, as known to a search that goes on from them -/
def Done.known (d : Done) : List Ready := d.uses.reverse.map fun u => ⟨u.c, u.nArg, u.nOut, []⟩

def extraSecrets : List Nat := [20, 21, 22]
def extraPublics : List Nat := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 46, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 97]
def extraLong : List Nat := extraPublics ++ [56]     -- on P-521
def extraOutputs : List Nat := [38, 39, 44, 45, 61]

/-- The lengths of digests for which the run that reads eight of them is checked -/
def strides : List Nat := List.range 66

/-- Of the memory, only slots, digits, scratch and the results change, but to constants. -/
def Call.narrow (g : Call) (nD : Nat) (c : Isa.Contract) : Bool := c.post.all fun
  | (.cell b k, v) => b != nD + 2 || k < fieldAt || g.memOut.contains k || v == .inp (g.atControl + 1 + k) || (v matches .c _)
  | _ => true

namespace X86
open Isa Isa.Core Isa.X86
def moreUnits (p : Program) (F : Field) (d : Done) (D : Dump) (run : Dump → List Run) : Units := findUnits p F d.known ((F.paces.filter (·.headD 0 < 16)).map fun vs => run (D.paced (vs.headD 0)))

/-- CHECK, and REDUCE in place, for any bound -/
def boundJob (p : Program) (check : Bool) : Sym.Job :=
  let nD := p.data.length
  let cells (b first : Nat) : List (Place × Val) := (List.range 9).map fun k => (.cell b k, .inp (first + k))
  let j : Sym.Job := if check then
    { entry := (p.labels.lookup "Lu_check").getD 0, regions := [⟨nD, 0, 72, false⟩, ⟨nD + 1, 0, 72, false⟩, ⟨nD + 2, 0, 8, false⟩, ⟨nD + 2, 40, 48, true⟩], aligns := [], nArg := 19, pub := [], outs := [.cell (nD + 2) 5], steps := 0, uses := []
      pre := [(.reg rsi, .ptr nD 0), (.reg rdx, .ptr (nD + 1) 0), (.reg rsp, .ptr (nD + 2) 0), (.cell (nD + 2) 5, .inp 0), (.cell (nD + 2) 0, .inp 19)] ++ cells nD 1 ++ cells (nD + 1) 10 } else
    { entry := (p.labels.lookup "Lu_reduce").getD 0, regions := [⟨nD, 0, 72, true⟩, ⟨nD + 1, 0, 72, false⟩, ⟨nD + 2, 0, 8, false⟩, ⟨nD + 3, 256, 328, true⟩], aligns := [], nArg := 18, pub := [], steps := 0, uses := []
      outs := (List.range 9).map (.cell nD)
      pre := [(.reg rsi, .ptr nD 0), (.reg rdi, .ptr nD 0), (.reg rdx, .ptr (nD + 1) 0), (.reg rsp, .ptr (nD + 2) 0), (.reg 8, .ptr (nD + 3) 0), (.cell (nD + 2) 0, .inp 18)] ++ cells nD 0 ++ cells (nD + 1) 9 }
  { j with steps := (stepsUntil p j (.inp j.nArg)).getD 0 }

def boundUnits (p : Program) (F : Field) (d : Done) (D : Dump) (run : Dump → List Run) : List (Sym.Job × List Nat × (Judge ⊕ Bool)) :=
  let l := [true, false].map fun k => (boundJob p k, k)
  let known := d.known ++ l.filterMap fun x => (Sym.check p x.1).map fun r => ⟨r.1, r.2.nIn, r.2.outs.length, []⟩
  l.map (fun x => (x.1, [], .inr x.2)) ++ (findUnits p F known ((F.paces.filter (·.headD 0 < 16)).map fun vs => run (D.paced (vs.headD 0)))).map fun u => (u.1, u.2.1, .inl u.2.2)

/-- The run that reads eight digests of x.2 bytes -/
def eightOk (p : Program) (F : Field) (le : Nat → Nat → Bool) (d : Done) (D : Dump) (x : List Nat × Nat) : Bool :=
  foundOk (fun _ => fnOf p d (call p F (((D.paced (x.1.headD 0)).strided x.2).run 98))) fun f =>
    (D.strided x.2).judged 98 le d.means f (F.lanes == 0) && (F.tried x.1).all fun v =>
      let g := call p F (((D.strided x.2).paced v).run 98)
      wholly p d g fun r => r.2 = f && g.unwritten p.data.length r.1 && g.narrow p.data.length r.1
/-- The same run, with all that it leaves -/
def eightLeft (p : Program) (F : Field) (d : Done) (D : Dump) (x : List Nat × Nat) : Bool :=
  foundOk (fun _ => leftOf p d (call p F (((D.strided x.2).paced (x.1.headD 0)).run 98))) fun f => (F.tried x.1).all fun v => leavesOk p d (call p F (((D.strided x.2).paced v).run 98)) f
end X86
end NistP.Small
