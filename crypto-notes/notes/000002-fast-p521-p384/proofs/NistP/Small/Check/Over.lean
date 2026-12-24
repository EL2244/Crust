import NistP.SmallBase.Check.Blocks
import NistP.Small.Check.Plan
import NistP.Small.Check.Overlap
import NistP.Small.Check.Expect
/-!
# A call in two parts: the first does not touch out, the second does not touch in0 and in1

The first section is part of the statements; the rest is not trusted (Small/Over.lean).
-/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym

namespace Call
variable (g : Call) (A : Abi) (nD : Nat)

/-- All that has changed holds a constant or an address; registers and the stack may hold values of the caller's registers; a result lies at its place only, and so does a word of the memory that was not given. -/
def tidy (c : Contract) : Bool :=
  let outs := (g.outs A nD).toArray
  c.post.all fun e => match e.2 with
    | .c _ | .ptr .. | .code _ => true
    | .out j => outs[j]? == some e.1
    | .inp i => g.nArg ≤ i && (match e.1 with | .reg _ => true | .cell b _ => b == nD) || i == g.atControl || g.atControl < i && e.1 == .cell (nD + 2) (i - g.atControl - 1) && i - g.atControl - 1 < memoryWords
    | .low i _ => i == g.atControl
    | .any => false

/-- tidy; slots, digits, scratch and the given cells are zero, and so are the lowest margin bytes of the stack. -/
def wipes (margin : Nat) (c : Contract) : Bool :=
  let t := placeTrie (c.post.filterMap fun e => if e.2 == .c 0 then some e.1 else none)
  g.tidy A nD c && ((List.range fieldAt ++ g.memIn).map (Place.cell (nD + 2)) ++ (List.range (margin / 8)).map (Place.cell nD)).all fun pl => t.get pl.key == some pl

/-- The constants and the cells named in keeps are not written. -/
def unwritten (c : Contract) : Bool :=
  let t := placeTrie (c.post.map (·.1))
  (g.keeps ++ g.consts.map (·.1)).all fun k => (t.get (Place.cell (nD + 2) k).key).isNone
end Call

/-- With the routines that the word c names -/
def Dump.chosen (D : Dump) (c : Nat) : Dump := { D with constants := D.constants.set 169 c, choice := c }
/-- The runs that depend on the routines -/
def Dump.own (D : Dump) : List Nat := (if D.has 2 then [0, 2] else []) ++ (if D.has 3 then [1] else []) ++ (if D.has 3 || D.has 6 then [16, 18] else []) ++ if D.has 2 && D.has 3 || D.has 6 then [15] else []
/-- With v in the word PACE -/
def Dump.paced (D : Dump) (v : Nat) : Dump := { D with constants := D.constants.set 119 v }

/-- n bytes of a digest into T2. -/
def digestRun (D : Dump) (n : Nat) : Run :=
  { prog := [2 + 2 ^ 8 * n + 2 ^ 16 * slot 19, 0], consts := D.constants.zipIdx.map (·.swap), memOut := number9 (slot 19), in0 := n, secret := true
    keeps := (List.range memoryWords).filter fun k => k < slot 19 || slot 19 + 9 ≤ k }
def digestTree (n : Nat) {α δ : Type} (S : SmallBase.Trace.Sig α δ) : SmallBase.Trace.RTree δ :=
  .ret (Expect.fine S) [Expect.f S "status" [Expect.all S], Expect.f S "load" ((List.range n).map (S.call "items" · [S.inp 0]))]

/-! ## The check -/

partial def stepsUntil (p : Program) (j : Job) (exit : Val) : Option Nat := do
  let g := j.cfg p
  let S0 ← j.init p
  let mut (S, G, n) := (S0, Guard.init j S0, 0)
  while toVal j.nArg S.rip != exit do
    let x ← stepG g S G
    (S, G, n) := (x.1, x.2, n + 1)
  return n

/-- The steps until the call first reaches instruction i (a search). -/
def Done.reach (d : Done) (p : Program) (A : Abi) (g : Call) (i : Nat) : Nat := (stepsUntil p (g.job A p.data.length 0 d.uses.reverse) (.code i)).getD 0

/-- The whole call, cut after n steps. -/
def Done.over (d : Done) (p : Program) (A : Abi) (g : Call) (n steps : Nat) : Option (Contract × Fn) :=
  let nD := p.data.length
  (check2 p (g.job A nD 0 d.uses.reverse) (nD + 6) [nD + 4, nD + 5] n (steps - n)).filter fun r => d.calls r.2 && g.opens A nD r.1 && g.returns A nD r.1

end NistP.Small
