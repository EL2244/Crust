import Isa.Sym.Exec
import NistP.Small.Check.Tape
/-!
# The contract of a whole call of a machine (part of the statements)

Bases, after the blocks of data: stack, program, memory, tables, in0, in1, out.  Inputs: the cells of the memory that are given,
the words of the tables, of in0 and of in1, the control register, the other cells of the memory, the old words of out; then what is only moved: the return address and the saved registers.  Results: the status, the words of out, the cells named.
-/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym

structure Abi where
  args : List Loc            -- program, memory, tables, in0, in1, out
  sp : Loc
  link : Option Loc          -- none: the return address lies at the stack pointer
  status : Loc
  saved : List Loc
  control : Option Loc       -- MXCSR: its low 16 bits come back
  fixed : List (Loc × W)     -- registers with known values at the call

def sysV : Abi := ⟨[7, 6, 2, 1, 8, 9], 4, none, 0, [3, 5, 12, 13, 14, 15], some Loc.mxcsr, []⟩

structure Call extends Run where
  entry : Nat
  stack : Nat                -- bytes below the stack pointer
  shown : List Nat := []     -- cells of the memory that hold any public word
  deriving Inhabited

namespace Call
variable (g : Call) (A : Abi) (nD : Nat)

def atControl : Nat := g.toRun.nArg
def nArg : Nat := g.atControl + 1 + memoryWords + cellsOf g.out
def above : Nat := if A.link.isNone then 8 else 0

def regions : List Region :=
  [⟨nD, 0, g.stack, true⟩, ⟨nD, g.stack, g.stack + above A, false⟩, ⟨nD + 1, 0, 8 * g.prog.length, false⟩, ⟨nD + 2, 0, 8 * memoryWords, true⟩,
    ⟨nD + 3, 0, 8 * g.tables, false⟩, ⟨nD + 4, 0, g.in0, false⟩, ⟨nD + 5, 0, g.in1, false⟩, (⟨nD + 6, 0, g.out, true⟩ : Region)].filter fun r => r.lo < r.hi

/-- The stack as the convention has it, and the memory on a cache line. -/
def aligns : List (Nat × Nat × Nat) := [(nD, 16, (16 - (g.stack + above A) % 16) % 16), (nD + 2, 64, 0)]

def cells (base first n : Nat) : List (Place × Val) := (List.range n).map fun k => (.cell base k, .inp (first + k))

def back : Place := match A.link with | some l => .reg l | none => .cell nD (g.stack / 8)

def known : Trie Val := g.memIn.zipIdx.foldl (fun t e => t.set e.1 (.inp e.2)) (g.consts.foldl (fun t e => t.set e.1 (.c (.ofNat 64 e.2))) Trie.empty)

def pre : List (Place × Val) :=
  (.reg A.sp, .ptr nD (.ofNat 64 g.stack)) :: A.args.zipIdx.map (fun e => (.reg e.1, .ptr (nD + 1 + e.2) 0)) ++
  A.fixed.map (fun e => (.reg e.1, .c e.2)) ++ A.control.toList.map (fun l => (.reg l, .inp g.atControl)) ++
  (g.back A nD, .inp g.nArg) :: A.saved.zipIdx.map (fun e => (.reg e.1, .inp (g.nArg + 1 + e.2))) ++
  g.prog.zipIdx.map (fun e => (.cell (nD + 1) e.2, .c (.ofNat 64 e.1))) ++
  (let t := g.known; (List.range memoryWords).map fun k => (.cell (nD + 2) k, (t.get k).getD (.inp (g.atControl + 1 + k)))) ++
  cells (nD + 3) g.tableAt g.tables ++ cells (nD + 4) g.in0At (cellsOf g.in0) ++ cells (nD + 5) g.in1At (cellsOf g.in1) ++
  cells (nD + 6) (g.atControl + 1 + memoryWords) (cellsOf g.out)

def outs : List Place := .reg A.status :: (List.range (cellsOf g.out)).map (.cell (nD + 6)) ++ g.memOut.map (.cell (nD + 2))

/-- All inputs of a program for public data may be observed. -/
def pubs : List Nat := if g.secret then g.shown.map (g.atControl + 1 + ·) else List.range g.nArg

def job (steps : Nat) (uses : List Use) : Job :=
  { entry := g.entry, regions := g.regions A nD, aligns := g.aligns A nD, pre := g.pre A nD, nArg := g.nArg, pub := g.pubs, outs := g.outs A nD, steps, uses }

/-- The call returns, with the stack pointer, the saved registers and the control register as the convention demands; on public data it leaves
the constants and the cells named in keeps as they were. -/
def returns (c : Contract) : Bool :=
  (g.secret || let t := placeTrie (let was := g.known; c.post.filterMap fun | (.cell b k, v) => if (was.get k).getD (.inp (g.atControl + 1 + k)) == v then none else some (.cell b k) | _ => none); (g.keeps ++ g.consts.map (·.1)).all fun k => (t.get (Place.cell (nD + 2) k).key).isNone) &&
  c.exit == .inp g.nArg && c.post.lookup (.reg A.sp) == some (.ptr nD (.ofNat 64 (g.stack + above A))) &&
  A.saved.zipIdx.all (fun e => c.post.lookup (.reg e.1) == some (.inp (g.nArg + 1 + e.2))) &&
  A.control.all (fun l => [some (.inp g.atControl), some (.low g.atControl 0)].contains (c.post.lookup (.reg l))) &&
  (g.outs A nD).zipIdx.all fun e => c.post.lookup e.1 == some (.out e.2)

def opens (c : Contract) : Bool :=
  c.entry == g.entry && c.regions == g.regions A nD && c.aligns == g.aligns A nD && c.pre == g.pre A nD && c.pub == g.pubs

end Call
end NistP.Small
