import Isa.A64.Abi
/-!
# Signatures of routines

A routine takes words and pointers in the argument registers. A signature gives the contract of the machine model: the registers and
memory that the routine reads, writes and preserves, and which inputs are public.
-/
namespace PQ
open Isa Isa.Core Isa.X86

/-- Bytes `lo .. hi-1` of a buffer; `lo` is a multiple of 8. -/
abbrev Span := Nat × Nat

def Span.cells (b : Nat) (s : Span) : List Place := (List.range' (s.1 / 8) ((s.2 + 7) / 8 - s.1 / 8)).map (.cell b)

inductive Param where
  /-- A word in the register. -/
  | word (pub : Bool)
  /-- A word of the given value. -/
  | const (v : Nat)
  /-- A pointer to `size` bytes. The words of `ins` are inputs, those of `outs` results, those of `junk` may be overwritten;
  all others keep their values. -/
  | buffer (size align : Nat) (ins outs junk : List Span) (pub : Bool)
  /-- A pointer to `size` bytes that are only read. The words of `ins` are inputs, and the `n` words from byte `first` on are
  pointers. The bytes `s` of each object pointed to are inputs. -/
  | pointers (size align : Nat) (ins : List Span) (pub : Bool) (first n : Nat) (s : Span)
  deriving Repr, Inhabited

def Param.input (size : Nat) (align := 1) (pub := false) : Param := .buffer size align [(0, size)] [] [] pub
/-- `spare` bytes after the result may be overwritten. -/
def Param.output (size : Nat) (align := 1) (spare := 0) : Param :=
  .buffer (size + spare) align [] [(0, size)] (if spare = 0 then [] else [(size, size + spare)]) false
/-- A pointer that is not dereferenced. -/
def Param.unused : Param := .buffer 0 1 [] [] [] false
def Param.both (size : Nat) (align := 1) : Param := .buffer size align [(0, size)] [(0, size)] [] false
def Param.scratch (size : Nat) (align := 64) : Param := .buffer size align [] [] [(0, size)] false

structure Sig where
  a64 : Bool
  params : List Param
  /-- Bytes of stack below the return address (x86-64) or below sp. -/
  stack : Nat := 0
  /-- The value in rax or x0 is the last result. -/
  status : Bool := false
  /-- x86-64: MXCSR is 0x1fbf at the call, under which the model does not leak the operands of vector multiplications. -/
  mx : Bool := true
  deriving Repr, Inhabited

namespace Sig
variable (g : Sig) (nD : Nat)

def arg (i : Nat) : Loc := if g.a64 then A64.argReg i else argReg i
def sp : Loc := if g.a64 then A64.spLoc else Isa.rsp
def value : Loc := if g.a64 then A64.ret else Isa.rax
/-- Callee-saved registers. -/
def saved : List Loc :=
  if g.a64 then (List.range 11).map (fun i => A64.xLoc (19 + i)) ++ (List.range 8).map fun i => Loc.v (8 + i) 0
  else [3, 5, 12, 13, 14, 15]
/-- Registers outside the contract, which hold at the return what they held at the call. -/
def fixed : List Loc := if g.a64 then [A64.xLoc 18, A64.fpcrLoc, A64.ditLoc] else if g.mx then [] else [Loc.mxcsr]
def control : List (Place × Val) := if !g.a64 && g.mx then [(.reg Loc.mxcsr, .c 0x1fbf)] else []
/-- The location of the return address. -/
def link : Place := if g.a64 then .reg A64.link else .cell nD (g.stack / 8)

/-! Base `nD` is the lowest address of the stack area, base `nD + 1 + i` argument `i`, base `nD + 16 + j` pointer `j` of a list of pointers
(a routine has one such list at most). -/

def regions : List Region :=
  (if g.stack = 0 then [] else [⟨nD, 0, g.stack, true⟩]) ++ (if g.a64 then [] else [⟨nD, g.stack, g.stack + 8, false⟩]) ++
  g.params.zipIdx.flatMap fun
    | (.buffer n _ _ o j _, i) => if n = 0 then [] else [⟨nD + 1 + i, 0, n, !(o ++ j).isEmpty⟩]
    | (.pointers size _ _ _ _ n s, i) => ⟨nD + 1 + i, 0, size, false⟩ :: (List.range n).map fun j => ⟨nD + 16 + j, s.1, s.2, false⟩
    | _ => []

def aligns : List (Nat × Nat × Nat) :=
  (nD, 16, ((if g.a64 then 16 else 24) - g.stack % 16) % 16) ::
  g.params.zipIdx.filterMap fun
    | (.buffer _ a .., i) | (.pointers _ a .., i) => if a = 1 then none else some (nD + 1 + i, a, 0)
    | _ => none

/-- The locations of the inputs, and whether they are public. -/
def ins : List (Place × Bool) :=
  g.params.zipIdx.flatMap fun
    | (.word pub, i) => [(.reg (g.arg i), pub)]
    | (.buffer _ _ l _ _ pub, i) => (l.flatMap (Span.cells (nD + 1 + i))).map (·, pub)
    | (.pointers _ _ l pub _ n s, i) => (l.flatMap (Span.cells (nD + 1 + i))).map (·, pub) ++
        (List.range n).flatMap fun j => (s.cells (nD + 16 + j)).map (·, false)
    | _ => []

def outs : List Place :=
  (g.params.zipIdx.flatMap fun
    | (.buffer _ _ _ l _ _, i) => l.flatMap (Span.cells (nD + 1 + i))
    | _ => []) ++ if g.status then [.reg g.value] else []

def junk : List Place :=
  Span.cells nD (0, g.stack) ++ g.params.zipIdx.flatMap fun
    | (.buffer _ _ _ _ l _, i) => l.flatMap (Span.cells (nD + 1 + i))
    | _ => []

def pointers : List (Place × Val) :=
  g.params.zipIdx.flatMap fun
    | (.const v, i) => [(.reg (g.arg i), .c (BitVec.ofNat 64 v))]
    | (.buffer .., i) => [(.reg (g.arg i), .ptr (nD + 1 + i) 0)]
    | (.pointers _ _ _ _ first n _, i) => (.reg (g.arg i), .ptr (nD + 1 + i) 0) ::
        (List.range n).map fun j => (.cell (nD + 1 + i) (first / 8 + j), .ptr (nD + 16 + j) 0)
    | _ => []

/-- The number of input words. -/
def size : Nat := (g.ins 0).length

/-- The values of the callee-saved registers follow the inputs. -/
def kept : List (Place × Val) := g.saved.zipIdx.map fun e => (.reg e.1, .inp (g.size + e.2))

def rest : List (Place × Val) :=
  (.reg g.sp, .ptr nD (BitVec.ofNat 64 (if g.a64 then g.stack else g.stack + 8))) :: g.control ++ g.kept ++
  ((List.range Loc.count).filter fun l =>
    !(g.sp :: g.saved ++ g.fixed).contains l && !(g.status && l == g.value) && !(!g.a64 && l == Loc.mxcsr)).map (fun l => (.reg l, .any)) ++
  (g.junk nD).map (·, .any)

def contract (entry : Nat) : Contract where
  entry := entry
  regions := g.regions nD
  aligns := g.aligns nD
  pre := (.reg g.sp, .ptr nD (BitVec.ofNat 64 g.stack)) :: g.control ++ g.pointers nD ++
    (g.ins nD).zipIdx.map (fun e => (e.1.1, .inp e.2)) ++ g.kept ++ [(g.link nD, .inp (g.size + g.saved.length))]
  post := (g.outs nD).zipIdx.map (fun e => (e.1, .out e.2)) ++ g.rest nD
  exit := .inp (g.size + g.saved.length)
  pub := ((g.ins nD).zipIdx.filter (·.1.2)).map (·.2)

/-- The input words among the words of the contract. -/
def words (x : List W) : List W := (List.range g.size).map (x.getD · 0)

end Sig

end PQ
