import Isa.Sym.Exec
/-!
# Symbolic execution of code whose addresses are data

All general registers hold words.  Constant data is read as in the executor `Isa.Sym`.  A load from an address
that is a word gives fresh nodes (a call of function number `size`, which reads the memory at the start); a store to
such an address is written to a log; a branch on a word is followed on both sides.
-/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

structure Store where
  addr : Atom
  size : Nat
  words : List Atom
  deriving DecidableEq, Repr, Inhabited

structure Load where
  addr : Atom
  size : Nat
  first : Nat      -- the node of its first word
  tab : Option (Nat × W × Nat) := none   -- a table: block of data, offset to which `addr` is added, alignment
  deriving Repr, Inhabited

/-- The number of the function that reads a table. -/
def tableId (size b : Nat) (off : W) : Nat := size + 256 * (b + 1) + 2 ^ 24 * off.toNat

structure Run where
  regs : Trie SV
  rip : SV
  leaks : List Atom
  loads : List Load          -- newest first
  stores : List Store        -- newest first
  asm : List (Atom × Bool)   -- branches passed: the condition, and whether it is not zero

def nodesFrom (i : Nat) : Nat → List SV
  | 0 => []
  | n + 1 => .n i :: nodesFrom (i + 1) n

/-- An access at an address that is a word. -/
def wordAccess (g : Cfg) (i : Nat) (R : Run) (B : Bld) (x : Access) :
    Option (List SV × List Atom × List Load × List Store × Bld) :=
  match evalE g i R.regs [] x.addr B with
  | (v, B) =>
    match toAtom v B with
    | none => none
    | some (a, B) =>
      if Nat.beq x.align 1 && Nat.blt 0 x.size && Nat.blt x.size 256 then
        if x.store.isEmpty then
          if x.load then
            some (nodesFrom B.next ((x.size + 7) / 8), a :: R.leaks, ⟨a, x.size, B.next, none⟩ :: R.loads, R.stores,
              B.push (.app x.size [a] ((x.size + 7) / 8)))
          else none
        else if x.load then none else
          match evalList g i R.regs [] x.store B with
          | (ws, B) =>
            match toAtoms ws B with
            | none => none
            | some (as, B) => some ([], a :: R.leaks, R.loads, ⟨a, x.size, as⟩ :: R.stores, B)
      else none

def tableAccess (g : Cfg) (i : Nat) (R : Run) (B : Bld) (x : Access) :
    Option (List SV × List Atom × List Load × List Store × Bld) :=
  match splitAddr g i R.regs B x.addr with
  | none => wordAccess g i R B x
  | some (b, off, a, B) =>
    if x.store.isEmpty && x.load && Nat.blt 0 x.size && Nat.blt x.size 256 && Nat.blt b 65535 then
      some (nodesFrom B.next ((x.size + 7) / 8), a :: R.leaks, ⟨a, x.size, B.next, some (b, off, x.align)⟩ :: R.loads, R.stores,
        B.push (.app (tableId x.size b off) [a] ((x.size + 7) / 8)))
    else none

def direct (g : Cfg) (i : Nat) (R : Run) (B : Bld) : Option Access → Bool
  | none => true
  | some x => (evalAddr g i R.regs x B).isSome

def noStore : Option Access → Bool
  | none => true
  | some x => x.store.isEmpty

def access (g : Cfg) (m : SMem) (i : Nat) (R : Run) (B : Bld) (acc : Option Access) :
    Option (List SV × List Atom × List Load × List Store × Bld) :=
  match (if noStore acc && direct g i R B acc then doAccess g i R.regs m R.leaks B acc else none) with
  | some (ld, _, lk, B) => some (ld, lk, R.loads, R.stores, B)
  | none =>
    match acc with
    | none => none
    | some x => tableAccess g i R B x

/-- The next instruction; `way` is the side taken at a branch on a word. -/
def next (g : Cfg) (i : Nat) (regs : Trie SV) (ld : List SV) (way : Option Bool) (B : Bld) :
    Next → Option (SV × Option Atom × Bld)
  | .branch c t =>
    match way with
    | none => (doNext g i regs ld [] [] B (.branch c t)).map fun r => (r.1, none, r.2.2.2)
    | some b =>
      match evalE g i regs ld c B with
      | (vc, B) =>
        match toAtom vc B with
        | none => none
        | some (a, B) =>
          match evalE g i regs ld t B with
          | (v, B) => some (if b then v else .code (i + 1), some a, B)
  | nx => if way.isSome then none else (doNext g i regs ld [] [] B nx).map fun r => (r.1, none, r.2.2.2)

def micro (g : Cfg) (m : SMem) (i : Nat) (μ : Micro) (way : Option Bool) (R : Run) (B : Bld) : Option (Run × Bld) :=
  match access g m i R B μ.acc with
  | none => none
  | some (ld, lk, loads, stores, B) =>
    match evalSets g i R.regs ld μ.sets R.regs B with
    | none => none
    | some (out, B) =>
      match setUndef μ.undef out with
      | none => none
      | some out =>
        match doLeaks g i R.regs ld μ lk B with
        | none => none
        | some (lk, B) =>
          match evalList g i R.regs ld μ.require B with
          | (rq, B) =>
            match addAsserts rq B with
            | none => none
            | some B =>
              match next g i R.regs ld way B μ.next with
              | none => none
              | some (rip, none, B) => some (⟨out, rip, lk, loads, stores, R.asm⟩, B)
              | some (rip, some a, B) => some (⟨out, rip, a :: lk, loads, stores, (a, way.getD false) :: R.asm⟩, B)

def step (g : Cfg) (m : SMem) (way : Option Bool) (R : Run) (B : Bld) : Option (Run × Bld) :=
  match R.rip with
  | .code i =>
    match (g.code.get i).bind sem with
    | some μ => micro g m i μ way R B
    | none => none
  | _ => none

def steps (g : Cfg) (m : SMem) : Nat → Run → Bld → Option (Run × Bld)
  | 0, R, B => some (R, B)
  | n + 1, R, B =>
    match step g m none R B with
    | none => none
    | some (R, B) => steps g m n R B

/-- A number of steps, followed by an end or by a branch on a word. -/
inductive Plan where
  | leaf (n : Nat)
  | fork (n : Nat) (taken other : Plan)
  deriving Repr, Inhabited

/-- The ends of all ways through the plan, in one program. -/
def explore (g : Cfg) (m : SMem) : Plan → Run → Bld → Option (List Run × Bld)
  | .leaf n, R, B => (steps g m n R B).map fun r => ([r.1], r.2)
  | .fork n t f, R, B =>
    match steps g m n R B with
    | none => none
    | some (R, B) =>
      match step g m (some true) R B with
      | none => none
      | some (R1, B) =>
        match explore g m t R1 B with
        | none => none
        | some (l1, B) =>
          match step g m (some false) R B with
          | none => none
          | some (R2, B) =>
            if (R1.asm.head?.map (·.1)) == (R2.asm.head?.map (·.1)) then
              match explore g m f R2 B with
              | none => none
              | some (l2, B) => some (l1 ++ l2, B)
            else none

end PQ.Sample
