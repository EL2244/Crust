import Proof.Sample.Exec
/-!
# Partial evaluation

A node is given as slices of constants and of nodes.  The nodes of a list are evaluated in turn, from what is known of
their arguments; what cannot be simplified stands for itself.
-/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

abbrev Vals := Trie (List Slice)

def look (v : Vals) : Atom → List Slice
  | .c w => whole (.c w)
  | .n i => (v.get i).getD (whole (.n i))

/-- Slices of what is known. -/
def through (v : Vals) : List Slice → List Slice
  | [] => []
  | s :: r => fit (skip (fit (look v s.src) 64) s.lo) s.len ++ through v r

/-- A bitwise function; pieces that cannot be simplified are those of node `i`. -/
def ternOwn (imm i : Nat) : Nat → Nat → List Slice → List Slice → List Slice → List Slice
  | f + 1, at_, a :: ra, b :: rb, c :: rc =>
      let m := min (64 - at_) (min a.run (min b.run c.run))
      bif Nat.beq m 0 then [⟨.n i, at_, 64 - at_⟩] else
      (ternChunk true imm m a b c).getD ⟨.n i, at_, m⟩ ::
        ternOwn imm i f (at_ + m) (skip (a :: ra) m) (skip (b :: rb) m) (skip (c :: rc) m)
  | _, at_, _, _, _ => [⟨.n i, at_, 64 - at_⟩]

def bitwise : Op → Option Nat
  | .and => some 0xc0 | .or => some 0xfc | .xor => some 0x3c | .tern i => some i
  | _ => none

def ownOp (i : Nat) (x : List Slice) : Op → List Slice
  | .sext w => bif Nat.ble w 64 then fit x w ++ [⟨.n i, w, 64 - w⟩] else whole (.n i)
  | o => bif o.isLazy then [⟨.n i, 0, 1⟩] else whole (.n i)

def simpOp (i : Nat) (o : Op) (x y z : List Slice) : List Slice :=
  match simp o x y z with
  | .val l => l
  | .op .. => ownOp i x o

def muxOp (i : Nat) (x y z : List Slice) : Op → List Slice
  | .mux =>
    match const? x with
    | some u => bif Nat.beq u.toNat 0 then z else y
    | none => simpOp i .mux x y z
  | o => simpOp i o x y z

def evalOp (i : Nat) (o : Op) (x y z : List Slice) : List Slice :=
  match const? x, const? y, const? z with
  | some u, some v, some w => whole (.c (o.eval u v w))
  | _, _, _ =>
    match bitwise o with
    | some imm => ternOwn imm i 70 0 (fit x 64) (fit y 64) (fit z 64)
    | none => muxOp i x y z o

/-- The statements by their first node. -/
def defsOf : List (Nat × Stmt) → Trie Stmt
  | [] => .nil
  | e :: r => (defsOf r).set e.1 e.2

structure Text where
  g : Cfg
  m : SMem
  defs : Trie Stmt

def constWords : List SV → Option (List W)
  | [] => some []
  | .c v :: r => (constWords r).map (v :: ·)
  | _ => none

/-- The words of a table at a known offset. -/
def tableWords (x : Text) (size b : Nat) (o : W) : Option (List W) :=
  bif accOk x.g.rs b o.toNat size false then
    match x.m.load b o.toNat size (Bld.init 0) with
    | some (l, B) => bif B.rev.isEmpty then constWords l else none
    | none => none
  else none

def setWords (v : Vals) : Nat → List W → Vals
  | _, [] => v
  | i, w :: r => setWords (v.set i (whole (.c w))) (i + 1) r

/-- A constant that needs no normal form. -/
def plain? : List Slice → Option W
  | [] => some 0
  | [⟨.c u, lo, len⟩] => bif Nat.beq lo 0 && Nat.beq len 64 then some u else none
  | _ => none

def evalSlow (v : Vals) (i : Nat) (o : Op) (a b c : Atom) : List Slice :=
  norm (evalOp i o (norm (low (look v a) o.reads.1)) (norm (low (look v b) o.reads.2.1)) (norm (low (look v c) o.reads.2.2)))

def evalFast (v : Vals) (i : Nat) (o : Op) (a b c : Atom) : List Slice :=
  match plain? (look v a) with
  | none => evalSlow v i o a b c
  | some x =>
    match plain? (look v b) with
    | none => evalSlow v i o a b c
    | some y =>
      match plain? (look v c) with
      | none => evalSlow v i o a b c
      | some z => whole (.c (o.eval x y z))

/-- A constant as one whole word. -/
def settle (l : List Slice) : List Slice :=
  match const? l with
  | some u => whole (.c u)
  | none => l

def evalNode (x : Text) (v : Vals) (i : Nat) : Vals :=
  match x.defs.get i with
  | some (.op o a b c) => v.set i (evalFast v i o a b c)
  | some (.cat l) => v.set i (settle (norm (fit (through v l) 64)))
  | some (.sel a alts) =>
    match const? (look v a) with
    | some k => v.set i (look v (alts.getD k.toNat (.c 0)))
    | none => v
  | some (.app f [a] n) =>
    match const? (look v a) with
    | some k =>
      let size := f % 256
      let b := f / 256 % 65536 - 1
      let off := BitVec.ofNat 64 (f / 2 ^ 24)
      bif Nat.beq f (tableId size b off) && Nat.blt b 65535 && Nat.beq n ((size + 7) / 8) then
        match tableWords x size b (off + k) with
        | some ws => bif Nat.beq ws.length n then setWords v i ws else v
        | none => v
      else v
    | none => v
  | _ => v

def evalAll (x : Text) : List Nat → Vals → Vals
  | [], v => v
  | i :: r, v => evalAll x r (evalNode x v i)

end PQ.Sample
