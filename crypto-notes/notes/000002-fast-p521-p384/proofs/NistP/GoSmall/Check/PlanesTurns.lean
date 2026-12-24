import NistP.GoSmall.Check.Turns
import NistP.GoSmall.Check.Pieces
import NistP.GoSmall.Check.Find
/-! # double and steps of the field planes as loops.  Nothing here is trusted. -/
namespace NistP.GoSmall.Asm.Planes
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- `test %r12d,%ecx; jne; lfence` from instruction i on. -/
def fenceJob (i : Nat) (taken : Bool) : Job :=
  { entry := i, regions := [], aligns := [], pre := [(.reg 1, .inp 0), (.reg 12, .inp 1)], nArg := 2, pub := [0, 1], outs := [], steps := if taken then 2 else 3, uses := [], path := [taken] }
def fence (i : Nat) : Use := ⟨1000, ⟨i, [], [], (fenceJob i true).pre, (fenceJob i true).pre ++ [(.reg 16, .c 0), (.reg 17, .any), (.reg 18, .any), (.reg 19, .c 0)], .code (i + 3), [0, 1]⟩, 2, 0⟩

def fenceFn (taken : Bool) : Fn := ⟨2, [.cat [⟨.n 0, 0, 32⟩], .cat [⟨.n 1, 0, 32⟩], .op .and (.n 2) (.n 3) (.c 0), .cat [⟨.n 4, 0, 32⟩], .op .eqz (.n 5) (.c 0) (.c 0), .op .eqz (.n 6) (.c 0) (.c 0)] ++
  if taken then [.assert (.n 7)] else [.op .eqz (.n 7) (.c 0) (.c 0), .assert (.n 8)], []⟩
def fenceOk (p : Program) (i : Nat) : Bool := [true, false].all fun b => check p (fenceJob i b) == some ((fence i).c, fenceFn b)

def table (l : List (Option Fn)) : Trie Fn := (Trie.ofList (l.map (·.getD default))).set 1000 ⟨2, [], []⟩

variable (nD L : Nat)
def run (n : Nat) : List (Nat × Nat) := (List.range L).map fun k => (1032 * k, n)
def cells (j first n : Nat) : List Place := (List.range n).flatMap fun i => (List.range L).map fun k => .cell (nD + 1 + j) (1032 * k + (first + i))
def windows (steps : Bool) : List Pane := [⟨some 0, 0, 0, 0, run L (if steps then 20 else 8), true⟩, ⟨none, 11 * 1032, 0, 0, [(0, 200)], true⟩] ++
  if steps then [⟨some 1, 0, 1, 2, run L 2, false⟩, ⟨some 2, 0, 1, 1, run L 3, false⟩] else []

/-- The places in the code are counted from the entry. -/
def loop (steps : Bool) (entry ready : Nat) (cuts : List Nat) (masks : List (Nat × Nat)) (columns : List Nat) (use : Use) (settle := 0) : Loop :=
  let ptrs : List (Loc × Nat × W) := [(7, 0, 0), (8, 1, 0)] ++ if steps then [(6, 2, 8), (2, 3, 0)] else []
  let fixed : List (Loc × Val) := (4, .ptr nD 8) :: masks.map fun m => (Loc.k m.1, .c (.ofNat 64 m.2))
  let state := cells nD L 0 0 (if steps then 20 else 8) ++ (List.range 4).flatMap fun j => columns.map fun r => .reg (Loc.v r j)
  { entry, ready := entry + ready, parts := cuts.dropLast.map (entry + ·), tail := entry + cuts.getLastD 0, slots := 3, saved := 2, nArgs := if steps then 5 else 3
    free := [(12, if steps then 4 else 2)], uses := [use], count := if steps then 3 else 1, cnt := 1, windows := windows L steps, ptrs, fixed
    inv := ptrs.map (fun e => (e.1, .ptr (nD + 1 + e.2.1) e.2.2)) ++ fixed, start := state, state
    cols := if steps then cells nD L 2 0 2 ++ cells nD L 3 0 3 else [], final := if steps then cells nD L 0 15 5 else cells nD L 0 4 4, settle := if settle = 0 then none else some ((12, if steps then 4 else 2), settle) }

variable (p : Program) (T : Loop)
def stepsOf (S : Seg) : Nat := Asm.stepsTo p (T.job p.data.length S 0) S.exit
def cutOk (t : Trie Fn) (S : Seg) (d : List Piece × List Nat) (o steps : Nat) : Bool :=
  (d.1.flatMap (·.out) ++ d.2).all (· < T.state.length) && T.runs p S steps fun f => noAssert f && cut t d.1 o d.2 f
def endOk (first steps : Nat) : Bool := T.lastOk p steps fun f => f.outs == (List.range' (2 + first) T.final.length).map .n && 2 + first + T.final.length ≤ f.nIn

end NistP.GoSmall.Asm.Planes
