import NistP.GoSmall.Check.Trios
/-! # scan384 and scan521 of trios_arm64.s: what is checked of their code (not trusted: Asm/ArmScan.lean) -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- A piece of code.  Base 0 is the stack, 1 the four elements, 2 a group of the table and 3 the digits. -/
structure Part where
  entry : Nat
  exit : Val
  regions : List Region := []
  given : List (Place × Val) := []
  ins : List Place := []
  pub : Nat := 0
  moves : Nat := 0
  outs : List Place := []
  left : List (Place × Val) := []
  kept : List Loc := []
  path : List Bool := []
  deriving Inhabited

namespace Part
variable (S : Part) (nD : Nat)
def job (steps : Nat) : Job :=
  { entry := S.entry, regions := S.regions.map fun r => { r with base := nD + r.base }, aligns := [(nD, 16, 0)], nArg := S.ins.length - S.moves, pub := List.range S.pub
    outs := S.outs.map (moved nD), steps, uses := [], path := S.path
    pre := S.given.map (fun e => (moved nD e.1, movedVal nD e.2)) ++ S.ins.zipIdx.map fun e => (moved nD e.1, .inp e.2) }
def inside : Place → Bool
  | .reg _ => true
  | .cell b k => S.regions.any fun r => r.base == b && r.lo ≤ 8 * k && 8 * k + 8 ≤ r.hi
def firm : Val → Bool
  | .c _ | .ptr .. | .inp _ => true | _ => false
def ok (p : Program) (steps : Nat) (q : Fn → Bool) : Bool :=
  S.pub ≤ S.ins.length && runs p (S.job p.data.length) steps S.exit fun c f =>
    (S.outs.zipIdx.all fun e => c.post.contains (moved p.data.length e.1, .out e.2) && S.inside e.1) &&
    (S.left.all fun e => c.post.contains (moved p.data.length e.1, movedVal p.data.length e.2) && S.inside e.1) &&
    (S.kept.all fun l => free c l || c.pre.any fun e => e.1 == .reg l && firm e.2 && c.post.contains e) &&
    f.outs.length == S.outs.length && wfBody f.nIn f.body && q f
end Part

def v (r j : Nat) : Place := .reg (Loc.v r j)
/-- Lane j of the pair of registers from r on. -/
def four (r : Nat) : List Loc := (List.range 4).map fun j => Loc.v (r + j / 2) (j % 2)
def sums (L : Nat) : List Loc := (List.range (4 * L)).map fun i => Loc.v (2 * (i / 4) + i % 4 / 2) (i % 2)
def frame : List Loc := [A64.spLoc, A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.xLoc 30, A64.fpcrLoc, A64.ditLoc]
def xs (l : List Nat) : List Loc := l.map A64.xLoc
def bytes (c : Nat) : W := .ofNat 64 (c * 0x0101010101010101)
def wanted (r : Nat) : W := .ofNat 64 (0x0706050403020100 + 8 * r * 0x0101010101010101)
def ones : List (Place × Val) := [(v 28 0, .c (bytes 1)), (v 28 1, .c (bytes 1))]

/-- What the run on known inputs says of these results. -/
def tells (f : Fn) (w : Window) (t : Trie K) (outs : List Nat) (body : List (Nat × Stmt)) : List K := (f.pick outs).outs.map (atomK f.nIn (runK f.nIn w default body t))

def headFn : Fn := ⟨6, [.op .add (.n 0) (.c 0x600) (.c 0), .op .shl (.n 1) (.c 3) (.c 0), .op .add (.n 6) (.n 7) (.c 0), .op .shl (.n 3) (.c 3) (.c 0), .op .add (.n 2) (.n 9) (.c 0)],
  [.n 8, .n 2, .n 10, .n 4, .n 5]⟩
/-- Function 0, of one result, on each row of inputs. -/
def applied (n : Nat) (rows : List (List Nat)) : Fn := ⟨n, rows.map fun r => .app 0 (r.map .n) 1, (List.range rows.length).map fun i => .n (n + i)⟩
def rowsOf (g f : Fn) (n : Nat) (rows : List (List Nat)) : Bool :=
  noAsserts f && (wfBody n (applied n rows).body && rows.all (·.all (· < n))) && sameFn (Trie.nil.set 0 g) 8 f (applied n rows)
def picks (L : Nat) : List (List Nat) := (List.range (4 * L)).map fun i => i :: (4 * L + i % 4) :: (List.range 4).map (4 * L + 4 + 4 * (i / 4) + ·)
def signs (L : Nat) : List (List Nat) := (List.range (4 * L)).map fun i => [i, 4 * L + i % 4]
def sign : Fn := ⟨2, [.op .xor (.n 0) (.n 1) (.c 0), .op .sub (.n 2) (.n 1) (.c 0)], [.n 3]⟩
def differ (again : Bool) : Fn := ⟨2, [.op .sub (.n 0) (.n 1) (.c 0), .op .eqz (.n 2) (.c 0) (.c 0), .op .ltu (.n 3) (.c 1) (.c 0), .op .eqz (.n 4) (.c 0) (.c 0)], [.n (if again then 4 else 5)]⟩

def pickOk (g : Fn) : Bool :=
  noAsserts g && wfBody g.nIn g.body && g.nIn == 6 && tells g ⟨0, 0, 0, 0⟩ (Trie.nil.set 1 (.c (-1))) [0] (needed g [0]) == [.inp 0] &&
    allBelow (fun r => tells g ⟨0, 0, 0, 0⟩ (Trie.nil.set 1 (.c (wanted r))) [0] (needed g [0]) == [.or 0 (2 + r)]) 4

structure Scanning where
  (L entry loop : Nat)
  pick : Fn
  steps : List Nat

namespace Scanning
variable (X : Scanning)
def head : Part :=
  { entry := X.entry, exit := .code (X.entry + 7), regions := [⟨0, 0, 80, false⟩], given := [(sp, .ptr 0 0)], ins := [1, 2, 3, 4, 6, 9].map (.cell 0), pub := 6
    outs := [0, 2, 3, 4, 5].map x, kept := frame }
def start : Part :=
  { entry := X.entry + 7, exit := .code X.loop, regions := [⟨3, 0, 8, false⟩], given := [(x 4, .ptr 3 0)], ins := [.cell 3 0], outs := (four 24 ++ four 26).map .reg ++ [v 19 0]
    left := ones ++ (sums X.L).map fun l => (.reg l, .c 0), kept := frame ++ xs [0, 2, 3, 5] }
def index : Part :=
  { entry := X.loop, exit := .code (X.loop + 6), given := ones, ins := (four 24 ++ four 26).map .reg, outs := (four 30 ++ four 24).map .reg
    kept := frame ++ xs [0, 2, 3, 5] ++ four 26 ++ sums X.L ++ [Loc.v 19 0, Loc.v 28 0, Loc.v 28 1] }
def group : Part :=
  { entry := X.loop + 6, exit := .code (X.loop + 6 + 5 * X.L), regions := [⟨2, 0, 32 * X.L, false⟩], given := [(x 2, .ptr 2 0)]
    ins := (sums X.L ++ four 30).map .reg ++ (List.range (4 * X.L)).map (.cell 2), outs := (sums X.L).map .reg, left := [(x 2, .ptr 2 (.ofNat 64 (32 * X.L)))]
    kept := frame ++ xs [0, 3, 5] ++ four 24 ++ four 26 ++ [Loc.v 19 0, Loc.v 28 0, Loc.v 28 1] }
def jump (again : Bool) : Part :=
  { entry := X.loop + 6 + 5 * X.L, exit := .code (if again then X.loop else X.loop + 8 + 5 * X.L), ins := [x 2, x 3], pub := 2, path := [again]
    kept := frame ++ xs [0, 2, 3, 5] ++ four 24 ++ four 26 ++ sums X.L ++ [Loc.v 19 0, Loc.v 28 0, Loc.v 28 1] }
def masks (negate : Nat) : Part :=
  { entry := X.loop + 8 + 5 * X.L, exit := .code (X.loop + 14 + 5 * X.L), given := [(x 5, .c (.ofNat 64 negate))], ins := [v 19 0], outs := (four 20).map .reg, kept := frame ++ xs [0] ++ sums X.L }
def store : Part :=
  { entry := X.loop + 14 + 5 * X.L, exit := .inp (4 * X.L + 4), regions := (List.range X.L).map fun k => ⟨1, 8 * (680 * k), 8 * (680 * k + 4), true⟩, given := [(x 0, .ptr 1 0)]
    ins := (sums X.L ++ four 20 ++ xs [30]).map .reg, moves := 1, outs := (List.range (4 * X.L)).map fun i => .cell 1 (680 * (i / 4) + i % 4), kept := frame }
def parts : List Part := [X.head, X.start, X.index, X.group, X.jump false, X.jump true, X.masks 0, X.masks 1, X.store]

variable (p : Program)
def headOk : Bool := X.head.ok p (X.steps.getD 0 0) fun f => noAsserts f && sameFn .nil 0 f headFn
def startOk : Bool := X.start.ok p (X.steps.getD 1 0) fun f => noAsserts f && f.nIn == 1 && f.outs.getD 8 (.c 0) == .n 0 &&
  allBelow (fun j => let b := needed f [j, 4 + j]; allBelow (fun u => tells f ⟨0, 16 * j + 1, 8, u⟩ .nil [j, 4 + j] b == [.c (bytes (u / 4)), .c (wanted (u % 4))]) 256) 4
def indexOk : Bool := X.index.ok p (X.steps.getD 2 0) fun f => noAsserts f && f.nIn == 8 &&
  allBelow (fun j => let b := needed f [j, 4 + j]; allBelow (fun u => tells f ⟨0, 0, 0, 0⟩ ((Trie.nil.set j (.c (bytes (u / 4)))).set (4 + j) (.c (wanted (u % 4)))) [j, 4 + j] b ==
    [.c (if u / 4 = 0 then wanted (u % 4) else -1), .c (bytes ((u / 4 + 255) % 256))]) 1024) 4
def groupOk : Bool := pickOk X.pick && X.group.ok p (X.steps.getD 3 0) fun f => rowsOf X.pick f (8 * X.L + 4) (picks X.L)
def jumpOk (again : Bool) : Bool := (X.jump again).ok p (X.steps.getD (4 + again.toNat) 0) fun f => f.body.all Seg.noCall && sameFn .nil 0 (Seg.opened f (Seg.asserts f)) (differ again)
def masksOk (n : Nat) : Bool := (X.masks n).ok p (X.steps.getD (6 + n) 0) fun f => noAsserts f && f.nIn == 1 &&
  allBelow (fun j => allBelow (fun u => tells f ⟨0, 16 * j, 1, u⟩ .nil [j] (needed f [j]) == [.c (if n = 1 ∧ u = 1 then -1 else 0)]) 2) 4
def storeOk : Bool := X.store.ok p (X.steps.getD 8 0) fun f => rowsOf sign f (4 * X.L + 4) (signs X.L)
def small : Bool := X.headOk p && X.startOk p && (X.jumpOk p false && X.jumpOk p true) && (X.masksOk p 0 && X.masksOk p 1) && X.storeOk p

def find (unit : String) (L : Nat) : Scanning :=
  let X : Scanning := ⟨L, entryOf p unit, label p unit 0, default, []⟩
  let steps := X.parts.map fun S => stepsTo p (S.job p.data.length 0) S.exit
  let f := ((check p (X.group.job p.data.length (steps.getD 3 0))).getD default).2
  let at' := [0, 4 * L] ++ List.range' (4 * L + 4) 4
  let args := (List.range f.nIn).map fun i => if at'.contains i then [(⟨.n (at'.idxOf i), 0, 64⟩ : Slice)] else []
  { X with steps, pick := ((normAt false .nil 0 (f.pick [0]) 6 args).bind (flatten .nil 0)).getD default }
end Scanning

end NistP.GoSmall.Asm.Arm
