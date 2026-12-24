import NistP.GoSmall.Check.Linear
/-!
# Units that repeat a turn: what is checked of their code

The head adds the arguments to w.  Then the state is made, each turn maps it in some parts, and the tail counts, and jumps back or returns.
Base nD is the lowest byte of the stack that is used, and base nD + 1 + j a window in the space.  Nothing here is trusted: GoSmall/Asm/Turns.lean has the proofs.
-/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- With r turns to go, a window starts at word arg + plus + r·step − back, where arg is an argument or 0. -/
structure Pane where
  arg : Option Nat
  plus : Nat := 0
  step : Nat := 0
  back : Nat := 0
  runs : List (Nat × Nat)      -- of words: first, count
  written : Bool
  deriving Repr, Inhabited

def Pane.at (x : Pane) (args : List Nat) (r : Nat) : Nat := (x.arg.map (args.getD · 0)).getD 0 + x.plus + r * x.step - x.back

structure Loop where
  entry : Nat
  ready : Nat
  parts : List Nat             -- where they begin
  tail : Nat
  slots : Nat                  -- words of the stack below the return address
  saved : Nat                  -- the one that holds the frame pointer
  nArgs : Nat                  -- behind w
  free : List (Loc × Nat)      -- registers that keep an argument
  uses : List Use := []
  count : Nat                  -- the argument
  cnt : Loc
  windows : List Pane
  ptrs : List (Loc × Nat × W)  -- behind the head: register, window, offset
  fixed : List (Loc × Val)     -- and constants
  inv : List (Loc × Val)       -- in the loop
  start : List Place
  state : List Place
  cols : List Place
  final : List Place
  settle : Option ((Loc × Nat) × Nat) := none      -- one of free, and further steps before the return if its top bit is set
  deriving Inhabited

/-- A piece of code. -/
structure Seg where
  entry : Nat
  exit : Val
  windows : Bool
  before : List (Loc × Val)
  ins : List Place
  outs : List Place
  after : List (Loc × Val)
  kept : List Loc
  pub : List Nat := []
  path : List Bool := []
  moved : Nat := 0             -- the last inputs are only moved

namespace Loop
variable (L : Loop) (nD : Nat)

def regions : List Region := L.windows.zipIdx.flatMap fun (x, j) => x.runs.map fun r => ⟨nD + 1 + j, 8 * r.1, 8 * (r.1 + r.2), x.written⟩
def all (windows : Bool) : List Region :=
  ⟨nD, 0, 8 * L.slots, true⟩ :: ⟨nD, 8 * L.slots, 8 * (L.slots + L.nArgs + 2), false⟩ :: if windows then L.regions nD else []

def arg (i : Nat) : Place := .cell nD (L.slots + 2 + i)
def held : List (Loc × Val) := L.ptrs.map (fun e => (e.1, .ptr (nD + 1 + e.2.1) e.2.2)) ++ L.fixed
def turn : Nat := L.parts.headD 0

/-- The inputs are w, the arguments and the frame pointer. -/
def head (mx : Nat) : Seg :=
  { entry := L.entry, exit := .code L.ready, windows := false, kept := [], after := (Loc.mxcsr, .c 0x1fbf) :: L.fixed
    before := [(rsp, .ptr nD (.ofNat 64 (8 * L.slots))), (Loc.mxcsr, .c (.ofNat 64 mx))]
    ins := .cell nD (L.slots + 1) :: (List.range L.nArgs).map (L.arg nD) ++ [.reg rbp]
    outs := .reg L.cnt :: .cell nD L.saved :: L.ptrs.map (.reg ·.1) ++ L.free.map (.reg ·.1), pub := List.range (L.nArgs + 2) }
def wanted : List Lin := (0, [(1 + L.count, 1)]) :: (0, [(L.nArgs + 1, 1)]) :: L.ptrs.map (fun e =>
  let x := L.windows.getD e.2.1 default
  (.ofNat 64 (8 * x.plus) - .ofNat 64 (8 * x.back) + e.2.2, [(0, 1), (1 + x.arg.getD 0, if x.arg.isSome then 8 else 0), (1 + L.count, .ofNat 64 (8 * x.step))])) ++ L.free.map fun e => (0, [(1 + e.2, 1)])

def counters : List Loc := L.cnt :: L.free.map (·.1)
def mx : Loc × Val := (Loc.mxcsr, .c 0x1fbf)
def first : Seg :=
  { entry := L.ready, exit := .code L.turn, windows := true, kept := L.counters, before := mx :: L.held nD, after := mx :: L.inv, ins := L.start, outs := L.state }
def part (i : Nat) : Seg :=
  { entry := L.parts.getD i 0, exit := .code (L.parts.getD (i + 1) L.tail), windows := true, kept := L.counters, before := mx :: L.inv, after := mx :: L.inv
    ins := L.counters.map .reg ++ L.state ++ L.cols, outs := L.state, pub := List.range L.counters.length }
def stepped : Loc × Val → Loc × Val
  | (l, .ptr b o) => (l, .ptr b (if nD < b then o - .ofNat 64 (8 * (L.windows.getD (b - nD - 1) default).step) else o))
  | e => e
def again : Seg :=
  { entry := L.tail, exit := .code L.turn, windows := true, kept := L.free.map (·.1), before := mx :: L.inv, after := mx :: L.inv.map (L.stepped nD)
    ins := .reg L.cnt :: L.state, outs := .reg L.cnt :: L.state, pub := [0], path := [true] }
def last (top := false) : Seg :=
  { entry := L.tail, exit := .inp (L.state.length + 2), windows := true, kept := [], before := mx :: L.inv ++ if L.settle.isSome then [(L.cnt, .c 1)] else []
    after := mx :: (rsp, .ptr nD (.ofNat 64 (8 * L.slots + 8))) :: uppers
    ins := .reg ((L.settle.map (·.1.1)).getD L.cnt) :: .cell nD L.saved :: L.state ++ [.cell nD L.slots], outs := .reg rbp :: L.final, pub := [0, 1], path := [L.settle.isSome && !top], moved := 1 }

def job (S : Seg) (steps : Nat) : Job :=
  { entry := S.entry, regions := L.all nD S.windows, aligns := [], pre := regs S.before ++ S.ins.zipIdx.map fun e => (e.1, .inp e.2), nArg := S.ins.length - S.moved
    pub := S.pub, outs := S.outs, steps, uses := L.uses, path := S.path }

/-- The code keeps to the piece, and its function has the property q. -/
def runs (p : Program) (S : Seg) (steps : Nat) (q : Fn → Bool) : Bool :=
  Asm.runs p (L.job p.data.length S) steps S.exit fun c f => c.post.take S.outs.length == numberOuts 0 S.outs && gives c S.before S.after && S.kept.all (fun l => Asm.free c l || S.ins.zipIdx.any fun e => e.1 == .reg l && c.post.contains (.reg l, .inp e.2)) &&
    (!S.windows || c.post.all (·.1 != .cell p.data.length L.saved)) && q f
end Loop

/-- The nodes that are sums of multiples of inputs. -/
def someLin : List Stmt → Nat → Trie Lin → Trie Lin
  | [], _, t => t
  | s :: r, i, t => someLin r (i + s.width) <| match s with
    | .op .add a b _ => match atomLin t a, atomLin t b with | some x, some y => t.set i (x.add 1 y) | _, _ => t
    | .op .shl a (.c k) _ => match atomLin t a with | some x => if k < 64 then t.set i (Lin.add (0, []) ((1 : W) <<< k) x) else t | none => t
    | .cat [⟨.c 0, 0, 3⟩, ⟨a, 0, 61⟩] => match atomLin t a with | some x => t.set i (Lin.add (0, []) 8 x) | none => t
    | _ => t
def sums (f : Fn) (want : List Lin) : Bool :=
  wfBody f.nIn f.body && f.outs.map (atomLin (someLin f.body f.nIn (inputs f.nIn))) == want.map fun x => some (Lin.add (0, []) 1 x)

namespace Loop
variable (L : Loop) (p : Program)
def headOk (mx steps : Nat) : Bool := L.runs p (L.head p.data.length mx) steps fun f => noAsserts f && sums f L.wanted
def headsOk (steps : List Nat) : Bool := allWith (fun m => L.headOk p (0x1f80 + m)) (List.range 64) steps
/-- The code computes g, whose calls of functions of the table are taken as their bodies. -/
def same (S : Seg) (steps : Nat) (t : Trie Fn) (g : Fn) : Bool := L.runs p S steps fun f => noAsserts f && sameFn t 8 f g
def againOk (most steps : Nat) : Bool := L.runs p (L.again p.data.length) steps fun f =>
  wfBody f.nIn f.body && f.nIn == L.state.length + 1 && f.outs.drop 1 == (List.range' 1 L.state.length).map .n &&
    (List.range' 2 (most - 1)).all fun r => holdsAt f 0 (.ofNat 64 r) 0 [.ofNat 64 (r - 1)]
def lastWith (steps : Nat) (q : Fn → Bool) (top : Bool) : Bool := L.runs p (L.last p.data.length top) steps fun f =>
  wfBody f.nIn f.body && 1 < f.nIn && (if L.settle.isSome then byTop f top else holdsAt f 0 1 0 []) && f.outs.head? == some (.n 1) && q (f.pick (List.range' 1 L.final.length))
def lastOk (steps : Nat) (q : Fn → Bool) : Bool := L.lastWith p steps q false && L.settle.all fun e => L.free.contains e.1 && L.lastWith p (steps + e.2) q true

def isCell : Place → Bool | .cell .. => true | _ => false
def within (nD : Nat) : Place → Bool
  | .reg l => l != L.cnt && l < Loc.count
  | .cell b k => nD < b && (L.windows.getD (b - nD - 1) default).runs.any fun r => r.1 ≤ k && k < r.1 + r.2
def still (nD : Nat) : Place → Bool
  | .reg _ => true
  | .cell b _ => (L.windows.getD (b - nD - 1) default).step == 0
/-- What is asked of the description. -/
def fine (nD : Nat) : Bool :=
  L.saved < L.slots && L.count < L.nArgs && !L.parts.isEmpty && (L.fixed.all (fun | (_, .ptr b _) => b ≤ nD | (_, .c _) => true | _ => false) && L.inv.all (closed ·.2)) &&
    (L.cols ++ L.final).all (fun x => L.within nD x && isCell x) && (L.start ++ L.state ++ L.final).all (fun x => L.within nD x && L.still nD x) &&
    L.ptrs.all (·.2.1 < L.windows.length) && L.windows.all (fun x => x.arg.all (· < L.nArgs)) && L.free.all (·.2 < L.nArgs)
end Loop

end NistP.GoSmall.Asm
