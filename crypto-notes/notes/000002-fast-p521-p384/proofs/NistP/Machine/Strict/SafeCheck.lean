import NistP.Machine.Safe.Check
import NistP.Machine.Strict.Rules
/-!
# The safety checker on the watched machine

The interpreter of `Safe/Check.lean`, with what `Watch.step` asks for: cells that others may write are forgotten before
each step, and each state carries a shadow stack, a bound on the lowest stack byte touched and the state of the upper halves.
Offsets on the stack are counted from the base `b0` of the stack pointer.
-/
namespace Isa.Safe.Watched
open Isa.Core X86 Sym

/-- What a contract asks and gives on the watched machine. -/
structure Ann where
  b0 : Nat               -- the base of the stack pointer
  spLo : Nat             -- the stack pointer before each step
  spHi : Nat
  lowIn : Nat            -- the lowest byte touched, at the entry and at the exit
  lowOut : Nat
  keep : List Nat        -- bases that others do not write
  wide : Nat             -- upper halves at the exit: 0 clean, 1 as at the entry, 2 unknown
  pops : Option Nat      -- the code ends by the return to this input
  deriving DecidableEq, Repr, Inhabited

structure XS where
  S : St
  line : Nat             -- no cell of the stack lies below
  low : Nat
  calls : Option (List Nat)      -- none: after the last return
  wide : Nat
  deriving Inhabited

structure XC where
  g : Cfg
  A : Ann
  sums : Trie (List (Sum × Ann))
  slack : Nat := 0       -- 0 in the check

/-- Forget the cells of the stack below `L`. -/
def XS.cut (T : XS) (b0 L : Nat) : XS :=
  if T.line < L then { T with S := { T.S with cells := forget T.S.cells b0 T.line L }, line := L } else T

def clear (S : St) : St := { S with N := { S.N with memo := [] } }

/-- The base and the range of an access. -/
def accInfo (g : Cfg) (i : Nat) (S : St) (x : Access) : Option (Nat × Fact) :=
  match normed (evalA g i (clear S) [] x.addr (clear S).N) with
  | (.p b o, N) => some (b, N.fact o)
  | _ => none

def shadowX (A : Ann) (ins : Instr) (i : Nat) (l : List Nat) (rip : AV) : Option (Option (List Nat)) :=
  if ins.mn = .s .call then some (some ((i + 1) :: l))
  else if ins.mn = .s .ret then
    match l, A.pops with
    | j :: r, _ => if rip = .code j then some (some r) else none
    | [], some k => if rip = .w (.g k) then some none else none
    | [], none => none
  else some (some l)

def wideX (ins : Instr) (w : Nat) : Nat :=
  if ins.mn = .v .vzeroupper ∨ ins.mn = .v .vzeroall then 0 else if ins.wide then 2 else w

/-- The bound that the lowest byte has to meet, the bound after the access, the line, and the base whose cells go. -/
def accX (X : XC) (i : Nat) (ins : Instr) (T : XS) (sp : Nat) : Option Access → Option (Nat × Nat × Nat × Option Nat)
  | none => some (T.low, T.low, T.line, none)
  | some x =>
    match accInfo X.g i T.S x with
    | some (b, f) =>
      if b = X.A.b0 then
        if sp ≤ f.lo + redZone then
          some (f.lo + pageSize, if ins.mask = 0 then min T.low f.hi else T.low,
            if x.store.isEmpty then T.line else min T.line (f.lo / 8 * 8), none)
        else none
      else some (T.low, T.low, T.line, if x.store.isEmpty ∨ b ∈ X.A.keep then none else some b)
    | none => none

def drop (S : St) : Option Nat → St
  | none => S
  | some b => { S with cells := S.cells.erase b }

def finish (X : XC) (i : Nat) (ins : Instr) (l : List Nat) (low line wide : Nat) (d : Option Nat) : List St → Option (List XS)
  | [] => some []
  | S :: r =>
    match shadowX X.A ins i l S.rip, finish X i ins l low line wide d r with
    | some c, some o => some (⟨drop S d, line, low, c, wide⟩ :: o)
    | _, _ => none

def spOf (b0 : Nat) (S : St) : Option Fact :=
  match S.reg 4 with
  | .p b o => if b = b0 then some (S.N.fact o) else none
  | _ => none

def microX (X : XC) (i : Nat) (ins : Instr) (μ : Micro) (l : List Nat) (T : XS) : Option (List XS) :=
  match spOf X.A.b0 T.S with
  | none => none
  | some f =>
    let T1 := T.cut X.A.b0 (f.hi - redZone)
    match accX X i ins T1 f.hi μ.acc with
    | none => none
    | some (need, low, line, d) =>
      if X.A.spLo ≤ f.lo ∧ f.hi ≤ X.A.spHi ∧ T.low ≤ f.lo + pageSize + X.slack ∧ T.low ≤ need + X.slack then
        match stepMicro X.g i μ T1.S with
        | some ss => finish X i ins l low line (wideX ins T.wide) d ss
        | none => none
      else none

def mapOf (g : Cfg) (u : Sum) (S : St) : BaseMap := guess S g.nD u.c.pre (guess S g.nD u.c.pre [])

/-- A region of the callee that is not its stack. -/
def regionX (X : XC) (T : XS) (B : Ann) (μ : BaseMap) (d0 : Nat) (r : Region) : Bool :=
  r.base == B.b0 ||
  match μ.get X.g.nD r.base with
  | some (b, d) =>
    if b = X.A.b0 then d0 + B.spHi ≤ d + r.lo + redZone ∧ T.low ≤ d + r.lo + pageSize + X.slack
    else b < X.g.nD ∨ r.base ∉ B.keep ∨ b ∈ X.A.keep
  | none => false

def popX (A B : Ann) (ins : List AV) (l : List Nat) : Option (Option (List Nat)) :=
  match B.pops with
  | none => some (some l)
  | some k =>
    match l, A.pops with
    | j :: r, _ => if ins.getD k .top = .code j then some (some r) else none
    | [], some k' => if ins.getD k .top = .w (.g k') then some none else none
    | [], none => none

def dropAll (X : XC) (S : St) : St :=
  { S with cells := X.g.c.regions.foldl (fun m r => if r.base = X.A.b0 ∨ r.base ∈ X.A.keep then m else m.erase r.base) S.cells }

def applyX (X : XC) (u : Sum) (B : Ann) (l : List Nat) (T : XS) : Option XS :=
  match (mapOf X.g u T.S).get X.g.nD B.b0 with
  | none => none
  | some (_, d0) =>
    let T1 := T.cut X.A.b0 (d0 + B.spHi - redZone)
    let μ := mapOf X.g u T1.S
    if μ.get X.g.nD B.b0 = some (X.A.b0, d0) ∧ X.A.spLo ≤ d0 + B.spLo ∧ d0 + B.spHi ≤ X.A.spHi ∧
        T.low ≤ d0 + B.lowIn + X.slack ∧ u.c.regions.all (regionX X T B μ d0) then
      match popX X.A B (u.c.inPlaces.map (peekA T1.S X.g.nD μ)) l, applySum X.g u T1.S with
      | some c, some S =>
        some ⟨dropAll X S, 0, min T.low (d0 + B.lowOut), c, if B.wide = 0 then 0 else if B.wide = 1 then T.wide else 2⟩
      | _, _ => none
    else none

def stepX (X : XC) (T : XS) : Option (List XS) :=
  match T.S.rip, T.calls with
  | .code i, some l =>
    match ((X.sums.get i).getD []).findSome? fun e => if e.1.c.entry = i then applyX X e.1 e.2 l T else none with
    | some T' => some [T']
    | none =>
      match X.g.code.get i, (X.g.sems.get i).bind (·.get) with
      | some ins, some μ => microX X i ins μ l T
      | _, _ => none
  | _, _ => none

def runX (X : XC) : Nat → XS → Option (List XS)
  | 0, T => some [T]
  | n + 1, T =>
    match stepX X T with
    | some [T'] => runX X n T'
    | some l => if n = 0 ∨ l.isEmpty then some l else none
    | none => none

/-- What a node adds. -/
structure Mark where
  line : Nat
  low : Nat
  calls : List Nat
  wide : Nat
  deriving Repr, Inhabited

def start (n : Node) (m : Mark) : XS := ⟨n.state, m.line, m.low, some m.calls, m.wide⟩

def Mark.wf (A : Ann) (n : Node) (m : Mark) : Bool :=
  n.cells.all fun e => if e.1 = A.b0 then m.line ≤ 8 * e.2.1 else e.1 ∈ A.keep

def Mark.covers (m : Mark) (T : XS) : Bool := T.calls == some m.calls && T.low ≤ m.low && T.wide ≤ m.wide

def exitX (j : Job) (A : Ann) (T : XS) : Bool :=
  exitOk j T.S && T.calls == (if A.pops.isSome then none else some []) && T.low ≤ A.lowOut && T.wide ≤ A.wide

def splitX (l : Option Loc) (T : XS) : List XS := (splitA l T.S).map fun S => { T with S }

def nodeX (j : Job) (X : XC) (nodes : Trie Node) (marks : Trie Mark) (i : Nat) (n : Node) : Bool :=
  match marks.get i with
  | none => false
  | some m =>
    n.wf X.g j.nIn && m.wf X.A n &&
    match runX X n.steps (start n m) with
    | none => false
    | some l => (l.flatMap (splitX n.split)).all fun T => exitX j X.A T ||
        n.succ.any fun k => edgeOk X.g.rs nodes j.nIn i n T.S k && (marks.get k).any (·.covers T)

structure XJob where
  j : Job
  A : Ann
  uses : List (Sum × Ann)
  marks : List Mark
  cases : List (List Mark) := []
  deriving Inhabited

def usesTrie : List (Sum × Ann) → Trie (List (Sum × Ann))
  | [] => .nil
  | u :: r => let t := usesTrie r; t.set u.1.c.entry (u :: (t.get u.1.c.entry).getD [])

def XJob.cfg (x : XJob) (t : Cfg) : XC := { g := { x.j.cfg t with sums := .nil }, A := x.A, sums := usesTrie x.uses }

def check1 (t : Cfg) (x : XJob) : Bool :=
  let j := x.j
  let X := x.cfg t
  let nodes := Trie.ofList j.nodes
  ownOk j.u.c X.g.nD && postOk j.u X.g.nD && x.uses.all (fun u => u.1.c.tidy X.g.nD u.1.nOut) &&
  j.u.c.pre.all (fun e => match e.1 with
    | .cell b k => accOk j.u.c.regions b (8 * k) 8 false
    | _ => true) &&
  j.u.inB.all (·.1 < j.nIn) &&
  (X.g.nD ≤ x.A.b0 && x.A.pops.all (· < j.nIn)) &&
  (match j.nodes, x.marks with
    | n :: _, m :: _ => n.covers X.g.rs j.nIn (n.bind j.nIn j.start) j.start && m.calls == [] && x.A.lowIn ≤ m.low && 1 ≤ m.wide
    | _, _ => false) &&
  allFrom (nodeX j X nodes (Trie.ofList x.marks)) 0 j.nodes

def XJob.case (x : XJob) (a : Nat × Nat × Nat) (c : List Node × List Mark) : XJob :=
  { x with j := x.j.case a c.1, marks := c.2 }

def checkWith (t : Cfg) (x : XJob) : Bool :=
  if x.j.finer = 0 then check1 t x else
  match x.j.u.c.aligns with
  | (b, m, r) :: _ =>
    0 < m && x.j.finer % m == 0 && (x.j.cases.zip x.cases).length == x.j.finer / m &&
      allFrom (fun i c => check1 t (x.case (b, x.j.finer, m * i + r) c)) 0 (x.j.cases.zip x.cases)
  | [] => false

/-- Each job may apply the contracts of those before it. -/
def checkAll (t : Cfg) : List (Sum × Ann) → List XJob → Bool
  | _, [] => true
  | done, x :: r => x.uses.all (done.contains ·) && checkWith t x && checkAll t ((x.j.u, x.A) :: done) r

/-! ## A public function -/

def saved : List Loc := [3, 5, 12, 13, 14, 15, Loc.mxcsr]

/-- The contract of a call under the convention: input 0 is the return address, 1 to 7 are the saved registers. -/
def topSum (g : Sig) (nD : Nat) : Sum :=
  let regions := g.stackRegions nD ++ g.argRegions nD fun _ => true
  { c := { entry := g.entry, regions, aligns := [(nD, 16, (24 - g.stack % 16) % 16)],
           pre := [(.reg 4, .ptr nD (BitVec.ofNat 64 g.stack)), (.cell nD (g.stack / 8), .inp 0)] ++
             saved.mapIdx (fun k l => (.reg l, .inp (k + 1))) ++
             (List.range g.args.length).map fun i => (.reg (argReg i), .ptr (nD + 1 + i) 0),
           post := (List.range Loc.count).map (fun l => (.reg l,
               if l = 4 then .ptr nD (BitVec.ofNat 64 (g.stack + 8)) else
               match saved.idxOf? l with | some k => .inp (k + 1) | none => .any)) ++
             (regions.filter (·.w)).flatMap fun x => (List.range ((x.hi + 7) / 8)).map fun k => (.cell x.base k, .any),
           exit := .inp 0, pub := [] },
    inB := [(7, 0, 2 ^ 16 - 1)], nOut := 0, outB := [] }

def topOk (p : Program) (name : String) (args : List Arg) (stack : Nat) (shared : Bool) (x : Sum × Ann) : Bool :=
  match p.labels.lookup name with
  | some entry =>
    x.1 == topSum { entry, args, stack, «alias» := false, clears := false } p.data.length &&
    x.2.b0 == p.data.length && x.2.spHi ≤ stack && stack ≤ x.2.lowIn && x.2.wide ≤ 1 && x.2.pops == some 0 &&
    (!shared || x.2.keep.isEmpty) && args.length ≤ 6 && stack % 8 == 0
  | none => false

end Isa.Safe.Watched
