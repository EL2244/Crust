import NistP.Machine.Safe.Check
import Isa.Sym.Jobs
/-!
# Finding certificates for `Safe.check`

Nothing here is trusted.
-/
namespace Isa.Safe
open Isa.Core X86 Sym
open Std (HashMap)

partial def trieList {α} (t : Trie α) (acc : Nat := 0) (d : Nat := 0) (out : List (Nat × α) := []) : List (Nat × α) :=
  match t with
  | .nil => out
  | .node v l r =>
    let out := trieList l acc (d + 1) (trieList r (acc + 2 ^ d) (d + 1) out)
    match v with
    | some x => (acc + 2 ^ d - 1, x) :: out
    | none => out

/-- A register, or the word at a register plus a displacement. -/
def watch (S : St) : Watch → AV
  | .reg l => S.reg l
  | .cell b k => (S.cell b k).getD .top
  | .mem r d => match S.reg r with
    | .p b o => match S.N.exact o with
      | some x => (S.cell b ((x + d).toNat / 8)).getD .top
      | none => .top
    | _ => .top
  | _ => .top

structure Hints where
  keys : HashMap Nat (List Watch) := {}
  measure : HashMap Nat Watch := {}
  split : HashMap Nat Loc := {}
  phase : HashMap Nat Nat := {}     -- keys are worked through in this order, then by value
  deep : List (Nat × Nat) := []
  lists : HashMap Nat (Int × Nat × Nat × Int × Nat) := {}     -- first entry, distance, number, some address (from rsp), shift
  strict : Bool := false
  unroll : Nat := 1100

structure Ctx where
  calls : List Nat := []
  loops : List (Nat × Nat × Nat × Nat) := []    -- head, source of the back edge, depth, round
  key : List Nat := []
  meas : Option Watch := none
  part : List Nat := []     -- the case of a split, up to the next node
  deriving Inhabited

def Ctx.id (c : Ctx) (pc : Nat) : List Nat :=
  pc :: c.calls ++ [2 ^ 40] ++ c.loops.flatMap (fun l => [l.1, l.2.2.2]) ++ [2 ^ 40] ++ c.key ++ [2 ^ 40] ++ c.part

def Ctx.prio (c : Ctx) (i : Nat) : List Nat := (if c.key.isEmpty then [0] else c.key) ++ [100 - c.loops.length, i]

def trivial (f : Fact) : Bool := f.lo == 0 && f.hi == 2 ^ 64 - 1 && f.m == 1 && f.zeq.isNone && f.bits == 2 ^ 64 - 1

def Off.key : Off → Nat
  | .k c => 2 * c.toNat
  | .g i => 2 * i + 1

inductive Sum.Arg where
  | ptr (size : Nat) (w : Bool)
  | word (lo hi : Nat)

/-- The common part of two states, as a node. -/
def joinStates (nIn pc : Nat) (A B : St) (widen : Bool) : Node := Id.run do
  let mut names : HashMap (Nat × Nat) Nat := {}
  let mut facts : Array (Nat × Fact) := #[]
  let mut next := nIn
  let mut todo : Array (Off × Off × Nat) := #[]
  let mut regs : Array (Loc × AV) := #[]
  let mut cells : Array (Nat × Nat × AV) := #[]
  let places : List (Place × AV × AV) :=
    (trieList A.regs).map (fun (l, v) => (.reg l, v, B.reg l)) ++
    (trieList A.cells).flatMap fun (b, t) => (trieList t).map fun (k, v) => (.cell b k, v, (B.cell b k).getD .top)
  for (pl, a, b) in places do
    let (a, b) : AV × AV := match a, b with
      | .q n e x o, .q n' e' y o' =>      -- an entry beyond the end takes the other's place
        let o₁ := if (A.N.fact n).hi ≤ e && (B.N.fact n').hi > e' then .k (BitVec.ofNat 64 (B.N.fact o').lo) else o
        let o₂ := if (B.N.fact n').hi ≤ e' && (A.N.fact n).hi > e then .k (BitVec.ofNat 64 (A.N.fact o).lo) else o'
        (.q n e x o₁, .q n' e' y o₂)
      | a, b => (norm A.N a, norm B.N b)
    let same : Bool := match a, b with
      | .w _, .w _ | .cond (.z _), .cond (.z _) | .cond (.nz _), .cond (.nz _) | .cond (.lt ..), .cond (.lt ..)
      | .cond (.ge ..), .cond (.ge ..) => true
      | .p x _, .p y _ | .q _ _ x _, .q _ _ y _ => x == y
      | .pair .., .pair .. => true
      | .code i, .code j => i == j
      | _, _ => false
    if !same then continue
    let mut offs : List Off := []
    for (x, y) in a.offs.zip b.offs do
      let ex := A.N.exact x
      if ex.isSome && ex == B.N.exact y then offs := offs ++ [.k (BitVec.ofNat 64 ex.get!)]
      else if x == y && x.lt nIn then offs := offs ++ [x]
      else match names[(x.key, y.key)]? with
        | some n => offs := offs ++ [.g n]
        | none =>
          names := names.insert (x.key, y.key) next
          todo := todo.push (x, y, next); offs := offs ++ [.g next]; next := next + 1
    let v : AV := match a, offs with
      | .w _, [o] => .w o | .p x _, [o] => .p x o | .cond (.z _), [o] => .cond (.z o) | .cond (.nz _), [o] => .cond (.nz o)
      | .cond (.lt ..), [o, o'] => .cond (.lt o o') | .cond (.ge ..), [o, o'] => .cond (.ge o o')
      | .pair .., [o, o'] => .pair o o' | .q _ e x _, [o, o'] => .q o e x o'
      | a, _ => a
    match pl with
    | .reg l => regs := regs.push (l, v)
    | .cell b k => cells := cells.push (b, k, v)
  for i in [0:nIn] do todo := todo.push (.g i, .g i, i)
  for (x, y, n) in todo do
    let f := A.N.fact x
    let h := B.N.fact y
    let j := factJoin (if f.lo == f.hi then { f with m := 0, r := f.lo } else f) (if h.lo == h.hi then { h with m := 0, r := h.lo } else h)
    let j := if widen then { j with lo := if h.lo < f.lo then 0 else j.lo, hi := if h.hi > f.hi then 2 ^ 64 - 1 else j.hi } else j
    let side (p q : Off) : Option Off :=
      let ex := A.N.exact p
      if ex.isSome && ex == B.N.exact q then some (.k (BitVec.ofNat 64 ex.get!))
      else if p == q && p.lt nIn then some p else (names[(p.key, q.key)]?).map .g
    let z := match f.zeq, h.zeq with
      | some (a, b), some (c, d) => (do pure (← side a c, ← side b d) : Option (Off × Off))
      | _, _ => none
    let j := { j with rel := 0, zeq := z, full := false, plus := none }
    if !trivial j then facts := facts.push (n, j)
  -- cells that hold a word of which nothing is known, and that nothing else names
  let mut uses : HashMap Nat Nat := {}
  for v in regs.map (·.2) ++ cells.map (·.2.2) do
    for o in v.offs do
      if let .g n := o then uses := uses.insert n (uses.getD n 0 + 1)
  for (n, f) in facts do
    uses := uses.insert n 2
    for o in zeqOffs f do
      if let .g n := o then uses := uses.insert n 2
  let cells' := cells.filter fun e => match e.2.2 with | .w (.g n) => n < nIn || uses.getD n 0 > 1 | _ => true
  return { pc, regs := regs.toList, cells := cells'.toList, facts := facts.toList, next, group := 0, steps := 1, succ := [] }

structure Work where
  node : Node
  ctx : Ctx
  joins : Nat := 0
  edges : List (Nat × Nat) := []     -- successor, relation of its measure
  deriving Inhabited

def pcOf (S : St) : Option Nat := match S.rip with | .code i => some i | _ => none

def keyOf (S : St) (ws : List Watch) : List Nat :=
  ws.flatMap fun w => match norm S.N (watch S w) with
    | .w o => [(S.N.exact o).getD (2 ^ 65)]
    | .p b o => [b, (S.N.exact o).getD (2 ^ 65)]
    | .code i => [i]
    | _ => [2 ^ 66]

/-- Code that lies out of line and jumps back into the instructions `lo .. hi`. -/
def comesBack (g : Cfg) (lo hi : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, j =>
    if lo ≤ j && j ≤ hi then true else
    match g.code.get j with
    | some { mn := .s .jmp, ops := [.label (.code t)], .. } => comesBack g lo hi n t
    | some { mn := .s .ret, .. } | none => false
    | _ => j + 1 != lo && comesBack g lo hi n (j + 1)

/-- The context after a step from `i` to `j`; whether a node has to begin there. -/
def advance (g : Cfg) (h : Hints) (c : Ctx) (i j : Nat) (S : St) : Except String (Ctx × Bool) := do
  let mn := if i == 0 then none else (g.code.get i).map (·.mn)
  let mut c := c
  let mut cut := false
  if mn == some (.s .call) && (g.code.get i).any (·.ops == [.label (.code j)]) then c := { c with calls := (i + 1) :: c.calls }
  else if c.calls.head? == some j then c := { c with calls := c.calls.tail }
  let depth := c.calls.length
  c := { c with loops := c.loops.filter fun l => l.2.2.1 < depth || (l.2.2.1 == depth && comesBack g l.1 l.2.1 40 j) }
  if let some m := h.measure[j]? then 
    let m := match m with
      | .mem r d => (match S.reg r with
        | .p b o => .cell b (((S.N.fact o).lo + d).toNat / 8)
        | _ => m)
      | _ => m
    return ({ c with meas := some m }, true)
  if let some ws := h.keys[j]? then return ({ c with key := h.phase.getD j 0 :: keyOf S ws, meas := none }, true)
  if j ≤ i && c.meas.isSome && (mn matches some (.s (.jcc _)) | some (.s .jmp)) then return (c, true)
  if j ≤ i && (match mn with | some (.s (.jcc _)) | some (.s .jmp) | some (.s .repStosq) => true | _ => false) then
    match c.loops.find? (fun l => l.1 == j && l.2.2.1 == depth) with
    | some l =>
      if l.2.2.2 > h.unroll then throw s!"{where_ g.p j}: too many rounds"
      c := { c with loops := (j, max i l.2.1, depth, l.2.2.2 + 1) :: c.loops.filter (·.1 != j) }
    | none => if mn != some (.s .jmp) then c := { c with loops := (j, i, depth, 1) :: c.loops }
  return (c, cut)

def showAV (S : St) (v : AV) : String :=
  let o (x : Off) := let f := S.N.fact x; s!"[{f.lo},{f.hi}] mod {f.m} = {f.r}"
  match v with
  | .w x => o x
  | .p b x => s!"base {b} + {o x}"
  | v => toString (repr v)

/-- Run from a node to the first inconclusive branch, hinted label or exit. -/
partial def runFrom (g : Cfg) (h : Hints) (c : Ctx) (S : St) (n : Nat) : Except String (Nat × Option Loc × List (St × Ctx)) := do
  let some i := pcOf S | throw "no instruction"
  if h.strict then
    if let some us := g.sums.get i then
      if us.all fun u => (applySum g u S).isNone then
        let u := us.head!
        let μ := guess S g.nD u.c.pre (guess S g.nD u.c.pre [])
        throw s!"the contract at {where_ g.p i} does not apply: regions {repr (u.c.regions.filter (!regionIn g.nD μ g.rs ·))}, apart {pairsAll (regionsApart g.nD μ) u.c.regions}, fixed {repr (u.c.fixed.filter (!fixedOk S g.nD μ ·))}, aligned {u.c.aligns.all (alignIn g.nD μ g.al)}"
  match stepA g S with
  | none =>
    let a := match ((g.code.get i).bind sem).bind (·.acc) with
      | some a => let r := normed (evalA g i S [] a.addr S.N); showAV { S with N := r.2 } r.1
      | none => ""
    throw s!"stuck at {where_ g.p i}; address {a}"
  | some l =>
    let l' ← l.mapM fun S' => match pcOf S' with
      | some j => do let (c', cut) ← advance g h c i j S'; pure (S', c', cut || g.c.exit == .code j)
      | none => pure (S', c, true)
    match l' with
    | [(S', c', cut)] =>
      if let some r := (pcOf S').bind (h.split[·]?) then
        return (n + 1, some r, (splitA (some r) S').map fun T => (T, { c' with part := keyOf T [.reg r] }))
      if cut then return (n + 1, none, [(S', c')]) else runFrom g h c' S' (n + 1)
    | _ => return (n + 1, none, l'.map fun x => (x.1, x.2.1))

/-- Regard cells as the entries of a list of pointers that ends with a zero. -/
def asList (S : St) (l : Int × Nat × Nat × Int × Nat) : St :=
  match S.reg 4 with
  | .p b o =>
    let x := (S.N.fact o).lo
    let ks := (List.range l.2.2.1).map fun i => (x + l.1).toNat / 8 + i * l.2.1 / 8
    let last := (ks.find? fun k => S.cell b k == some (.w (.k 0))).getD 0
    { S with cells := ks.foldl (fun m k => setCell m b k (.q (.k (BitVec.ofNat 64 (8 * last + l.2.2.2.2))) (8 * k + l.2.2.2.2) b (match S.cell b k with
        | some (.p _ y) => y
        | _ => .k (BitVec.ofNat 64 (x + l.2.2.2.1).toNat)))) S.cells }
  | _ => S

def withMeasure (n : Node) (c : Ctx) : Node :=
  match c.meas.map (watch n.state) with
  | some (.w (.g t)) => { n with measure := some t }
  | _ => { n with measure := none }

/-- The contract, with the general registers and the low lanes of vector registers that can hold a caller's words and that the code leaves alone. -/
def keepLanes (t : Cfg) (sums : List Sum) (u : Sum) : Sum := Id.run do
  if (t.code.get u.c.entry).all (·.forPublic) || (t.code.get (u.c.entry + 1)).all (·.forPublic) then return u
  let homes := t.p.code.foldl (fun (h : List Nat) x => match x.ops with
    | .v d 128 :: r => if wordMove x && r.any (· matches .r ..) && !h.contains d then d :: h else h
    | _ => h) []
  let mut seen : Std.HashSet Nat := {}
  let mut written : Std.HashSet Nat := {}
  let mut todo := [u.c.entry]
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail
    if seen.contains i || u.c.exit == .code i then continue
    seen := seen.insert i
    let some x := t.code.get i | continue
    if let some μ := (t.sems.get i).bind (·.get) then written := written.insertMany (μ.sets.map (·.1) ++ μ.undef)
    let to := x.ops.filterMap fun | .label (.code j) => some j | .mem { sym := some (.code j), .. } => some j | _ => none
    todo := (if x.mn == .s .ret || x.mn == .s .jmp || x.mn == .s .ud then to else (i + 1) :: to) ++ todo
  let same := (List.range 16 ++ homes.flatMap fun d => [Loc.v d 0, Loc.v d 1]).filter fun l => !written.contains l && u.c.post.lookup (.reg l) == some .any &&
    sums.all fun s => !seen.contains s.c.entry || ((s.c.pre.lookup (.reg l)).isSome && s.c.post.lookup (.reg l) == s.c.pre.lookup (.reg l))
  let pre := u.c.pre ++ (same.filter fun l => (u.c.pre.lookup (.reg l)).isNone).mapIdx fun k l => (.reg l, .inp (u.c.inPlaces.length + k))
  let post := u.c.post.map fun | (.reg l, v) => (.reg l, if same.contains l then (pre.lookup (.reg l)).getD v else v) | e => e
  return { u with c := { u.c with pre, post } }

partial def explore (t : Cfg) (u : Sum) (sums : List Sum) (h : Hints) : Except String Job := do
  let j0 : Job := { u, sums, nodes := [], deep := h.deep }
  let p := t.p
  let g := j0.cfg t
  let nIn := j0.nIn
  let c0 := (← advance g h {} 0 u.c.entry j0.start).1
  let mut work : Array Work := #[{ node := withMeasure (joinStates nIn u.c.entry j0.start j0.start false) c0, ctx := c0 }]
  let mut index : HashMap (List Nat) Nat := {}
  let mut queue : Std.TreeSet (List Nat) := Std.TreeSet.empty.insert [0, 0, 0]
  let mut budget := 400000
  while !queue.isEmpty do
    budget := budget - 1
    if budget == 0 then throw "too many nodes"
    let top := queue.min!
    let i := top.getLast!
    queue := queue.erase top
    let w := work[i]!
    let (steps, split, outs) ← runFrom g h { w.ctx with part := [] } w.node.state 0
    let mut edges := []
    for (S, c) in outs do
      match pcOf S with
      | none => if !exitOk j0 S then throw s!"bad exit from {where_ p w.node.pc}: {repr (u.c.kept.filter fun e => !matchAV [] nIn .nil S.N (ownVal e.2) (S.at e.1))} rax {showAV S (S.reg 0)}"
      | some pc =>
        if ownVal u.c.exit == .code pc then
          if !exitOk j0 S then throw "bad exit"
          continue
        let id := c.id pc
        let S' := match h.lists[pc]? with | some l => asList S l | none => S
        let k ← match index[id]? with
          | some k =>
            let t := work[k]!
            if !t.node.covers g.rs nIn (t.node.bind nIn S) S then
              let n := withMeasure (joinStates nIn pc t.node.state S' (t.joins > 600)) t.ctx
              work := work.set! k { t with node := n, joins := t.joins + 1 }
              queue := queue.insert (c.prio k)
            pure k
          | none =>
            index := index.insert id work.size
            queue := queue.insert (c.prio work.size)
            work := work.push { node := withMeasure (joinStates nIn pc S' S' false) c, ctx := c }
            pure (work.size - 1)
        edges := (k, S) :: edges
    let rels := edges.map fun (k, S) =>
      let t := work[k]!.node
      (k, match t.measure with | some x => (S.N.fact (image nIn (t.bind nIn S) (.g x))).rel | none => 0)
    work := work.modify i fun w => { w with node := { w.node with steps, split }, edges := rels }
  -- strongly connected components, in topological order (Tarjan, without recursion)
  let n := work.size
  let mut num := Array.replicate n 0
  let mut low := Array.replicate n 0
  let mut comp := Array.replicate n n
  let mut stack : List Nat := []
  let mut frames : List (Nat × List Nat) := [(0, work[0]!.edges.map (·.1))]
  let mut cnt := 1
  let mut comps := 0
  num := num.set! 0 1; low := low.set! 0 1; stack := [0]
  while !frames.isEmpty do
    let (v, rest) := frames.head!
    match rest with
    | x :: r =>
      frames := (v, r) :: frames.tail
      if num[x]! == 0 then
        cnt := cnt + 1
        num := num.set! x cnt; low := low.set! x cnt; stack := x :: stack
        frames := (x, work[x]!.edges.map (·.1)) :: frames
      else if comp[x]! == n then low := low.set! v (min low[v]! num[x]!)
    | [] =>
      frames := frames.tail
      if let some (par, _) := frames.head? then low := low.set! par (min low[par]! low[v]!)
      if low[v]! == num[v]! then
        while true do
          let x := stack.head!
          stack := stack.tail
          comp := comp.set! x comps
          if x == v then break
        comps := comps + 1
  -- inside a component: order by the edges that don't decrease the measure
  let mut indeg := Array.replicate n 0
  for v in [0:n] do
    if comp[v]! != n then
      for (x, rel) in work[v]!.edges do
        if comp[x]! != comp[v]! || rel != 2 then indeg := indeg.modify x (· + 1)
  let mut order : Array Nat := #[]
  let mut ready : List Nat := (List.range n).filter fun v => comp[v]! != n && indeg[v]! == 0
  ready := 0 :: ready.filter (· != 0)
  while !ready.isEmpty do
    let v := ready.head!
    ready := ready.tail
    order := order.push v
    for (x, rel) in work[v]!.edges do
      if comp[x]! != comp[v]! || rel != 2 then
        indeg := indeg.modify x (· - 1)
        if indeg[x]! == 0 then ready := x :: ready
  let live := (List.range n).filter (comp[·]! != n)
  if order.size != live.length then
    let bad := live.filter fun v => indeg[v]! > 0 && work[v]!.edges.any fun (x, rel) => comp[x]! == comp[v]! && rel == 0
    throw s!"a loop without a measure near {where_ p work[bad.headD 0]!.node.pc}, key {work[bad.headD 0]!.ctx.key}, edges {work[bad.headD 0]!.edges.map fun (x, r) => (work[x]!.node.pc, work[x]!.node.measure, r)}"
  let mut pos := Array.replicate n 0
  for k in [0:order.size] do pos := pos.set! order[k]! k
  let nodes := order.toList.map fun v =>
    { work[v]!.node with group := comps - comp[v]!, succ := (work[v]!.edges.map fun e => pos[e.1]!).eraseDups }
  return { u, sums, nodes, deep := h.deep }

/-- The contract of a function under the System V convention: pointer arguments (size, written) or words (bounds). -/
def callContract (nD entry stack m r : Nat) (args : List (Sum.Arg)) (result : Option (Nat × Nat)) (outs : Bool := false) : Sum :=
  let argRegs : List Loc := [7, 6, 2, 1, 8, 9, 10, 11]
  let saved : List Loc := [3, 5, 12, 13, 14, 15, Loc.mxcsr]
  let ia := args.zipIdx
  let ptrs := ia.filterMap fun | (.ptr n w, i) => some (n, w, i) | _ => none
  let words := ia.filterMap fun | (.word lo hi, i) => some (lo, hi, i) | _ => none
  let regions : List Region := [⟨nD, 0, stack, true⟩, ⟨nD, stack, stack + 8, false⟩] ++ ptrs.map fun (n, w, i) => ⟨nD + 1 + i, 0, n, w⟩
  let pre : List (Place × Val) :=
    [(.reg 4, .ptr nD (BitVec.ofNat 64 stack)), (.cell nD (stack / 8), .inp 0)] ++ saved.mapIdx (fun k l => (.reg l, .inp (k + 1))) ++
    ptrs.map (fun (_, _, i) => (.reg argRegs[i]!, .ptr (nD + 1 + i) 0)) ++ words.mapIdx fun k (_, _, i) => (.reg argRegs[i]!, .inp (8 + k))
  let named := if outs then (regions.filter fun x => x.w && x.base != nD).flatMap fun x => (List.range ((x.hi + 7) / 8)).map (Place.cell x.base) else []
  let post : List (Place × Val) :=
    (List.range Loc.count).map (fun l => (.reg l,
      if l == 4 then .ptr nD (BitVec.ofNat 64 (stack + 8)) else if l == 0 && (result.isSome || outs) then .out named.length else
      match saved.idxOf? l with | some k => .inp (k + 1) | none => .any)) ++
    (regions.filter (·.w)).flatMap fun x => (List.range ((x.hi + 7) / 8)).map fun k =>
      (.cell x.base k, match named.idxOf? (.cell x.base k) with | some j => .out j | none => .any)
  { c := { entry, regions, aligns := [(nD, m, (r + m - stack % m) % m)], pre, post, exit := .inp 0, pub := [] },
    inB := words.mapIdx fun k (lo, hi, _) => (8 + k, lo, hi), nOut := if result.isSome || outs then named.length + 1 else 0,
    outB := match result with | some (lo, hi) => [(named.length, lo, hi)] | none => [] }

end Isa.Safe
