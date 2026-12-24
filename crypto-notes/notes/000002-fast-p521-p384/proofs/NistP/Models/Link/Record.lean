import NistP.Models.Link.Replay
import Std.Data.HashMap
import Std.Data.HashSet
/-!
# Finding the commands for `Replay.lean`

No proof rests on this file.
1. The script is run as `Job.accepts` runs it, and the uses of rules that go through are noted.
2. Each use of a rule about a program is moved up to the first place where it goes through.
3. The list is cut into pieces of about the same cost.  It is run with all equations dropped between pieces and without lists of
   factors; where a use does not go through, less is dropped.
4. For each piece, the facts and equations that it needs are picked out.
-/
namespace NistP.Link.Record
open Isa.Sym NistP.FPoly NistP.Sched
open NistP.Arith.Net (FStep)
open Std

/-- A use of a rule that went through. -/
structure Used where
  rule : Nat
  i : Inst
  virt : Bool
  /-- for each premise the number of a fact, or the kind of equation -/
  pre : List (Nat ⊕ Nat)
  used : List Nat
  made : List (Nat × List Nat)
  /-- the multiplications of the program, and its results -/
  nodes : List Terms
  outs : List Terms
  /-- the first ghosts of the program and of the conclusions, and the next one -/
  ghosts : Nat × Nat × Nat
  looks : List PLin
  /-- registers that got a name -/
  names : List (Nat × PLin)
  deriving Inhabited

inductive Ev where
  | next (f : FStep)
  | inline (lean : Bool) (first : Nat) (nodes : List Terms)
  | use (lean : Bool) (u : Used)
  | spread
  | again (old new : Nat) (args : List Terms)
  | hold (h : Nat) (e : Terms × Terms × Terms)
  | split (h : Nat) (used made : List Nat)
  /-- between two pieces; for facts that are written anew: kind, old and new number, polynomials -/
  | cut (clear : Bool) (zeros : List Terms) (again : List (Nat × Nat × List Terms))
  deriving Inhabited

structure Rec where
  s : St
  cur : Option FStep := none
  /-- the numbers of the facts, in the order of `s.facts` -/
  ids : Trie (List Nat) := .empty
  reps : List Nat := []
  count : Nat := 0
  versions : Nat := 1
  /-- the facts and, from this number on, the indeterminates that are new since the equations were last dropped -/
  new : List Nat := []
  fresh : Nat := 0
  base : Alg := default
  held : List (Nat × Terms × Terms × Terms) := []
  ev : List Ev := []
  /-- for ghosts and registers of the run before, what stands for them now; for indeterminates that are gone, their values -/
  ghost : Trie Terms := .empty
  reg : Trie PLin := .empty
  gone : Trie Terms := .empty
  deriving Inhabited

def Rec.idsOf (r : Rec) (k : Nat) : List Nat := (r.ids.get k).getD []

/-- The number that a fact had when it was first learned. -/
def origin (i : Nat) : Nat := i % 2 ^ 40

/-- Numbers for the facts that are new in `s`: those of the run before, if there are as many. -/
def Rec.sync (r : Rec) (s : St) (reps : List Nat) (was : List (Nat × List Nat) := []) : Rec × List (Nat × List Nat) :=
  reps.eraseDups.foldl (init := ({ r with s }, [])) fun (r, made) k =>
    let old := r.idsOf k
    let n := (s.bucket k).length - old.length
    if n = 0 then (r, made) else
    let new := ((was.lookup k).filter (·.length = n)).getD (List.range' r.count n).reverse
    ({ r with ids := r.ids.set k (new ++ old), count := r.count + n, new := new ++ r.new
              reps := if r.reps.contains k then r.reps else k :: r.reps }, (k, new) :: made)

def which {α : Type} (l : List α) (ids : List Nat) (p : α → Bool) : Option Nat := (l.findIdx? p).map (ids.getD · 0)

/-- `St.isNz`, with the facts that it uses; the state has what failed. -/
def nzUsesM (m : Nat) (s : St) (ids : List Nat) : Nat → Terms → StateM (HashSet Terms) (Option (List Nat))
  | 0, _ => pure none
  | f + 1, p => do
    match monic m (s.alg.reduce m p) with
    | [] => return none
    | [([], c)] => return if c % m != 0 then some [] else none
    | [(x :: y :: a, c)] =>
      if c % m == 0 then return none
      let mut out := []
      for v in x :: y :: a do
        let some u ← nzUsesM m s ids f [([v], 1)] | return none
        out := u ++ out
      return some out
    | q =>
      if (← get).contains q then return none
      if let some i := which (s.bucket 1) ids fun e => listEq e.args [q] then return some [i]
      for (r, a, b) in (s.alg.prods.get (key (lead q).1)).getD [] do
        if termsEq r q then
          if let some u ← nzUsesM m s ids f a then
            if let some v ← nzUsesM m s ids f b then return some (u ++ v)
      modify (·.insert q)
      return none

def nzUses (m : Nat) (s : St) (ids : List Nat) (f : Nat) (p : Terms) : Option (List Nat) := (nzUsesM m s ids f p).run' {}

/-- The facts from which the statements follow. -/
def premises (m : Nat) (r : Rec) (s : St) (abs : Bool) (bits : List Sel) (pts : List PLin) (env : List Terms) (l : List Pat) :
    Option (List (Nat ⊕ Nat) × List Nat) :=
  Option.map (fun (x : List (Nat ⊕ Nat) × List Nat) => (x.1.reverse, x.2)) <| l.foldlM (init := ([], [])) fun (a, u) f =>
    let k := s.inst m abs bits (s.fold (substL pts f.pt)) env f
    match f.rep, k.args with
    | 0, [x, y] =>
      if termsEq x y || (s.alg.reduce m (sub m x y)).isEmpty then some (.inr 0 :: a, u)
      else if s.alg.eqFac m env f then some (.inr 1 :: a, u)
      else if s.alg.same m x y then some (.inr 0 :: a, u) else none
    | 1, [x] => (nzUses m s (r.idsOf 1) 64 x).map fun v => (.inr 0 :: a, v ++ u)
    | n, _ =>
      (which (s.bucket n) (r.idsOf n) (fun e => pairEq e.pt k.pt && e.bits == k.bits && listEq e.args k.args) <|>
        which (s.bucket n) (r.idsOf n) fun e => pairEq e.pt k.pt && e.bits == k.bits && s.alg.sames m e.args k.args).map fun i =>
        (.inl i :: a, i :: u)

def places (ids : Nat → List Nat) (l : List Pat) (pre : List (Nat ⊕ Nat)) : List Nat :=
  (l.zip pre).map fun
    | (f, .inl i) => (ids f.rep).idxOf i
    | (_, .inr k) => k

/-- `Alg.evalM`, with the values of all multiplications. -/
def evalLog (m : Nat) (o : Mode) (env : List Terms) : Expr → Alg × List Terms → Option ((Alg × List Terms) × Terms)
  | .var i, s => some (s, env.getD i [])
  | .const c, s => some (s, const m c)
  | .add a b, s => (evalLog m o env a s).bind fun x => (evalLog m o env b x.1).bind fun y => some (y.1, add m x.2 y.2)
  | .sub a b, s => (evalLog m o env a s).bind fun x => (evalLog m o env b x.1).bind fun y => some (y.1, sub m x.2 y.2)
  | .neg a, s => (evalLog m o env a s).bind fun x => some (x.1, neg m x.2)
  | .smul c a, s => (evalLog m o env a s).bind fun x => some (x.1, mul m (const m c) x.2)
  | .mul a b, s => (evalLog m o env a s).bind fun x => (evalLog m o env b x.1).bind fun y =>
      (y.1.1.mulM m o x.2 y.2).map fun z => ((z.1, z.2 :: y.1.2), z.2)
  | .sq a, s => (evalLog m o env a s).bind fun x => (x.1.1.mulM m o x.2 x.2).map fun z => ((z.1, z.2 :: x.1.2), z.2)

def linesLog (m : Nat) (o : Mode) (p : Slp) (env : List Terms) (s : Alg) : Option ((Alg × List Terms) × List Terms) :=
  p.lines.foldlM (fun x e => (evalLog m o x.2 e x.1).map fun y => (y.1, x.2 ++ [y.2])) ((s, []), env)

def specOf : Rule → Spec
  | .real _ sp | .virt _ sp => sp

def Rec.apply (c : Cfg) (lean : Bool) (rule : Nat) (i : Inst) (most : Nat) (r : Rec) (was : List (Nat × List Nat) := []) :
    Option (Rec × Used) := do
  let s := r.s
  let (sp, j, outs, s₁, nodes, virt) ← match c.rules[rule]?, r.cur with
    | some (.virt p sp), _ => (linesLog c.m ⟨lean, true⟩ p i.args s.alg).map fun x =>
        (sp, i, p.outs.map fun k => x.2.getD k [], { s with alg := x.1.1 }, x.1.2, true)
    | _, cur => (s.prepare c ⟨lean, true⟩ cur rule i).map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2, [], false)
  guard (s₁.alg.N ≤ s.alg.N + most)
  let x ← s₁.lookAll c sp.abs j.bits j.pts sp.looks
  let pts := j.pts ++ x.2
  let (pre, used) ← premises c.m r x.1 sp.abs j.bits pts (j.args ++ j.ghosts) sp.pre
  let s₂ ← s₁.applyAt c sp j (places r.idsOf sp.pre pre) outs
  let fin := finPts c pts x.1 sp.pre
  let two := which (x.1.bucket 2) (r.idsOf 2)
  let used := used ++ (sp.forbid.map (substL pts)).filterMap fun l =>
    let p := prim (x.1.fold l)
    if fin.contains p.2 then none else
    let q := prim (norm l)
    two (fun e => pairEq e.pt p.2 && e.args.isEmpty) <|> two fun e => pairEq e.pt q.2 && q.1 == p.1 && e.args.isEmpty
  let (r, made) := r.sync s₂ (1 :: 2 :: sp.post.map (·.rep)) was
  let names := ((s₂.steps.take (s₂.len - s.len)).reverse.zipIdx s.len).filterMap fun
    | (.lin o [], k) => some (k, o)
    | _ => none
  let u : Used := { rule, i, virt, pre, used, made, nodes, outs, ghosts := (s.alg.N, s₁.alg.N, s₂.alg.N), looks := x.2, names }
  return ({ r with ev := .use lean u :: r.ev }, u)

def Rec.inline (c : Cfg) (lean : Bool) (r : Rec) : Option (Rec × List Terms × List Terms) := do
  let f ← r.cur
  let p ← c.progs.lookup f.id
  let x ← linesLog c.m ⟨lean, true⟩ p (f.args.map fun l => r.s.alg.reduce c.m (linP c.m l)) r.s.alg
  guard (p.outs.length = f.n)
  let alg := x.1.1.defineM c.m ⟨lean, true⟩ (p.outs.map fun i => x.2.getD i []) f.base
  return ({ r with s := { r.s with alg }, ev := .inline lean r.s.alg.N x.1.2 :: r.ev }, x.2, x.1.2)

def Rec.next (f : FStep) (r : Rec) : Rec := { r with s := r.s.bump (f.base - 1), cur := some f, ev := .next f :: r.ev }

def values {α : Type} : Trie (List α) → List α → List α
  | .nil, acc => acc
  | .node v l r, acc => v.getD [] ++ values l (values r acc)

def Rec.hold (r : Rec) (l : Held) : Rec :=
  l.foldl (fun r e => let h := r.versions * 2 ^ 40
    { r with versions := r.versions + 1, held := (h, e) :: r.held, ev := .hold h e :: r.ev }) r

partial def Rec.spread (c : Cfg) (r : Rec) : Rec := Id.run do
  let m := c.m
  let mut r := { r with ev := .spread :: r.ev }.hold
    ((values r.s.alg.prods []).filter fun e => r.s.alg.equal m e.1 (mul m e.2.1 e.2.2))
  let nf := fun (p : Terms) => monic m (r.s.alg.reduce m p)
  let mut prods : HashMap Terms (List (Nat × Terms × Terms)) := {}
  for (h, e) in r.held do prods := prods.alter (nf e.1) fun l => some ((h, e.2) :: l.getD [])
  let mut todo : List Terms := []
  for (k, i) in (r.s.bucket 1).zip (r.idsOf 1) do
    let [p] := k.args | continue
    let q := nf p
    if q == p then todo := q :: todo else
    if isConst q then continue
    let (r', made) := r.sync (r.s.learn m 1 ⟨[], [], [q]⟩) [1]
    r := { r' with ev := .again i ((made.headD default).2.headD 0) [r.s.alg.reduce m p] :: r'.ev }
    todo := q :: todo
  let mut seen : HashSet Terms := HashSet.ofList todo
  while true do
    let q :: rest := todo | break
    todo := rest
    for (h, a, b) in (prods[q]?).getD [] do
      if (seen.contains (nf a) || isConst (nf a)) && (seen.contains (nf b) || isConst (nf b)) then continue
      let some used := nzUses m r.s (r.idsOf 1) 64 q | continue
      let s := (r.s.learn m 1 ⟨[], [], [r.s.alg.reduce m a]⟩).learn m 1 ⟨[], [], [r.s.alg.reduce m b]⟩
      let (r', made) := r.sync s [1]
      let made := (made.headD default).2
      r := { r' with ev := .split h used made :: r'.ev }
      for q in [nf a, nf b] do
        unless seen.contains q || isConst q do seen := seen.insert q; todo := q :: todo
  return r

/-! ## The search -/

def Rec.use (c : Cfg) (cur : Option FStep) (u : Use) (r : Rec) (loc : List Terms) : Option (Rec × List Terms) := do
  let i ← match c.rules[u.rule]?, cur with
    | some (.real id sp), some f =>
      if id != f.id then none else
      some { r.s.infer c.m sp u loc (f.args.map fun l => r.s.alg.reduce c.m (linP c.m l)) with args := [] }
    | some (.virt _ sp), _ => some (r.s.infer c.m sp u loc [])
    | _, _ => none
  let (r, x) ← r.apply c false u.rule i u.max
  return (r, if x.virt then loc ++ x.outs else loc)

def Rec.try (c : Cfg) (cur : Option FStep) (r : Rec) (loc : List Terms) (us : List Use) :=
  us.findSome? fun u => r.use c cur u loc

def Rec.tryAll (c : Cfg) (l : List (List Use)) (r : Rec) : Rec :=
  l.foldl (fun r us => ((r.try c none [] us).map (·.1)).getD r) r

def Rec.auto (c : Cfg) (a : Auto) : Nat → Rec → Rec
  | 0, r => r
  | k + 1, r =>
    let r₁ := r.tryAll c (a.lifts c.m r.s)
    let r₂ := r₁.tryAll c (a.search c.m r₁.s)
    if (r₂.s.bucket a.over).length = (r.s.bucket a.over).length then r₂ else auto c a k r₂

def Rec.act (c : Cfg) (cur : Option FStep) (a : Act) (r : Rec) (loc : List Terms) : Option (Rec × List Terms) :=
  let s := r.s
  match a with
  | .inline => cur.bind fun _ => (r.inline c false).map fun x => (x.1, loc ++ x.2.1)
  | .use u => r.use c cur u loc
  | .try us => r.try c cur loc us
  | .each u k d =>
    let l := match u.like with
      | none => s.bucket k
      | some e =>
        let x := monic c.m (s.alg.reduce c.m (bif u.glob then globE c.m e else evalP c.m loc e))
        (s.bucket k).filter fun f => termsEq (monic c.m (s.alg.reduce c.m (f.args.headD []))) x
    r.try c cur loc ((l.take d).map fun f => { u with raw := f.args.map some })
  | .all u k d => some (r.tryAll c (((s.bucket k).take d).reverse.map fun f => [{ u with raw := f.args.map some }]), loc)
  | .spread => some (r.spread c, loc)
  | .auto a => some (r.auto c
      { a with only := a.only ++ bif a.near then loc.flatMap fun p => p.map (·.1.headD 0) else [] } a.rounds, loc)

def Rec.acts (c : Cfg) (cur : Option FStep) (l : List Act) (r : Rec) (loc : List Terms) : Option Rec :=
  (l.foldlM (fun (x : Rec × List Terms) a => x.1.act c cur a x.2) (r, loc)).map (·.1)

def search (c : Cfg) (sc : Script) (first last : List Act) (env : List Terms) (fs : List FStep) (r : Rec) : Option Rec := do
  let r ← r.acts c none first env
  let r := fs.zipIdx.foldl (init := r) fun r (f, i) =>
    let r := r.next f
    ((sc i f).findSome? fun p => r.acts c (some f) p (f.args.map (linP c.m) ++ outP f.base f.n)).getD r
  r.acts c none last []

/-! ## Doing again what a run before has done -/

def substitute (m : Nat) (t : Trie Terms) (p : Terms) : Terms :=
  if p.all fun e => e.1.all fun v => (t.get v).isNone then p else
  p.foldr (fun e q => add m (e.1.foldl (fun x v => mul m x ((t.get v).getD [([v], 1)])) [([], e.2)]) q) []

def Rec.value (m : Nat) (r : Rec) (p : Terms) : Terms := r.s.alg.reduce m (substitute m r.gone (substitute m r.ghost p))

def Rec.point (r : Rec) (l : PLin) : PLin := r.s.fold (l.flatMap fun e => scale e.1 ((r.reg.get e.2).getD [(1, e.2)]))

def Rec.match (r : Rec) (first : Nat) (was now : List Terms) : Rec :=
  { r with ghost := (was.zip now).foldr (init := r.ghost) fun
      | ([([g], 1)], q), t => if g ≥ first && g % K != 0 && (t.get g).isNone then t.set g q else t
      | _, t => t }

def Rec.redo (c : Cfg) (lean : Bool) (r : Rec) : Ev → Option Rec
  | .next f => some (r.next f)
  | .inline _ first nodes => (r.inline c lean).map fun x => x.1.match first nodes x.2.2
  | .use _ u => do
    let i : Inst := ⟨u.i.args.map (r.value c.m), u.i.ghosts.map (r.value c.m), u.i.pts.map r.point, u.i.bits⟩
    let (r, x) ← r.apply c lean u.rule i (u.ghosts.2.1 - u.ghosts.1) u.made
    let k := u.ghosts.2.2 - u.ghosts.2.1
    let r := (r.match u.ghosts.1 u.nodes x.nodes).match u.ghosts.1 (Link.fresh u.ghosts.2.1 k) (Link.fresh x.ghosts.2.1 k)
    let r := { r with reg := (u.looks.zip x.looks).foldl (fun t e => t.set (e.1.headD default).2 e.2) r.reg }
    return u.names.foldl (fun r e => { r with reg := r.reg.set e.1 (r.point e.2) }) r
  | .spread => some (r.spread c)
  | _ => some r

def varsOf (l : List Terms) : List Nat := l.flatMap fun p => p.flatMap (·.1)

def Used.vars (u : Used) : List Nat := varsOf (u.i.args ++ u.i.ghosts ++ u.nodes ++ u.outs)

/-- What was done, without the details of `spread`; the facts that it found are given its place. -/
def done (r : Rec) : Array Ev × HashMap Nat Nat := Id.run do
  let mut out := #[]
  let mut maker := {}
  for e in r.ev.reverse do
    match e with
    | .again _ x _ => maker := maker.insert x (out.size - 1)
    | .split _ _ l => maker := l.foldl (·.insert · (out.size - 1)) maker
    | .hold .. | .cut .. => pure ()
    | .use _ u => maker := (u.made.flatMap (·.2)).foldl (·.insert · out.size) maker; out := out.push e
    | e => out := out.push e
  return (out, maker)

/-- Each use of a rule about a program at the first place where it goes through. -/
def hoist (c : Cfg) (r₀ r₁ : Rec) : Option Rec := do
  let (ops, maker) := done r₁
  let mut from' : HashMap Nat Nat := {}     -- where an indeterminate comes from
  let mut need : Array (List Nat) := #[]
  let mut after : Array (List Nat) := Array.replicate ops.size []
  let mut first : Array Nat := #[]
  let mut cur : FStep := default
  for e in ops, k in [0:ops.size] do
    match e with
    | .next f => cur := f; from' := (List.range' f.base f.n).foldl (fun t b => t.insert (K * b) k) from'
    | .inline _ g nodes =>
      from' := (varsOf nodes).foldl (fun t v => if v ≥ g then t.insertIfNew v k else t) from'
      from' := (List.range' cur.base cur.n).foldl (fun t b => t.insert (K * b) k) from'
    | .use _ u => from' := (List.range' u.ghosts.1 (u.ghosts.2.2 - u.ghosts.1)).foldl (·.insert · k) from'
    | _ => pure ()
    let l := match e with
      | .use _ u => if u.virt then ((u.vars.filterMap (from'[·]?) ++ u.used.filterMap (maker[·]?)).filter (· != k)).eraseDups else [k]
      | _ => [k]
    let p := l.foldl (fun p j => max p (first.getD j k)) 0
    need := need.push l; first := first.push p
    if p < k then after := after.modify p (k :: ·)
  let mut r := r₀
  let mut finished : HashSet Nat := {}
  let mut waiting : List (Nat × Nat × Nat) := []     -- the use, when to try it again, how long to wait then
  for e in ops, k in [0:ops.size] do
    unless finished.contains k do
      r ← r.redo c false e
      finished := finished.insert k
    let mut rest := []
    for (j, t, d) in (waiting ++ after[k]!.reverse.map (·, 0, 1)).mergeSort (·.1 ≤ ·.1) do
      if finished.contains j then continue
      if t ≤ k && need[j]!.all finished.contains then
        if let some r' := r.redo c false ops[j]! then r := r'; finished := finished.insert j
        else rest := (j, k + d, 2 * d) :: rest
      else rest := (j, t, d) :: rest
    waiting := rest.reverse
  return r

/-! ## Dropping the equations -/

def substAll (m : Nat) (subs : List (Nat × Terms)) (p : Terms) : Terms :=
  subs.foldl (fun p (x, q) => if p.any (·.1.contains x) then subst1 m x q p else p) p

/-- Level 1 keeps linear equations between what is used later, level 2 all of them.  `live` has the elements that later steps read,
`later` the indeterminates that later uses name. -/
def Rec.cut (c : Cfg) (level : Nat) (live later : List Nat) (isUsed : Nat → Bool) (holds : Bool) (r : Rec) : Rec := Id.run do
  if level = 0 then return { r with ev := .cut false [] [] :: r.ev }
  let m := c.m
  let a := r.s.alg
  let isLive := HashSet.ofList (live.map (K * ·))
  let stays := fun (v : Nat) => v < r.fresh || isLive.contains v
  let mut subs : Array (Nat × Terms) := #[]
  let mut rows := []
  for b in live do
    let x : Terms := [([K * b], 1)]
    let row := r.base.reduce m (substAll m subs.toList (sub m (a.reduce m x) x))
    match row.reverse.find? fun t => t.1.length == 1 && !stays (t.1.headD 0) && (row.filter (·.1.contains (t.1.headD 0))).length == 1 with
    | some t => subs := subs.push (t.1.headD 0, mulTerm m [] (inv m (m - t.2)) (row.filter (·.1 != t.1)))
    | none => unless row.isEmpty do rows := row :: rows
  let conv := fun (p : Terms) => substAll m subs.toList (a.reduce m p)
  let isNew := HashSet.ofList r.new
  let mut seen := isLive.insertMany (varsOf (later.map fun v => conv (r.value m [([v], 1)])))
  for k in r.reps do
    for f in r.s.bucket k, i in r.idsOf k do
      if isUsed i then seen := seen.insertMany (varsOf (if isNew.contains i then f.args.map conv else f.args))
  let mut zeros : List Terms := []
  let mut base := r.base
  for p in rows.reverse ++ (values a.rels []).filterMap fun e =>
      if (r.base.find e.1).isSome then none else some (substAll m subs.toList (sub m [(e.1, 1)] (a.reduce m e.2))) do
    let p := base.reduce m p
    if !p.isEmpty && (level = 2 || linear p) && p.all (·.1.all seen.contains) && a.equal m p [] then
      zeros := p :: zeros; base := base.addRel m p
  let new := { a.clear with rels := base.rels }
  let conv := fun (p : Terms) => new.reduce m (conv p)
  let mut r := r
  if holds then
    r := r.hold (((values a.prods []).map fun (x, y, z) => (conv x, conv y, conv z)).filter fun (x, y, z) => a.equal m x (mul m y z))
  let mut again := []
  let mut facts := r.s.facts
  let mut ids := r.ids
  let mut versions := r.versions
  for k in r.reps do
    let l := (r.s.bucket k).zip (r.idsOf k)
    let n := (l.takeWhile (isNew.contains ·.2)).length
    if n = 0 then continue
    let mut out := []
    for (f, i) in l.take n do
      let args := if isUsed i then f.args.map conv else f.args
      if listEq args f.args || !a.equals m f.args args then out := (f, i) :: out else
      let j := versions * 2 ^ 40 + origin i
      again := (i, j, args) :: again
      out := ({ f with args := if k == 1 then args.map (monic m) else args }, j) :: out
      versions := versions + 1
    let l := out.reverse ++ l.drop n
    facts := facts.set k (l.map (·.1))
    ids := ids.set k (l.map (·.2))
  -- elements and ghosts that had an equation of their own, and those that were solved for
  let lost := ((values a.rels []).filterMap fun e => match e.1 with
    | [v] => if stays v then none else some v
    | _ => none) ++ (subs.map (·.1)).toList
  let gone := lost.foldl (fun t v => t.set v (conv [([v], 1)])) r.gone
  return { r with s := { r.s with alg := new, facts }, ids, versions, new := [], fresh := a.N, base, gone
                  ev := .cut true zeros.reverse again :: r.ev }

def products : Expr → Nat
  | .var _ | .const _ => 0
  | .add a b | .sub a b => products a + products b
  | .mul a b => products a + products b + 1
  | .neg a | .smul _ a => products a
  | .sq a => products a + 1

def weight (c : Cfg) (cur : FStep) : Ev → Nat
  | .inline .. =>
    let p := (c.progs.lookup cur.id).getD default
    10 * (p.lines.map products).sum + p.lines.length + 4 * p.outs.length + cur.args.length
  | .use _ u =>
    match c.rules[u.rule]! with
    | .virt p sp => 10 * (p.lines.map products).sum + p.lines.length + 4 * (sp.pre.length + sp.post.length + sp.forbid.length)
    | .real _ sp => 4 * (sp.pre.length + sp.post.length + sp.forbid.length + sp.looks.length) + sp.nArg
  | .split .. | .hold .. => 6
  | _ => 1

/-! ## Rules about single steps

A piece that is one step with the rules used on it becomes, where that goes through, one rule about the step: its premises are the
facts and equations that the piece starts from, its conclusions those that the next move keeps. The rule is derived once, on
indeterminates, and applied at each step where it fits. -/

def termsExpr (v : Nat → Nat) (p : Terms) : Expr :=
  p.foldr (fun t e => .add (.smul t.2 (t.1.foldr (fun x a => .mul (.var (v x)) a) (.const 1))) e) (.const 0)

def renameT (m : Nat) (σ : Nat → Nat) (p : Terms) : Terms :=
  p.foldr (fun t q => add m (mulTerm m (t.1.map σ |>.mergeSort (· ≤ ·)) t.2 [([], 1)]) q) []

/-- The places of the premises, as `St.hasAllAt` reads them, if the premises hold. -/
def placesOf (m : Nat) (s : St) (abs : Bool) (bits : List Sel) (pts : List PLin) (env : List Terms) : List Pat → Option (List Nat)
  | [] => some []
  | f :: l => do
    let k := s.inst m abs bits (s.fold (substL pts f.pt)) env f
    let i ← match f.rep, k.args with
      | 0, [_, _] => if s.alg.eqFac m env f then some 1 else if s.hasAt m 0 k 0 then some 0 else none
      | 1, [_] => if s.hasAt m 1 k 0 then some 0 else none
      | r, _ => (List.range (s.bucket r).length).find? (s.hasAt m r k ·)
    return i :: (← placesOf m s abs bits pts env l)

/-- `Run.cmd`, with the places of the premises found anew. -/
def cmdWhy (c : Cfg) : Run → Cmd → Except String (Run × Cmd)
  | t, .use r i _ l => do
    let some (sp, j, outs, s₁) := t.s.prepare c ⟨l, false⟩ t.cur r i | throw s!"prepare {r}"
    let some x := s₁.lookAll c sp.abs j.bits j.pts sp.looks | throw s!"looks {r}"
    let some at' := placesOf c.m x.1 sp.abs j.bits (j.pts ++ x.2) (j.args ++ j.ghosts) sp.pre
      | let bad := sp.pre.filter fun f => (placesOf c.m x.1 sp.abs j.bits (j.pts ++ x.2) (j.args ++ j.ghosts) [f]).isNone
        let brief := fun (p : Terms) => (p.map fun t => (t.1, t.2 % 1000)).take 4
        throw s!"premises {r}: {bad.map (·.rep)} {bad.map fun f => let k := x.1.inst c.m sp.abs j.bits (x.1.fold (substL (j.pts ++ x.2) f.pt)) (j.args ++ j.ghosts) f; (k.pt, k.args.map brief)} have {(x.1.bucket ((bad.headD default).rep)).map fun e => (e.pt, e.args.map brief)}"
    let some t' := t.cmd c false (.use r i at' l) | throw s!"apply {r} {outs.length}"
    return (t', .use r i at' l)
  | t, a => match t.cmd c false a with
    | some t' => pure (t', a)
    | none => throw "inline"

def cmdAuto (c : Cfg) (t : Run) (a : Cmd) : Option (Run × Cmd) := (cmdWhy c t a).toOption

def cmdsWhy (c : Cfg) : List Cmd → Run → Except String (Run × List Cmd)
  | [], t => pure (t, [])
  | a :: l, t => do
    let (t, a) ← cmdWhy c t a
    let (t, l) ← cmdsWhy c l t
    return (t, a :: l)

def cmdsAuto (c : Cfg) : List Cmd → Run → Option (Run × List Cmd)
  | [], t => some (t, [])
  | a :: l, t => do
    let (t, a) ← cmdAuto c t a
    let (t, l) ← cmdsAuto c l t
    return (t, a :: l)

/-- The entries of a trie with their keys. -/
def keyed {α : Type} : Trie α → Nat → Nat → List (Nat × α)
  | .nil, _, _ => []
  | .node v l r, acc, pow => (v.map fun x => [(acc + pow - 1, x)]).getD [] ++ keyed l acc (2 * pow) ++ keyed r (acc + pow) (2 * pow)

def factsOf (s : St) : List (Nat × Known) := (keyed s.facts 0 1).flatMap fun (r, l) => l.reverse.map (r, ·)

/-- A rule for the piece, the commands on indeterminates, and how it is used here. -/
structure Macro where
  id : Nat
  sp : Spec
  cmds : List Cmd
  stop : Run
  at' : List Nat
  use : Inst
  deriving Inhabited

def macroOf (c : Cfg) (t₀ : Run) (cmds : List Cmd) (t₁ : Run) (keep : List (Nat × Known)) (zeros : List Terms) : Except String Macro := do
  let m := c.m
  let (.next f) :: rest := cmds | throw "no step"
  unless (rest.all fun | .inline _ | .use .. => true | _ => false) do throw "rest.all fun | .inline _ | .us"
  unless (rest.all fun | .use r .. => r < c.rules.length | _ => true) do throw "rest.all fun | .use r .. => r "
  let s := t₀.s
  let fresh := (t₁.s.steps.take (t₁.s.len - s.len)).reverse
  unless (fresh.all fun | .lin _ _ => true | _ => false) do throw "fresh.all fun | .lin _ _ => tr"
  let start := K * (f.base - 1) + 1
  -- the indeterminates that were there before, in their order, and the registers
  let facts := factsOf s
  let rels := (values s.alg.rels []).map fun e => sub m [(e.1, 1)] e.2
  let insts := rest.flatMap fun | .use _ i .. => i.args ++ i.ghosts | _ => []
  let olds := (varsOf (facts.flatMap (·.2.args) ++ rels ++ insts ++ keep.flatMap (·.2.args) ++ zeros) ++
    f.args.flatMap (·.terms.map (K * ·.1))).filter (· < start) |>.eraseDups.mergeSort (· ≤ ·)
  let nArg := f.args.length
  let nG := olds.length
  unless 1 + nG < K do throw "1 + nG < K"
  let gi := fun (v : Nat) => olds.idxOf v
  let σ := fun (v : Nat) => if v < start then 1 + gi v else v - start + K * (nArg - 1) + 1
  let ev := fun (v : Nat) => if v < start then nArg + gi v else if v % K == 0 then nArg + nG + (v / K - f.base) else 1000000
  -- registers that are named combinations of others are written out, down to those that the facts name
  let atoms := facts.flatMap (·.2.pt.map (·.2))
  let all := t₁.s.steps
  let defOf := fun (r : Nat) => if atoms.contains r then none else match all[t₁.s.len - 1 - r]? with
    | some (.lin o []) => some o
    | _ => none
  let rec expand : Nat → PLin → PLin
    | 0, l => l
    | n + 1, l => norm (l.flatMap fun (c', r) => match defOf r with
      | some o => scale c' (expand n o)
      | none => [(c', r)])
  let regs := ((facts.flatMap (·.2.pt) ++ (rest.flatMap fun | .use _ i .. => i.pts.flatten | _ => []) ++
    keep.flatMap (·.2.pt) ++ fresh.flatMap (fun | .lin o l => o ++ l.flatten | _ => [])).flatMap (expand 8 [·]) |>.map (·.2)).filter
      (· < s.len) |>.eraseDups.mergeSort (· ≤ ·)
  let ρ := fun (l : PLin) => (expand 8 l).map fun (c', r) => (c', regs.idxOf r)
  unless ((expand 8 (keep.flatMap (·.2.pt))).all fun e => regs.contains e.2) do throw "(expand 8 (keep.flatMap (·.2.p"
  let pat := fun (r : Nat) (k : Known) => ({ rep := r, bits := k.bits, pt := ρ k.pt, args := k.args.map (termsExpr ev) } : Pat)
  unless ((keep.flatMap (·.2.args) ++ zeros).all fun p => varsOf [p] |>.all fun v => v < start || v % K == 0 && v / K ≥ f.base) do throw "(keep.flatMap (·.2.args) ++ ze"
  let argEqs := f.args.zipIdx.map fun (a, i) =>
    ({ rep := 0, args := [.var i, termsExpr ev (linP m a)] } : Pat)
  let zeroPat := fun (p : Terms) => ({ rep := 0, args := [termsExpr ev p, .const 0] } : Pat)
  let sp : Spec := {
    nArg := nArg, nOut := f.n, nG := nG, nPt := regs.length, abs := true,
    pre := argEqs ++ rels.map zeroPat ++ facts.map (fun e => pat e.1 e.2),
    forbid := fresh.filterMap (fun | .lin [] [p] => some (ρ p) | _ => none),
    post := keep.map (fun e => pat e.1 e.2) ++ zeros.map zeroPat }
  let c' := { c with name := false }
  let g₀ := sp.start c'
  let renamed := rest.map fun
    | .use r i _ l => .use r ⟨i.args.map (renameT m σ), i.ghosts.map (renameT m σ), i.pts.map ρ, i.bits⟩ [] l
    | a => a
  let (t, gcmds) ← cmdsWhy c' (.next ⟨f.id, (List.range nArg).map Arith.Net.Lin.var, nArg, f.n⟩ :: renamed) g₀
  let env := outP 0 nArg ++ Link.fresh 1 nG ++ (outsOf nArg f.n).map (linP m)
  let some at' := placesOf m t.s true [] ((List.range (sp.nPt + sp.looks.length)).map fun i => [(1, i)]) env sp.post | throw "generic conclusions"
  unless sp.finish c (outsOf nArg f.n) t.s [] at' do throw "sp.finish c (outsOf nArg f.n) "
  let use : Inst := ⟨[], olds.map fun v => [([v], 1)], regs.map fun r => [(1, r)], []⟩
  return ⟨f.id, sp, gcmds, t, at', use⟩

/-- A move, what it leads to, the rules that the commands use, the commands, and what they lead to. -/
structure Piece where
  move : Move
  start : Run
  aside : Trie Filed
  rules : List Bool
  cmds : List Cmd
  stop : Run
  deriving Inhabited

structure Result where
  pieces : Array Piece
  /-- the rules about single steps, and their derivations -/
  more : List (Nat × Spec) := []
  macros : Array Macro := #[]
  /-- for the last state -/
  at' : List Nat
  h : List Terms
  log : String
  deriving Inhabited

/-- `finish` gives the premises at the end, what they use, and the values of further elements. -/
abbrev Finish := Rec → Option (List (Nat ⊕ Nat) × List Nat × List Terms)

/-- The run with equations dropped. -/
def lighten (c : Cfg) (r₀ r₁ : Rec) (atEnd : List Nat) (finish : Finish) (size : Nat) : Except String (Rec × String) := do
  let (ops, _) := done r₁
  let n := ops.size
  let some (_, used, h) := finish r₁ | throw "the search does not reach the result"
  -- where pieces begin: by the steps alone, as far as that goes, so that runs with the same steps are cut alike
  let mut starts : Array Nat := #[0]
  let mut (total, w) := (0, 0)
  let mut cur : FStep := default
  let mut lastStep : HashMap Nat Nat := HashMap.ofList (atEnd.map (·, n))
  let mut lastFact : HashMap Nat Nat := {}
  let mut lastVar : HashMap Nat Nat := {}
  let mut born : HashMap Nat Nat := {}
  let mut tops : Array Nat := #[]
  let mut spreads := 0
  for e in ops, k in [0:n] do
    if let .next f := e then
      cur := f
      let more := total + 40 + 2 * weight c f (.inline true 0 [])
      let heavy := ((c.progs.lookup f.id).map fun p => decide ((p.lines.map products).sum ≥ 6)).getD false
      if (heavy || more / size != total / size) && w > 0 then starts := starts.push k; w := 0
      total := more
      for b in f.args.flatMap (·.terms.map (·.1)) do lastStep := lastStep.alter b fun o => some (max k (o.getD 0))
    if w ≥ 2 * size then starts := starts.push k; w := 0
    w := w + weight c cur e
    tops := tops.push (if e matches .next _ then cur.base else cur.base + cur.n)
    match e with
    | .use _ u =>
      for x in u.used do lastFact := lastFact.insert x k
      for v in u.vars ++ List.range' u.ghosts.1 (u.ghosts.2.2 - u.ghosts.1) do lastVar := lastVar.insert v k; born := born.insertIfNew v k
    | .inline _ _ nodes => for v in varsOf nodes do lastVar := lastVar.insert v k; born := born.insertIfNew v k
    | .spread => spreads := k + 1
    | _ => pure ()
  for x in used do lastFact := lastFact.insert x n
  for v in varsOf h do lastVar := lastVar.insert v n
  let known := HashSet.ofList (r₁.reps.flatMap r₁.idsOf)
  let found := HashSet.ofList (r₁.ev.flatMap fun | .again _ x _ => [x] | .split _ _ l => l | _ => [])
  let (elements, vars) := ((lastStep.toArray.qsort (·.1 < ·.1)).toList, lastVar.toList)
  let (facts, births, top, upTo) := (lastFact, born, tops, spreads)
  let ones := HashSet.ofList (r₁.idsOf 1)
  let cutAt := fun (k level : Nat) (r : Rec) => r.cut c level ((elements.filter fun e => e.2 ≥ k && e.1 < top.getD k 0).map (·.1))
    ((vars.filter fun e => e.2 ≥ k && if e.1 % K = 0 then e.1 / K < top.getD k 0 else births.getD e.1 0 < k).map (·.1))
    (fun i => facts.getD (origin i) 0 ≥ k || !known.contains (origin i) || found.contains (origin i) || k < upTo && ones.contains (origin i)) (k < upTo)
  starts := starts.push n
  let bounds := starts
  -- pieces `a` to `b`; where a use fails, it is tried again with factors
  let window := fun (a b level : Nat) (lean : Array Bool) (r : Rec) => show Except Nat (List Rec × Array Bool) from do
    let mut r := r
    let mut out := []
    let mut lean := lean
    for p in [a:b + 1] do
      r := cutAt bounds[p]! (if p = a then level else 0) r
      for k in [bounds[p]!:bounds[p + 1]!] do
        if let some r' := r.redo c lean[k]! ops[k]! then r := r'
        else if let some r' := r.redo c false ops[k]! then r := r'; lean := lean.set! k false
        else throw k
      out := r :: out
    if bounds[b + 1]! = n && (finish r).isNone then throw n
    return (out, lean)
  let mut states : Array Rec := #[{ r₀ with count := r₁.count }]
  let mut level : Array Nat := #[]
  let mut lean : Array Bool := Array.replicate n true
  let mut log := ""
  for b in [0:bounds.size - 1] do
    level := level.push (if b = 0 then 0 else 1)
    let mut d := 0
    let mut why := 0
    while true do
      let a := b - d
      let full := fun (from' : Nat) => lean.mapIdx fun k x => x && (k < from' || bounds[b + 1]! ≤ k)
      let levels := if level[a]! = 0 then [0] else if d = 0 then [1, 2] else [2]
      let tries := (if d ≤ 2 then levels.map (·, lean) else []) ++ levels.map (·, full bounds[a]!)
      let mut got := none
      for (lv, ln) in tries do
        match window a b lv ln states[a]! with
        | .ok x => got := some (lv, x); break
        | .error k => why := k
      if let some (lv, l, ln) := got then
        let mut (l, ln) := (l, ln)
        -- fewer with factors may do
        let (old, new) := (lean, ln)
        let mut parts := [(List.range' bounds[a]! (bounds[b + 1]! - bounds[a]!)).filter fun k => !new[k]! && old[k]! &&
          match ops[k]! with | .inline _ _ l => !l.isEmpty | .use _ u => !u.nodes.isEmpty | _ => false]
        for _ in [0:if d ≤ 2 then 12 else 0] do
          let part :: rest := parts | break
          parts := rest
          if let .ok x := window a b lv (part.foldl (·.set! · true) ln) states[a]! then
            if (part.filter (x.2[·]!)).length * 2 > part.length then (l, ln) := x; continue
          if part.length > 1 then parts := rest ++ [part.take (part.length / 2), part.drop (part.length / 2)]
        states := states.extract 0 (a + 1) ++ l.reverse.toArray
        lean := ln
        level := level.mapIdx fun p x => if p = a then lv else if p > a then 0 else x
        if d > 4 then log := log ++ s!"piece {b} (rule {match ops[why]? with | some (.use _ u) => u.rule | _ => 999}) needs {d}; "
        break
      if a = 0 then throw s!"use {why} of {n} does not go through again"
      d := if d + 1 = b then b else min (b - 1) (if d < 2 then d + 1 else 2 * d)
  return (states.back!, log ++ s!"{n} steps and uses, {((lean.zip ops).filter fun | (false, .inline _ _ l) => !l.isEmpty | (false, .use _ u) => !u.nodes.isEmpty | _ => false).size} with factors; {level.size} pieces: {String.join (level.map toString).toList}")

/-- The pieces, each with what it needs. -/
def pieces (c : Cfg) (r₀ r : Rec) (env : List Terms) (post : List Pat) (finish : Finish) (join : Bool) : Except String Result := do
  let some (pre, used, h) := finish r | throw "the result is lost"
  let evs := r.ev.reverse.toArray
  let n := evs.size
  -- from the end: what is used at all, the last use of a look-up, and for each piece its needs
  let mut live : HashSet Nat := HashSet.ofList used
  let mut lastLook : HashMap Nat Nat := {}
  let mut needs : List (List Nat × List Nat) := []      -- facts and products; indeterminates until the equations are dropped
  let mut want := used
  let mut vars := varsOf (env ++ h)
  for e in r.ev, j in [0:n] do
    match e with
    | .next f => vars := f.args.flatMap (·.terms.map (K * ·.1)) ++ vars
    | .use _ u =>
      live := live.insertMany u.used; want := u.used ++ want; vars := varsOf (u.i.args ++ u.i.ghosts) ++ vars
      for l in u.looks do lastLook := lastLook.insertIfNew (l.headD default).2 (n - 1 - j)
    | .again old new _ => if live.contains new then live := live.insert old; want := old :: want
    | .split x u made => if made.any live.contains then live := live.insertMany (x :: u); want := x :: u ++ want
    | .hold x e => if live.contains x then vars := varsOf [e.1, e.2.1, e.2.2] ++ vars
    | .cut clear zeros again =>
      needs := (want, vars) :: needs
      want := []
      if clear then
        let again := again.filter (live.contains ·.2.1)
        live := live.insertMany (again.map (·.1))
        vars := varsOf (zeros ++ again.flatMap (·.2.2))
    | _ => pure ()
  let mut t : Run := ⟨none, r₀.s, []⟩
  let mut ids := r₀.ids
  let mut reps := r₀.reps
  let mut held : List Nat := []
  let mut aside : Trie Filed := .empty
  let mut slot : HashMap Nat Nat := {}
  let mut count := 0
  let mut zeroes : Array (Terms × Nat) := #[]
  let mut out : Array Piece := #[]
  let mut cmds : List Cmd := []
  let mut rules : Array (Nat × Spec) := #[]
  let mut macros : Array Macro := #[]
  let close := fun (out : Array Piece) (cmds : List Cmd) (t : Run) => out.modify (out.size - 1) fun p =>
    let rules := cmds.filterMap fun | .use k .. => some k | _ => none
    { p with cmds := cmds.reverse, stop := t, rules := (List.range (rules.foldl max 0 + 1)).map rules.contains }
  for e in evs, i in [0:n] do
    let idsOf := fun k => (ids.get k).getD []
    let mut cmd : Option Cmd := none
    match e with
    | .next f => cmd := some (.next f)
    | .inline l .. => cmd := some (.inline l)
    | .use l u =>
      cmd := some (.use u.rule u.i (places idsOf (specOf c.rules[u.rule]!).pre u.pre) l)
      for (k, new) in u.made do
        ids := ids.set k (new ++ idsOf k)
        unless reps.contains k do reps := k :: reps
    | .again old new args =>
      if live.contains new then
        cmd := some (.again ⟨1, (idsOf 1).idxOf old, some args⟩)
        ids := ids.set 1 (new :: idsOf 1)
    | .hold x e => if live.contains x then cmd := some (.hold e.1 e.2.1 e.2.2); held := x :: held
    | .split x _ made =>
      if made.any live.contains then
        cmd := some (.split (held.idxOf x))
        ids := ids.set 1 (made ++ idsOf 1)
    | .spread => pure ()
    | .cut clear zeros again =>
      let mut put : List (Nat × Put) := []
      let again := again.filter (live.contains ·.2.1)
      let anew := HashMap.ofList again
      for k in reps do
        for x in idsOf k, p in [0:(idsOf k).length] do
          if let some (y, args) := anew[x]? then
            unless slot.contains y do put := (count, .fact ⟨k, p, some args⟩) :: put; slot := slot.insert y count; count := count + 1
          else if live.contains x && !slot.contains x then
            put := (count, .fact ⟨k, p, none⟩) :: put; slot := slot.insert x count; count := count + 1
      for (x, y, args) in again do
        unless slot.contains y do put := (count, .again (slot.getD x 0) args) :: put; slot := slot.insert y count; count := count + 1
      for x in held, p in [0:held.length] do
        unless slot.contains x do put := (count, .prod p) :: put; slot := slot.insert x count; count := count + 1
      -- the piece that ends here as one rule, if it goes through so
      if let some last := out.back? then
        let keep := put.reverse.filterMap fun | (_, .fact k) => some k | _ => none
        let puts := put.reverse.filterMap fun | (_, .zero z) => some z | _ => none
        if join && clear && last.move.clear && keep.length + puts.length = put.length then
          let kept := keep.filterMap fun k => (t.s.kept c.m k).map (k.r, ·)
          if kept.length = keep.length then
            match macroOf c last.start cmds.reverse t kept puts with
            | .error _ => pure ()
            | .ok mc =>
              let (idx, more') := match rules.findIdx? (· == (mc.id, mc.sp)) with
                | some i => (c.rules.length + i, rules)
                | none => (c.rules.length + rules.size, rules.push (mc.id, mc.sp))
              let c' := c.ext more'.toList
              let (.next f) :: _ := cmds.reverse | pure ()
              if let some (t', l) := cmdsAuto c' [.next f, .use idx mc.use [] true] last.start then
                let put' := put.mapM fun
                  | (n, .fact k) => (t.s.kept c.m k).bind fun e =>
                      let e := if k.r == 1 then { e with args := e.args.map (monic c.m) } else e
                      ((List.range (t'.s.bucket k.r).length).find? fun i => match ((t'.s.bucket k.r).drop i).head? with
                        | some x => pairEq x.pt e.pt && x.bits == e.bits && listEq x.args e.args
                        | none => false).map
                        fun i => (n, Put.fact ⟨k.r, i, none⟩)
                  | (n, .zero z) => if t'.s.alg.equal c.m z [] then some (n, .zero z) else none
                  | _ => none
                if let some put' := put' then
                  if (t'.s.steps.take (t'.s.len - last.start.s.len)).length == (t.s.steps.take (t.s.len - last.start.s.len)).length then
                    rules := more'; put := put'; cmds := l.reverse; t := t'
                    if !(macros.any fun x => x.id == mc.id && x.sp == mc.sp) then macros := macros.push mc
      out := close out cmds t
      cmds := []
      let (wanted, names) := needs.headD default
      needs := needs.tail
      let wanted := (wanted.filter slot.contains).eraseDups.mergeSort fun x y => origin x < origin y || origin x == origin y && x ≤ y
      let mut fetch := []
      if clear then
        for z in zeros do put := (count, .zero z) :: put; zeroes := zeroes.push (z, count); count := count + 1
        let some a := t.put c.m put.reverse aside | throw s!"move {i} fails"
        -- the facts that are fetched until the equations are dropped again
        let ahead := wanted ++ ((((evs.extract (i + 1) n).toList.filterMap fun | .cut b .. => some b | _ => none).takeWhile (!·)).zip needs).flatMap (·.2.1)
        let mut seen := (HashSet.ofList names).insertMany (ahead.flatMap fun x => match (slot[x]?).bind a.get with
          | some (.fact _ f) => varsOf f.args
          | some (.prod x y z) => varsOf [x, y, z]
          | none => [])
        let mut taken : HashSet Nat := {}
        let mut more := true
        while more do
          more := false
          for (z, k) in zeroes do
            if !taken.contains k && (lead z).1.all seen.contains then
              taken := taken.insert k; seen := seen.insertMany (varsOf [z]); more := true
        fetch := (zeroes.toList.map (·.2)).filter taken.contains
      let looks := (t.s.looks.zipIdx.filter fun e => lastLook.getD e.1.2 0 > i).map (·.2)
      let move : Move := ⟨put.reverse, fetch ++ wanted.map (slot.getD · 0), clear, looks⟩
      let some (t', a) := t.move c.m aside move | throw s!"move {i} fails"
      (t, aside) := (t', a)
      ids := .empty; held := []
      for x in wanted do
        match a.get (slot.getD x 0) with
        | some (.fact k _) => ids := ids.set k (x :: (ids.get k).getD [])
        | _ => held := x :: held
      out := out.push { (default : Piece) with move, start := t, aside }
    let some a := cmd | continue
    let some t' := t.cmd (c.ext rules.toList) false a | throw s!"command {i} of {n} fails: {(repr a).pretty.take 300}"
    t := t'
    cmds := a :: cmds
  return {
    pieces := close out cmds t, at' := places (fun k => (ids.get k).getD []) post pre, h := h,
    log := s!"{macros.size} rules about steps", more := rules.toList, macros := macros }

def record (c : Cfg) (start : St) (sc : Script) (first last : List Act) (env : List Terms) (fs : List FStep) (atEnd : List Nat)
    (post : List Pat) (finish : Finish) (size : Nat) : Except String Result := do
  let r₀ := (Rec.sync { s := start, fresh := start.alg.N } start (1 :: 2 :: post.map (·.rep))).1
  let some r₁ := search c sc first last env fs r₀ | throw "the search fails"
  let moved := (hoist c { r₀ with count := r₁.count } r₁).filter fun r => (finish r).isSome
  let (r, log) ← lighten c r₀ (moved.getD r₁) atEnd finish size
  let cut := pieces c r₀ r (atEnd.map fun b => [([K * b], 1)]) post finish
  let x ← tryCatch (cut true) fun _ => cut false
  return { x with log := (if moved.isNone then "nothing moved; " else "") ++ log ++ "; " ++ x.log }

def job (j : Job) (c : Cfg) (sc : Script) (fs : List FStep) (res : List Arith.Net.Lin) (size : Nat) : Except String Result :=
  record c (j.start c).s sc j.first j.last (outP 0 j.nIn) fs (res.flatMap (·.terms.map (·.1)))
    ({ rep := j.rep } :: j.init) (fun r =>
      (((r.s.bucket j.rep).zip (r.idsOf j.rep)).find? fun e => e.1.bits.isEmpty && r.s.alg.sames c.m e.1.args (res.map (linP c.m))).map
        fun e => ([.inl e.2], [e.2], [])) size

def spec (sp : Spec) (c : Cfg) (sc : Script) (first last : List Act) (fs : List FStep) (res : List Arith.Net.Lin)
    (size : Nat) : Except String Result :=
  let c := { c with name := false }
  let env := outP 0 sp.nArg ++ fresh 1 sp.nG
  record c (sp.start c).s sc first last env fs (List.range sp.nArg ++ res.flatMap (·.terms.map (·.1)))
    (sp.post ++ sp.pre) (fun r =>
      let pts : List PLin := (List.range (sp.nPt + sp.looks.length)).map fun i => [(1, i)]
      let env := env ++ res.map (linP c.m)
      let h := ((matchAll c.m r.s true sp.post ⟨pad (env.length + sp.nH) (env.map fun t => some (r.s.alg.reduce c.m t)),
        pts.map some, []⟩).vars.drop env.length).map (·.getD [])
      if !r.s.steps.isEmpty then none else
      (premises c.m r r.s true [] pts (env ++ h) sp.post).map fun x => (x.1, x.2, h)) size

end NistP.Link.Record
