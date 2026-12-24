import NistP.Small.Check.Chain
import NistP.Small.Check.Shim
import NistP.Small.Check.Over
/-! # The search for the acts of Check/Chain.lean (nothing here is trusted or part of a statement) -/
namespace NistP.Small.Plot
open NistP.SmallBase NistP.SmallBase.Trace Isa
open Isa.Sym (Trie)

/-- Results among the nodes, and what they are: kind with its arguments -/
structure Claim where
  kind : Kind
  args : List Node
  res : List Node

/-- What the search is to look for -/
structure Hunt where
  D : Dump
  z : Text.Aids
  seam : Nat
  pub : Nat → Nat
  size : Option (Nat → Nat)
  runs : Nat → Option Nat := fun _ => none
  fetch : Option (Nat × (Nat → Nat → Nat)) := none      -- where the public tables begin; the table lookup among k entries by the digit at a bit
  seed : Option Nat := none      -- where a seed lies among the inputs, if not among the strings
  far : List (Nat × Nat) := []      -- further strings among the inputs: first word, bytes
  check : Option Nat := none      -- the complement of what it gives is a result of failed
  room : Option (Nat × List Nat) := none      -- as roomAids; apartFn stands before them
  others : (Nat → Option Nat) → Array (Nat × Stmt) → Array Claim := fun _ _ => #[]      -- further results, given runs

def runOf (D : Dump) (i : Nat) : Run := if i < 100 then D.run i else digestRun D (i - 100)
def nodes' (i k : Nat) : List Node := (List.range' i k).map .n

def claims (h : Hunt) (nIn : Nat) (body : Array (Nat × Stmt)) : Array Claim := Id.run do
  let (D, z) := (h.D, h.z)
  let (L, cols) := (D.form.limbs, (D.comb 0).shape.columns)
  let mut out : Array Claim := #[]
  let mut numbers : Std.HashMap Nat (Option (List Node)) := {}      -- by the first word: 32 bytes, or none
  if let some size := h.size then
    let string (j : Nat) : Option (Nat × Nat) := if j < 63 then some (j / 9 * 9, size (j / 9)) else h.far.find? fun e => e.1 ≤ j && j < e.1 + 9      -- first word, bytes
    let mut found : Std.HashMap (Nat × Nat) (Array Node) := {}
    for (i, s) in body do
      if let .cat l@(⟨.n j, lo, 8⟩ :: _) := s then if let some (a, n) := string j then
        if l.all (fun | ⟨.n k, _, 8⟩ => string k == some (a, n) | _ => false) then
          let w := (n - 1 - (8 * (j - a) + lo / 8)) / 8
          if l.length == min 8 (n - 8 * w) && (l.length > 1 || lo == 0 && j == a) then
            found := found.insert (a, n) ((found.getD (a, n) (.replicate 9 (.c 0))).set! w (.n i))
    for ((a, n), w) in found.toList do
      if (w.filter (· != .c 0)).size == (n + 7) / 8 then
        out := out.push ⟨.load ((List.range n).map fun j => (j / 8, 8 * (j % 8))), nodes' a 9, w.toList⟩
        if let .n i := w[0]! then if n == 32 then numbers := numbers.insert i (some w.toList)
  if let some s := h.seed then
    let w := body.foldl (fun (w : Array Node) x => match x.2 with
      | .cat (⟨.n j, 56, 8⟩ :: _) => if s ≤ j && j < s + 4 then w.set! (s + 3 - j) (.n x.1) else w
      | _ => w) (.replicate 9 (.c 0))
    if let .n i := w[0]! then out := out.push ⟨.load ((List.range 32).map fun j => (j / 8, 8 * (j % 8))), nodes' s 4, w.toList⟩; numbers := numbers.insert i (some w.toList)
  let mut failed : Std.HashMap Nat Node := {}
  let mut index : Std.HashMap Nat (Nat × Nat) := {}
  let mut picked : Std.HashMap (Nat × Nat) (Array Node) := {}
  let mut checks : Std.HashSet Nat := {}
  let mut tables : Std.HashSet Nat := {}
  let mut words : Std.HashSet Nat := {}
  let mut marked : Std.HashSet Nat := {}
  let mut (comb, digits, laid) := (0, 0, false)
  for (i, s) in body do
    if let .cat [⟨.n w, lo, _⟩] := s then index := index.insert i (w, lo)
    if let (.sel (.n x) l@(.n e :: _), some (first, fetch)) := (s, h.fetch) then if let some (w, lo) := index[x]? then
      let j := (e - first) % (2 * L)
      let r := (picked.getD (x, e - j) (.replicate (2 * L) (.c 0))).set! j (.n i)
      picked := picked.insert (x, e - j) r
      if !r.contains (.c 0) then out := out.push ⟨.call (fetch l.length (lo - 1)) none, nodes' (e - j) (2 * L * l.length) ++ [Isa.Atom.n w], r.toList⟩
    match s with
    | .op .xor (.n a) (.c c) _ => if c == -1 && (checks.contains a || words.contains a) then failed := failed.insert i (.n a)
    | .cat [⟨.n 63, 0, 8⟩] => out := out.push ⟨.call z.byte none, [.n 63], [.n i]⟩
    | .cat [⟨.n r, 0, 1⟩] => if let some a := failed[r]? then out := out.push ⟨.call z.status none, [a], [.n i]⟩
    | .app f l k =>
      if k == 1 then words := words.insert i
      if let (.n e :: _, some (.n x), some (first, fetch)) := (l, l.getLast?, h.fetch) then if let some (w, lo) := index[x]? then if first ≤ e && e < nIn && l.length == L + 1 then      -- the sign of the one entry of a table
        out := out.push ⟨.call (fetch 1 lo) none, nodes' (e - L) (2 * L) ++ [Isa.Atom.n w], nodes' (e - L) (2 * L)⟩
      if let [a] := l then if f == z.failed then failed := failed.insert i a
      if h.check == some f then checks := checks.insert i
      if f == z.load && k == 9 then numbers := numbers.insert i none
      if f == z.load + 32 && k == 9 then numbers := numbers.insert i (some (nodes' i 9))
      if let .n j :: _ := l then if f == z.scan && nIn ≤ j && !tables.contains j then
        tables := tables.insert j; out := out.push ⟨.call z.table none, l.take z.words, l.take z.words⟩
      let r := (h.runs f).map (runOf D)
      let a := (l.take ((r.map (·.nArg)).getD 100)).toArray
      if !numbers.isEmpty then for j in [0:a.size - 8] do
        if let (.n w, .c 1) := (a[j]!, a[j + 4]!) then if !marked.contains w then if let some v := numbers[w]? then
          marked := marked.insert w
          let res := (a.extract j (j + 9)).toList
          out := out.push (match v with
            | some v => ⟨.call z.mark none, v, res⟩
            | none => ⟨.const [0, 0, 0, 0, 1, 0, 0, 0, 0], [], res⟩)
      if let (some j, some r) := (h.runs f, r) then
        if (j == 1 && !D.has 3 || j == 6 || j == 14 || j == 20 || j == 25) && !laid then
          laid := true
          out := out.push ⟨.call (h.seam + 3) none, nodes' comb (L * Seam.elements D), (a.extract r.tableAt r.in0At).toList⟩
        for (half, q, key, m, at') in Seam.taken D j do
          let e := Seam.read D m
          out := out.push ⟨.call (h.seam + 4 + 15 * (Seam.logs D).idxOf e.log2 + 3 + 8 * half + q % 4) none,
            nodes' (h.pub key + (D.comb 0).at'.getD m 0) (2 * L * e) ++ [Isa.Atom.n (digits + q / 4)], (a.extract at' (at' + L)).toList⟩
        if j == 10 || j == 17 || j == 23 then comb := i; laid := false
        if j == 4 || j == 11 || j == 13 || j == 24 then digits := i
    | _ => pure ()
  return out

/-- Tables that runs fill and pick reads -/
def roomClaims (h : Hunt) (nIn : Nat) (body : Array (Nat × Stmt)) : Array Claim := Id.run do
  let some (b, gs) := h.room | return #[]
  let L := h.D.form.limbs
  let mut limb : Std.HashMap Nat (Nat × Nat × List Node) := {}      -- half, limb, and the element as the run gave it
  let mut index : Std.HashMap Nat (Nat × Nat) := {}
  let mut picked : Std.HashMap Nat (Nat × Array Node) := {}
  let mut made : Std.HashMap Nat Stmt := {}
  let mut tables : Std.HashSet Nat := {}
  let mut numbers : Std.HashMap Nat (List Node) := {}
  let mut (pair, last, ors) : List Node × Nat × Nat := ([], 0, 0)
  let mut out := #[]
  for (i, s) in body do
    if let .op .xor (.n a) (.n c) _ := s then if let (some u, some v) := (numbers[a]?, numbers[c]?) then pair := (if pair.length == 18 then pair else []) ++ u ++ v; last := i
    if let .op .or (.n a) (.n c) _ := s then if pair.length == 36 && max a c ≥ last then
      last := i; ors := ors + 1
      if ors == 17 then out := out.push ⟨.call (b - 1) none, pair, [.n i]⟩; pair := []; ors := 0
    if s.width == 1 then made := made.insert i s
    match s with
    | .cat [⟨.n w, lo, _⟩] => index := index.insert i (w, lo)
    | .sel (.n x) l@(.n e :: _) =>
      if !limb.contains e then      -- canon is written out: the element is found below, and limbs come in order
        for a in l do
          let .n k := a | continue
          let mut c := a
          for _ in [0:1000] do
            let .n y := c | break
            if let some (half, _, v) := limb[y]? then limb := limb.insert k (half, ((picked.getD x (0, #[])).1) % L, v); break
            c := ((made[y]?.map (·.atoms)).getD []).find? (· matches .n _) |>.getD (.c 0)
      if let some (half, j, _) := limb[e]? then
        let (n, t) := picked.getD x (0, .replicate (2 * L * l.length) (.c 0))
        let t := l.zipIdx.foldl (fun t y => t.set! (2 * L * y.2 + half * L + j) y.1) t
        picked := picked.insert x (n + 1, t)
        if let (true, .n first) := (n + 1 == 2 * L, t[0]!) then if !tables.contains first then
          tables := tables.insert first
          out := out.push ⟨.call (b + 16 * gs.idxOf l.length.log2) none, (List.range (2 * l.length)).flatMap fun r => match t[L * r]! with | .n k => (limb.getD k default).2.2 | _ => [], t.toList⟩
    | .app f l k =>
      if k == 10 then numbers := numbers.insert i (nodes' i 9)
      if let (.n e :: _, true) := (l, k == L) then
        for j in [0:L] do made := made.insert (i + j) s
        if let (true, some (half, _, a)) := (f == h.seam, limb[e]?) then for j in [0:L] do limb := limb.insert (i + j) (half, j, a)
      if let some j := h.runs f then
        let a := l.toArray
        for g in h.D.givenOf j do
          let .elem _ pos _ := g | continue
          let mut todo := [a[pos.head!]!]
          for _ in [0:40] do
            let cur :: rest := todo | break
            todo := rest
            let .n c := cur | continue
            match made[c]? with
            | some (.sel (.n x) r@(.n e :: _)) =>
              if let (some (half, _), some (_, t), some (w, lo)) := (limb[e]?, picked[x]?, index[x]?) then
                out := out.push ⟨.call (b + 16 * gs.idxOf r.length.log2 + 4 + 8 * half + lo / 16) none, t.toList ++ [.n w], pos.map (a[·]!)⟩
              break
            | some t => todo := todo ++ t.atoms.take 3
            | none => pure ()
        for a in h.D.wantOf j do if let .data 0 pos@(p :: _ :: _) := a then numbers := numbers.insert (i + p - 1) (pos.map fun p => .n (i + p - 1))
        let els := (h.D.wantOf j).filterMap fun | .elem _ pos => some pos | _ => none
        for (pos, r) in els.zipIdx do
          let e := pos.map fun p => Isa.Atom.n (i + p - 1)
          for (p, q) in pos.zipIdx do limb := limb.insert (i + p - 1) ((r + 1) % 2, q, e)
    | _ => pure ()
  return out

def rename (m : Node → Node) : Stmt → Stmt
  | .op o a b c => .op o (m a) (m b) (m c)
  | .cat l => .cat (l.map fun x => { x with src := m x.src })
  | .sel x l => .sel (m x) (l.map m)
  | .app f l k => .app f (l.map m) k
  | .assert a => .assert (m a)

def ropeOf (l : Array Node) : Rope :=
  let starts := (List.range l.size).filter fun p => p == 0 || shifted 1 l[p - 1]! != l[p]!
  let s := starts.toArray
  let rec go : Nat → Nat → Nat → Rope
    | 0, lo, _ => .leaf s[lo]! l[s[lo]!]!
    | f + 1, lo, hi => if hi ≤ lo + 1 then .leaf s[lo]! l[s[lo]!]! else let m := (lo + hi) / 2; .split s[m]! (go f lo m) (go f m hi)
  if l.isEmpty then .leaf 0 (.c 0) else go 64 0 s.size

/-- The statements from the arguments to the results: the law, the way back, the place in body after which it is found, and the distances.
owner gives the place of the statement that makes a node. -/
def lawOf (body : Array (Nat × Stmt)) (owner : Nat → Option Nat) (c : Claim) (inline : Bool) : Option (Law × Back × Nat × List Nat) := Id.run do
  let mut place : Std.HashMap Nat Nat := {}
  for (a, p) in c.args.zipIdx do if let .n i := a then place := place.insertIfNew i p
  let mut cone : Std.HashSet Nat := {}
  let mut todo := c.res.toArray
  for _ in [0:10000000] do
    let some a := todo.back? | break
    todo := todo.pop
    let .n i := a | continue
    if place.contains i then continue
    let some o := owner i | return none
    if cone.contains o then continue
    cone := cone.insert o
    todo := todo ++ body[o]!.2.atoms.toArray
  let order := cone.toArray.qsort (· < ·)
  let n := c.args.length
  let mut rest := c.args.toArray
  let mut top := n
  for o in order do
    let (i, s) := body[o]!
    for q in [0:s.width] do place := place.insert (i + q) (top + q); rest := rest.push (.n (i + q))
    top := top + s.width
  let m : Node → Node := fun | .n i => .n (place.getD i 0) | a => a
  let key := (c.args.filterMap fun | .n i => owner i | _ => none).foldl max (order.back?.getD 0)
  let (ds, _) := order.foldr (fun o (x : Array Nat × Nat) => (x.1.push (x.2 - (o + 1)), o)) (#[], key + 1)
  let kind := match c.kind with
    | .call f _ => if inline then .call f (some (c.args.map m)) else c.kind
    | k => k
  return some (⟨n, top, (order.toList.map fun o => rename m body[o]!.2).reverse, c.res.map m, kind⟩, ropeOf rest, key, ds.toList)

def sigOf (look : Trace.Atom → Option Nat) (back : Nat → Option Trace.Atom) : Sig (Option Poly) (Option DT) :=
  { ({} : Atoms).sig with
    mul := fun a b => do Poly.mul look (← a) (← b)
    cast := fun d => do castOf look back (← d)
    get := fun a => do getOf look (← a) }
def found (look : Trace.Atom → Option Nat) (back : Nat → Option Trace.Atom) (K : Consts) (i : Nat) (l : List (Nat × Value)) : Option Known :=
  let S : Sig (Option Poly) (Option DT × Option (Option Poly)) := { Expect.lift (sigOf look back) with inp := fun h => match l.lookup h with
      | some (.inl q) => (getOf look q, some (some q))
      | some (.inr d) => (some d, none)
      | none => (none, none) }
  match treeOf K i S with
  | .ret n v => ((needsOf n).bind (bitsOf look · 0)).map (⟨i, l, ·, v⟩)
  | _ => none

/-- Conditions of an expected tree get numbers. -/
def number (look : Trace.Atom → Option Nat) {α : Type} (t : RTree (Option DT × α)) : BT := BT.of look t

deriving instance Hashable for Isa.Atom
deriving instance Hashable for Slice
deriving instance Hashable for Op
deriving instance Hashable for Stmt
deriving instance BEq, Hashable for Kind
deriving instance BEq, Hashable for Law
deriving instance BEq for Mode
deriving instance Inhabited for Net, St, Ctx

/-- The tree of the ways -/
def fanOf (ws : List Way) : Nat → List Bool → Fan × Rev
  | 0, _ => default
  | n + 1, π => match ws.findIdx? (·.π == π) with
    | some k => (.leaf k, ws[k]!.rev)
    | none =>
      let (a, b) := (fanOf ws n (π ++ [true]), fanOf ws n (π ++ [false]))
      let m := ((a.2.reverse.zip b.2.reverse).takeWhile fun x => x.1.1 == x.2.1 && x.1.2.same x.2.2).length
      (.fork (a.2.length - m) (b.2.length - m) a.1 b.1, a.2)
/-- The paths below π that the executor completes -/
def treeOf (through : List Bool → Bool) : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | n + 1, π => if through π then [π] else treeOf through n (π ++ [true]) ++ treeOf through n (π ++ [false])
def fan (ws : List Way) : Fan := (fanOf ws 40 []).1
def outsRope (ws : List Way) : Rope × Nat := let l := (ws.headD default).outs; (ropeOf l.toArray, l.length)

/-! ## The plan -/

/-- What has been found so far -/
structure Stock where
  atoms : Atoms := {}
  laws : Array Law := #[]
  lawAt : Std.HashMap Law Nat := {}
  more : Array Law := #[]
  known : Array Known := #[]
  knownAt : Std.HashMap UInt64 (List Nat) := {}
  deriving Inhabited

def keyOf (i : Nat) (l : List (Nat × Value)) : UInt64 := l.foldl (fun h x => mixHash (mixHash h (hash x.1)) (match x.2 with | .inl q => hash q | .inr d => hash d.key)) (hash i)
def Stock.of (A : Atoms) (laws : List Law) (known : List Known) : Stock :=
  ⟨A, laws.toArray, .ofList laws.zipIdx, #[], known.toArray, known.zipIdx.foldl (fun m x => m.alter (keyOf x.1.i x.1.l) fun o => some (x.2 :: o.getD [])) {}⟩

structure Path where
  body : Array (Nat × Stmt)
  tails : Array Rev          -- the statements up to each place
  owner : Array Nat          -- for each node from the first statement on
  deriving Inhabited

def Path.of (r : Rev) : Path :=
  let tails := (Ctx.tails r r.length []).toArray
  let body := r.reverse.toArray
  ⟨body, tails, body.zipIdx.foldl (fun a x => a ++ Array.replicate x.1.2.width x.2) #[]⟩
def Path.own (p : Path) (n i : Nat) : Option Nat := if i < n then none else p.owner[i - n]?

/-- The statements up to place last of path p, from the state after piece prev -/
structure Piece where
  prev : Option Nat
  ctx : Nat
  p : Nat
  last : Nat
  m : Nat
  acts : List (Nat × Act)
  st : St
  deriving Inhabited

structure Goal extends Aim where
  p : Nat

structure Plan where
  starts : Array St
  pieces : Array Piece
  ends : Array (Nat × Option Nat)            -- for each goal the context and the last piece

end NistP.Small.Plot
