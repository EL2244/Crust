import Proof.Lanes.Step
import Proof.Lanes.FindSmall
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeSet
/-! # The search for the commands of the first pass (not trusted) -/
namespace PQ.Lanes
open Isa Std

partial def pathOf (n : Nat) : Path := if n ≤ 1 then .here else if n % 2 == 0 then .left (pathOf (n / 2)) else .right (pathOf (n / 2))
def Path.num : Path → Nat
  | .here => 1
  | .left p => 2 * p.num
  | .right p => 2 * p.num + 1
/-- During the search, each node has its own place. -/
def place (id : Nat) : Path := pathOf (id + 2)
def atomPlace : Atom → Path
  | .n i => place i
  | _ => .here

def Subst.map (g : Path → Path) (u : Subst) : Subst := { u with p := g u.p }

def Ref.map (g : Path → Path) (r : Ref) : Ref := { r with p := g r.p }
def Ext.map (g : Path → Path) : Ext → Ext
  | .apply j f ls st b => .apply j f (ls.map fun | .field r => .field (r.map g) | l => l) (st.map fun x => (x.1.map g, x.2)) b
  | .test j ls st a b => .test j (ls.map fun | .field r => .field (r.map g) | l => l) (st.map fun x => (x.1.map g, x.2)) a b
  | .zero r => .zero (r.map g)
  | .spread r => .spread (r.map g)
  | .one p a b => .one (g p) a b
def Ext.places : Ext → List Path
  | .apply _ _ ls st _ | .test _ ls st .. => (ls.filterMap fun | .field r => some r.p | _ => none) ++ st.map (·.1.p)
  | .zero r | .spread r => [r.p]
  | .one p .. => [p]

def Cmd.map (g : Path → Path) : Cmd → Cmd
  | .op a b c d m => .op (g a) (g b) (g c) (g d) m
  | .many ps d m => .many (ps.map g) (g d) m
  | .input i d => .input i (g d)
  | .anchor p a b c => .anchor (g p) a b c
  | .emit p a b c d => .emit (g p) a b c d
  | .zeroLow p a b us => .zeroLow (g p) a b (us.map (·.map g))
  | .sameLow p a b q c us => .sameLow (g p) a b (g q) c (us.map (·.map g))
  | .twist p a b c d e f q h i j k us => .twist (g p) a b c d e f (g q) h i j k (us.map (·.map g))
  | .emitLow p a b c => .emitLow (g p) a b c
  | .forget p a b => .forget (g p) a b
  | .copy p a q b c => .copy (g p) a (g q) b c
  | .keyLow p a b c d e us => .keyLow (g p) a b c d e (us.map (·.map g))
  | .assume p a b c => .assume (g p) a b c
  | .carve p a b c d => .carve (g p) a b c d
  | .track a b c d t => .track (g a) (g b) (g c) (g d) t
  | .ext c => .ext (c.map g)
  | c => c

/-- The places that a command uses, and the one that it fills. -/
def Cmd.places : Cmd → List Path × Option Path
  | .op a b c d _ | .track a b c d _ => ([a, b, c], some d)
  | .ext c => (c.places, none)
  | .many ps d _ => (ps, some d)
  | .input _ d => ([], some d)
  | .anchor p .. | .emit p .. | .emitLow p .. | .assume p .. | .carve p .. => ([p], none)
  | .forget p .. => ([p], none)
  | .copy p _ q _ _ => ([p, q], none)
  | .zeroLow p _ _ us | .keyLow p _ _ _ _ _ us => (p :: us.map (·.p), none)
  | .sameLow p _ _ q _ us => (p :: q :: us.map (·.p), none)
  | .twist p _ _ _ _ _ _ q _ _ _ _ us => (p :: q :: us.map (·.p), none)
  | _ => ([], none)

def Cmd.reads : Cmd → Bool
  | .op .. | .many .. | .skip | .track .. => true
  | _ => false

def Ts.toList : Ts → List (Int × Nat)
  | .nil => []
  | .cons c k _ _ r => (c, k) :: r.toList

def fieldKey (f : Field) : Nat := key f.word f.lo f.len f.signed

/-- The exact definitions of variables over the anchors of inputs. -/
def targets (C : Claim) : HashSet (List (Int × Nat)) := Id.run do
  let mut of : HashMap Nat (List (Int × Nat)) := {}
  for p in C.pre do
    if let .is f v := p then of := of.insert v [(1, fieldKey f)]
  let mut res := {}
  let mut v := C.free
  for l in C.lines do
    if let .lin a true _ := l then
      if a.terms.all (of.contains ·.2) then
        let ts := a.terms.foldl (fun (t : Ts) x => of[x.2]!.foldl (fun t y => t.add (.cons (x.1 * y.1) y.2 0 0 .nil)) t) .nil
        of := of.insert v ts.toList
        res := res.insert ts.toList |>.insert (ts.scale (-1)).toList
    v := v + 1
  return res

structure Options where
  terms : Nat := 3         -- sums of so many anchors become anchors
  chunk : Nat := 8         -- pieces of the body in one evaluation
  factors : Bool := false  -- any sum that is multiplied becomes an anchor, not only sums of products
  parts : Bool := true     -- so do fields that are read in parts
  few : Bool := true       -- and a few bits that are known modulo their width
  narrow : Bool := true    -- lemmas are also tried on the bits of a node that are read
  scalar : Bool := false   -- forms that the claim names become anchors wherever they arise
  once : Bool := false     -- no other strategy is tried

structure Search where
  S : State
  cmds : Array Cmd := #[]
  meant : HashSet Nat := {}
  seen : HashSet Nat := {}
  named : HashMap (Int × List (Int × Nat)) Nat := {}   -- the nodes whose forms have become anchors
  prods : HashSet Nat := {}   -- products and their sums
  residues : HashMap (Nat × Nat × Int × List (Int × Nat)) (Nat × List Subst) := {}
  kn : Known := {}
  told : List Found := []
  flat : HashMap Nat Ts := {}   -- anchors that are sums of inputs
  deriving Inhabited

abbrev M := StateT Search (Except String)

def issue (G : Given) (c : Cmd) : M Unit := do
  let st ← get
  match c.run G st.S with
  | some S => set { st with S, cmds := st.cmds.push c }
  | none => throw s!"command refused at node {st.S.next}: {repr c}"

def entOf (id : Nat) : M Ent := return (place id).get id (← get).S.slots

def isPow2 (c : Int) : Bool := c > 0 && c.toNat &&& (c.toNat - 1) == 0

/-- Replaces anchors that wrap a node by the node's form, where that is the same modulo `2^j`. -/
partial def unwrap (t : Slots) (nIn j : Nat) (v : Val) (us : List Subst) (fuel : Nat) : Val × List Subst :=
  if fuel == 0 then (v, us) else
  let cand := v.ts.toList.findSome? fun (c, k) =>
    let (id, lo, w, sg) := (k / 16384, k / 256 % 64, k / 2 % 128, k % 2 == 1)
    if id < nIn || !even c v.s || even c (v.s + j) then none else
    let u : Subst := ⟨place id, id, lo, w, sg, c / p2 v.s⟩
    match (place id).get id t, u.val t j with
    | .inp .., _ => none
    | e, some x => if (e.slice lo w false).v.ts.toList.any (fun y => y.2 / 16384 == id && (lo != 0 || y.2 / 2 % 128 ≤ w)) then none else some (u, x)
    | _, none => none
  match cand with
  | some (u, x) => unwrap t nIn j (v.add x) (us ++ [u]) (fuel - 1)
  | none => (v, us)

def tryAlias (G : Given) (id j : Nat) : M Bool := do
  let e ← entOf id
  let .num own .. := e | return false
  if own != id then return false
  let s := e.word
  if s.k < j || s.top ≤ j || s.v.lo / p2 j == s.v.hi / p2 j || s.v.isMask then return false
  let (v, us) := unwrap (← get).S.slots G.nIn j s.v [] 40
  let t := v.s + j
  let r := (j, v.s, v.c % p2 t, (v.ts.centre t).toList)
  if r.2.2.1 == 0 && r.2.2.2.isEmpty then
    if (s.v.split j).isNone then issue G (.zeroLow (place id) id j us)
    return true
  if (s.v.split j).isSome then return false
  let attempt (c : Cmd) : M Bool := do
    if (c.run G (← get).S).isSome then issue G c; return true else return false
  -- a power of two times one anchor, or times a form that has been truncated
  let cs := r.2.2.1 :: r.2.2.2.map (·.1 % p2 t)
  let a := (List.range j).reverse.find? (fun a => cs.all (even · (v.s + a))) |>.getD 0
  if let (0, [(c, k)]) := (r.2.2.1, r.2.2.2) then
    if c % p2 t == p2 (v.s + a) && j - a ≤ k / 2 % 128 && k / 16384 != id then
      let (i, lo) := (k / 16384, k / 256 % 64)
      if ← attempt (.keyLow (place id) id j i lo (j - a) (us ++ [⟨place i, i, lo, j - a, false, -p2 a⟩])) then return true
      if ← attempt (.keyLow (place id) id j i lo (j - a) us) then return true
  if a > 0 && v.s == 0 then
    let w : Ts := (v.ts.high a).centre (j - a)
    if let some (id', us') := (← get).residues[(j - a, 0, v.c / p2 a % p2 (j - a), w.toList)]? then
      if ← attempt (.keyLow (place id) id j id' 0 (j - a)
        (us ++ ⟨place id', id', 0, j - a, false, -p2 a⟩ :: us'.map fun u => { u with c := -p2 a * u.c })) then return true
  match (← get).residues[r]? with
  | some (id', us') =>
    attempt (.sameLow (place id) id j (place id') id' (us ++ us'.map fun u => { u with c := -u.c }))
  | none => modify fun st => { st with residues := st.residues.insert r (id, us) }; return false

/-- Records the low bits of a node that has been shifted left, which may occur again. -/
def noteLow (G : Given) (id j : Nat) : M Unit := do
  let .num own s .. ← entOf id | return
  if own != id || s.k < j then return
  let (v, us) := unwrap (← get).S.slots G.nIn j s.v [] 40
  let t := v.s + j
  modify fun st => { st with residues := st.residues.insertIfNew (j, v.s, v.c % p2 t, (v.ts.centre t).toList) (id, us) }

/-- The terms divided by the largest power of two that divides them, and that power. -/
def odd (l : List (Int × Nat)) : List (Int × Nat) × Int :=
  let g := l.foldl (fun g t => g ||| t.1.natAbs) 0
  let p : Int := if g == 0 then 1 else Int.ofNat (((g ^^^ (g - 1)) + 1) / 2)
  (l.map fun t => (t.1 / p, t.2), p)

def meant (q : Nat) (st : Search) (v : Val) : Bool := v.ts.toList.all fun t => t.1 % q == 0 || st.meant.contains t.2

/-- Whether the value of a new node should become an anchor, and of which field. -/
def wantAnchor (C : Claim) (o : Options) (nIn : Nat) (tg : HashSet (List (Int × Nat))) (st : Search) (id : Nat) (e : Ent)
    (factor : Bool) (narrow : Option Nat) :
    Option (Nat × Bool) :=
  let s := e.word
  let len := min s.k 64
  let l := s.v.ts.toList
  -- a field that is read in parts
  let part := narrow.bind fun w =>
    let v := (e.field id 0 w false).tight
    if w < len && !s.v.fitsU w && !s.v.isMask && !v.ts.toList.any (·.2 / 16384 == id) && meant C.q st v then some (w, false) else none
  if part.isSome then part else
  if len == 0 || l.length < 2 || l.all (·.1 % C.q == 0) then none else
  let try1 (sg : Bool) :=
    let v := (e.field id 0 len sg).tight
    let l := v.ts.toList
    if l.any (·.2 / 16384 == id) || !meant C.q st v || l.all (·.1 % C.q == 0) then none else
    if v.s == 0 && (tg.contains l || l.length ≥ 30 && tg.contains (odd l).1) then some (len, sg) else
    -- a sum that has been made a multiple of a power of two waits for its division
    if v.s == 0 && l.any (!st.meant.contains ·.2) && [16, 32].any (fun j => j < len &&
      let u := (unwrap st.S.slots nIn j v [] 40).1; (u.ts.low (u.s + j)).isNil && even u.c (u.s + j)) then none else
    if l.all (·.2 / 16384 < nIn) && l.length < 200 then none else
    if l.all (fun t => t.2 / 16384 ≥ nIn && t.2 / 2 % 128 == 1) then none else   -- flags are counted
    if v.s == 0 && l.all (isPow2 ·.1) && l.any (·.1 ≥ 8) then none else
    if l.length ≥ o.terms || ((v.s > 0 || factor && (o.factors || l.all (st.prods.contains ·.2))) && l.length ≥ 2) then some (len, sg) else none
  try1 true <|> try1 false

def Fact.words : Fact → List Nat
  | .range f .. | .is f _ | .cong f _ | .zero f _ | .within f _ | .wraps f .. => [f.word]
  | .twist f _ _ g => [f.word, g.word]
  | .same fs _ => fs.map (·.2.word)

/-- The nodes on which a claimed result or an assumption depends. -/
def liveNodes (C : Claim) (f : Fn) : Array Bool := Id.run do
  let n := f.nIn + (f.body.map (·.width)).sum
  let mut live := Array.replicate n false
  let outs := f.outs.toArray
  for p in C.post do for w in p.words do if let some (.n i) := outs[w]? then live := live.set! i true
  let mut i := n
  for s in f.body.reverse do
    i := i - s.width
    if s.width == 0 || live[i]! then
      for a in s.atoms do if let .n j := a then live := live.set! j true
  return live

/-- The nodes that are operands of arithmetic, directly or through one field. -/
def computed (f : Fn) (live : Array Bool) : HashSet Nat := Id.run do
  let mut m : HashSet Nat := {}
  let mut i := live.size
  for s in f.body.reverse do
    i := i - s.width
    if s.width == 0 || live[i]! then
      match s with
      | .cat [⟨.n n, _, _⟩] => if m.contains i then m := m.insert n
      | .cat _ | .op .or .. | .op .xor .. | .op (.tern _) .. => pure ()
      | s => for a in s.atoms do if let .n n := a then m := m.insert n
  return m

/-- The bit positions at which nodes are cut. -/
def cutsOf (f : Fn) (live : Array Bool) : HashMap Nat (List Nat) := Id.run do
  let mut m : HashMap Nat (List Nat) := {}
  let mut i := f.nIn
  let add (m : HashMap Nat (List Nat)) (n j : Nat) := let l := m.getD n []; if l.contains j then m else m.insert n (j :: l)
  for s in f.body do
    if s.width == 0 || live[i]! then
      match s with
      | .cat [⟨.c 0, _, a⟩, ⟨.n n, 0, b⟩] => if a + b == 16 || a + b == 32 then m := add m n b   -- a product by a power of two
      | .cat l => for x in l do if let .n n := x.src then if x.lo > 0 then m := add m n x.lo
      | .op .sar (.n n) (.c j) _ => m := add m n j.toNat
      | _ => pure ()
    i := i + s.width
  return m

/-- How many low bits of each node affect the results. -/
def needs (f : Fn) (live : Array Bool) : HashMap Nat Nat := Id.run do
  let mut m : HashMap Nat Nat := {}
  let use (m : HashMap Nat Nat) (a : Atom) (w : Nat) := match a with | .n i => m.insert i (max w (m.getD i 0)) | _ => m
  for a in f.outs do m := use m a 64
  let mut i := live.size
  for s in f.body.reverse do
    i := i - s.width
    if s.width == 1 && !live[i]! then continue
    match s with
    | .cat l => for x in l do m := use m x.src (x.lo + x.len)
    | .op (.sext w) a .. => m := use m a w
    | .op .add a b _ | .op .sub a b _ | .op .mul a b _ | .op .and a b _ | .op .or a b _ | .op .xor a b _ => let w := m.getD i 64; m := use (use m a w) b w
    | s => for a in s.atoms do m := use m a 64
  return m

/-- The nodes that are multiplied. -/
def factorsOf (f : Fn) : HashSet Nat := Id.run do
  let mut m : HashSet Nat := {}
  let mut i := f.nIn + (f.body.map (·.width)).sum
  for s in f.body.reverse do
    i := i - s.width
    match s with
    | .op .mul a b _ | .op .mul32s a b _ | .op .mul32u a b _ => for x in [a, b] do if let .n j := x then m := m.insert j
    | .op (.sext _) (.n j) .. | .cat [⟨.n j, 0, _⟩] => if m.contains i then m := m.insert j
    | _ => pure ()
  return m

def outFields : Fact → List (Field × Bool)
  | .range f .. | .is f _ | .cong f _ => [(f, false)]
  | .same fs _ => fs.map (·.2, false)
  | .wraps f .. => [(f, true)]
  | _ => []

def view (C : Claim) (G : Given) (st : Search) : View := ⟨st.S.slots, place, G.nIn, C.q, st.meant.contains⟩

def mean (k : Nat) : M Unit := modify fun st => { st with meant := st.meant.insert k }

unsafe def ptrEqImpl (a b : List Found) : Bool := _root_.ptrEq a b
@[implemented_by ptrEqImpl] def ptrEq (a b : List Found) : Bool := a.length == b.length

def tryLemma (C : Claim) (G : Given) (k : Nat) (replace : Bool) (test := false) : M Bool := do
  modify fun st => Id.run do
    -- what has been found since the last call
    let mut new := []
    let mut l := st.S.out
    while !(ptrEq l st.told) do
      let f :: r := l | break
      new := f :: new; l := r
    let ⟨p, kn⟩ : Prints × Known := (st.kn.prints, { st.kn with prints := {} })
    { st with told := st.S.out, kn := { kn with prints := new.foldl (·.add C.q ·) p } }
  let st ← get
  let (kn, e) := explainKey C (view C G st) st.kn k replace test
  set { st with kn }
  let some e := e | return false
  if let .apply j _ _ _ true := e then
    let r := refOf place k
    let v := r.val st.S.slots
    if kn.lemmas[j]!.m == 0 && kn.lemmas[j]!.target matches .fn .. && v.s > 0 && v.ts.toList.all (·.2 / 16384 != r.id) then
      issue G (.emit r.p r.id r.lo r.len r.sg)
  issue { G with lemmas := kn.lemmas.toList } (.ext e)
  if e matches .test .. then return true
  mean k
  if let .apply j _ ls .. := e then
    for l in ls do mean l.name
    let L := kn.lemmas[j]!
    if replace && L.m != 0 && L.target matches .lin _ then
      let r := refOf place k
      issue G (.emit r.p r.id r.lo r.len r.sg)
  return true

/-- Looks for lemmas on the anchors of a value that have no meaning yet. -/
def explain (C : Claim) (G : Given) (v : Val) : M Unit := do
  for (c, k) in v.ts.toList do
    if c % C.q != 0 && !(← get).meant.contains k then
      if ← tryLemma C G k false then continue
      let r := refOf place k
      let e ← entOf r.id
      if e matches .bit .. && !r.sg && 1 < r.len && r.len ≤ 16 then
        for i in [0:r.len] do
          for (_, k) in (e.slice (r.lo + i) 1 true).v.ts.toList do
            unless (← get).meant.contains k do discard <| tryLemma C G k false
        if meant C.q (← get) (weighted e r.lo r.len) then issue G (.ext (.spread r)); mean k
      unless (← get).meant.contains k do
        -- the bits below a field, of which the second pass takes differences
        let low := key (k / 16384) 0 (k / 256 % 64) false
        if k % 2 == 0 && k / 256 % 64 > 0 && k / 16384 ≥ G.nIn && !(← get).meant.contains low then discard <| tryLemma C G low false
        -- or the whole field, of which this is a piece
        if let .bit .. ← entOf (k / 16384) then
          for i in [0:k / 2 % 128] do   -- or its bits
            let b := key (k / 16384) (k / 256 % 64 + i) 1 false
            unless (← get).meant.contains b || (← tryLemma C G b false) do break
          for L in (← get).kn.lemmas do
            let whole := key (k / 16384) (k / 256 % 64 / 8 * 8) (L.steps.getLast?.map (·.len) |>.getD 0) false
            if L.steps.getLast?.any (fun s => s.op matches .bit .. && s.len ≤ 8) && !(← get).meant.contains whole then
              discard <| tryLemma C G whole false

def lemmasAt (C : Claim) (G : Given) (id : Nat) (verdict : Bool) (used := 64) : M Unit := do
  let e ← entOf id
  if let .num _ _ _ _ _ (.two 1 cs) := e then
    if cs.length > 1 && C.lines.any (· matches .any _) then
      for c in cs do explain C G c.v
      issue G (.ext (.one (place id) id 0)); mean (key id 0 1 false)
      return
  if let .num _ ⟨_, _, 1⟩ _ _ _ (.le 0 cs) := e then
    if cs.length ≥ 16 && C.lines.any (· matches .any _) then
      for c in cs do explain C G c.v
      issue G (.ext (.zero ⟨place id, id, 0, 1, false⟩)); mean (key id 0 1 false)
      return
  if let .cons (.num _ _ _ _ _ (.le 0 cs)) _ 1 .nil := e then
    if cs.length ≥ 16 && C.lines.any (· matches .any _) then
      for c in cs do explain C G c.v
      issue G (.ext (.zero ⟨place id, id, 0, 1, false⟩)); issue G (.forget (place id) id 1); mean (key id 0 1 false)
      return
  let st ← get
  if (e.word.top ≤ 32 || e matches .num ..) && !(e matches .num _ _ _ _ _ (.le ..) || e matches .num _ _ _ _ _ (.two ..)) then
    for k in candidates (view C G st) st.kn id used do
      if ← tryLemma C G k true (verdict && k == key id 0 1 false) then break
  modify fun st => { st with kn := st.kn.note (view C G st) id }

/-- `hook` may issue further commands after each new node. -/
def firstPass (C : Claim) (f : Fn) (o : Options) (hook : Nat → M Unit) (kn : Known := {}) : Except String Search := do
  let G : Given := ⟨f.nIn, C.words, C.within, C.small, []⟩
  let live := liveNodes C f
  let verdicts := verdictNodes C f o.scalar
  let used := widths f live
  let cuts := cutsOf f live
  let tg := targets C
  let used' := computed f live
  -- long sums of inputs are named where they are read, and not before
  let long := tg.any (·.length ≥ 30)
  let factors := factorsOf f
  let needed := if o.scalar then needs f live else {}
  let inside := inner f live
  let joined : HashSet Nat := f.body.foldl (fun m s => match s with | .op .or (.n a) (.n b) _ => (m.insert a).insert b | _ => m) {}
  let mut wanted : HashMap Nat (List (Field × Bool)) := {}
  for p in C.post do
    for x in outFields p do
      if let some (.n i) := f.outs[x.1.word]? then
        unless (wanted.getD i []).contains x do wanted := wanted.insert i (x :: wanted.getD i [])
  let sums : HashMap (List (Int × Nat)) (Nat × Int) := C.within.zipIdx.foldl (fun m (w, n) =>
    match sumVal f.nIn 0 0 w.1 .nil with
    | some v => (m.insert v.ts.toList (n, 1)).insert (v.ts.scale (-1)).toList (n, -1)
    | none => m) {}
  let seed := C.pre.foldl (fun (s : HashSet Nat) p => match p with | .is f _ | .cong f _ => s.insert (fieldKey f) | _ => s) {}
  let emits (i : Nat) : M Unit := do
    for p in C.post do
      match p with
      | .zero x _ | .within x _ =>
        if f.outs[x.word]? == some (.n i) then
          for c in (← entOf i).when x.lo x.len 0 false do explain C G c.v
          issue G (.ext (.zero ⟨place i, i, x.lo, x.len, x.signed⟩))
      | _ => pure ()
    for (x, low) in (wanted.getD i []).reverse do
      explain C G ((← entOf i).field i x.lo x.len x.signed)
      issue G (if low then .emitLow (place i) i x.lo x.len else .emit (place i) i x.lo x.len x.signed)
  let need (a : Atom) : M Unit := do
    if let .n i := a then
      if i < f.nIn && !(← get).seen.contains i then
        issue G (.input i (place i)); modify fun st => { st with seen := st.seen.insert i }
        emits i
  let go : M Unit := do
    for a in f.outs do if let .n i := a then if live[i]! then need a
    for s in f.body do
      let id := (← get).S.next
      if s.width == 1 && !live[id]! then issue G .skip; continue
      for a in s.atoms do need a
      let t := (← get).S.slots
      let mk : Mode → Cmd := match s with
        | .op _ a b c => .op (atomPlace a) (atomPlace b) (atomPlace c) (place id)
        | .cat l => .many (l.map (atomPlace ·.src)) (place id)
        | .sel x _ => .many [atomPlace x] (place id)
        | .assert a => .many [atomPlace a] .here
        | _ => fun _ => .skip
      if s.width == 0 then issue G (mk .keep); continue
      if let (.op op a b c, some u) := (s, verdicts[id]?) then
        if let some u := trackOf op (fetch t a (atomPlace a)) (fetch t b (atomPlace b)) (fetch t c (atomPlace c)) u then
          issue G (.track (atomPlace a) (atomPlace b) (atomPlace c) (place id) u)
          lemmasAt C G id true
          emits id
          continue
      let st ← get
      let some S := (mk .keep).run G st.S | throw s!"node {id}: {repr s} is refused"
      let e := (place id).get id S.slots
      let base : Mode := match s, e with
        | .cat [x], _ => (match fetch t x.src (atomPlace x.src) with
          | .inp .. => if long then .tight false else .number
          | .num _ _ _ _ _ .none => .number
          | _ => .keep)
        | _, .num i ⟨_, 64, _⟩ _ _ (.mul _ _ 64) _ => if i == id then .product else .keep
        | _, _ => .keep
      let base : Mode := match s with
        | .cat l =>
          let w := e.word
          let keys := w.v.ts.toList.map (·.2)
          if (verdicts.contains id || joined.contains id) && base matches .keep then base else
          if long && l.all (fun x => fetch t x.src (atomPlace x.src) matches .bit _ 0xfc (.cons _ _ 1 _) (.cons _ _ 1 _) _) then
            .parts (.replicate 64 1) else
          if (w.k == 32 && used'.contains id || w.k == 8 && w.top == 8 && l.length == 1) && needed.getD id 0 > w.k && !w.v.isMask then .tight true else
          if w.k == 1 && w.top == 1 && base matches .number then .tight true else   -- a rounding bit
          -- a few bits that would be known modulo their width only
          if o.few && 0 < w.k && w.k == w.top && w.k % 8 != 0 && w.k < 8 then .tight true else
          if (long || !sums.isEmpty || keys.length ≥ 8 && w.v.ts.list.all fun t => t.2.2.2 - t.2.2.1 ≤ 2) && w.k < 64 && !w.v.isMask && (l.filter (·.src matches .n _)).length == 1 &&
              (e.slice 0 64 true).v.ts.toList.all (keys.contains ·.2) then .tight true else
          if sums.contains (odd w.v.tight.ts.toList).1 then .tight false else base
        | .op .or a b _ =>
          if long && !sums.isEmpty then
            let gap : Ent → Option (List Nat)
              | .cons (.cst 0) _ n (.cons _ _ m .nil) => some [n, m]
              | _ => none
            ((gap (fetch t b (atomPlace b)) <|> gap (fetch t a (atomPlace a))).map .parts).getD base
          else base
        | _ => base
      let e := if base matches .tight _ then (((mk base).run G st.S).map fun S => (place id).get id S.slots).getD e else e
      let arith := match s with | .op .add .. | .op .sub .. | .op (.sext _) .. | .op .sar .. | .cat [_] | .op .mux .. | .op .popcnt .. => true | .cat _ => o.scalar && tg.contains e.word.v.ts.toList | _ => false
      let sum := if sums.isEmpty then none else match e with 
        | .num _ s .. => let o := odd s.v.tight.ts.toList; if s.v.tight.s == 0 then sums[o.1]?.map fun x => (x.1, x.2 * o.2) else none
        | _ => none
      let wait := long && match e with
        | .bit .. => false
        | _ => let l := e.word.v.ts.toList
          (l.all (·.2 / 16384 < f.nIn) || l.any fun t => t.1 == -255 && t.2 / 2 % 128 == 1) && !(s matches .cat [_] | .op (.sext _) ..) &&
            !(o.scalar && l.length ≥ 30 && e.word.k == 64 && tg.contains l)
      let an := if arith && sum.isNone && !wait then (match e with | .bit .. => none | _ => wantAnchor C o f.nIn tg st id e (factors.contains id) (if o.parts && cuts.contains id then used[id]? else none)) else none
      -- a sum that the claim names, once the anchors in it are written out
      let an := an <|> (let w := e.word; let l := w.v.ts.toList
        if long && arith && w.v.s == 0 && 2 ≤ l.length && l.length ≤ 3 && l.any (st.flat.contains ·.2) && w.v.fitsS w.k &&
          tg.contains (l.foldl (fun (t : Ts) x => t.add ((st.flat.getD x.2 (.cons 1 x.2 0 0 .nil)).scale x.1)) .nil).toList then some (min w.k 64, true) else none)
      let form := (e.word.v.c, e.word.v.ts.toList)
      if o.scalar && an.isSome && e.word.k == 64 && e.word.v.s == 0 && tg.contains form.2 then
        match st.named[form]? with
        | some j => issue G (mk .keep); issue G (.copy (place id) id (place j) j true); emits id; continue
        | none => modify fun st => { st with named := st.named.insert form id }
      match an with
      | some (len, sg) =>
        let v := (e.field id 0 len sg).tight
        if long && v.s == 0 && v.ts.toList.all (·.2 / 16384 < f.nIn) then modify fun st => { st with flat := st.flat.insert (key id 0 len sg) v.ts }
        issue G (mk (.anchor len sg)); modify fun st => { st with meant := st.meant.insert (key id 0 len sg) }
        if e.word.v.ts.toList.all (st.prods.contains ·.2) then modify fun st => { st with prods := st.prods.insert (key id 0 len sg) }
      | none =>
        issue G (mk base)
        if let (.product, .num _ _ _ _ (.mul a b _) _) := (base, e) then
          if meant C.q st a && meant C.q st b then modify fun st => { st with meant := st.meant.insert (key id 0 64 true), prods := st.prods.insert (key id 0 64 true) }
      if let .cat [⟨.c 0, _, _⟩, ⟨.n n, 0, w⟩] := s then if w < 8 then noteLow G n w
      if let some (n, m) := sum then
        issue G (.assume (place id) id n m)
        if e matches .cons .. then issue G (.anchor (place id) id 64 true); mean (key id 0 64 true)
        let v := ((← entOf id).slice 0 64 true).v
        if long && !used'.contains id && s matches .op .. && v.lo ≥ 0 then
          let z := (odd ((v.c, 0) :: v.ts.toList)).2.toNat.log2
          let n := v.hi.toNat.log2 + 1 - z
          let w := Nat.gcd 4 (Nat.gcd z n)
          issue G (.carve (place id) id z n w)
          for t in [0:n / w] do mean (key id (z + t * w) w false)
      -- a copy that is cut takes the entry of the original
      let orig := match s with | .cat [⟨.n j, 0, _⟩] | .op (.sext _) (.n j) .. => some j | _ => none
      if let (some j, true) := (orig, o.parts && an.isNone && (cuts.getD id []).length ≥ 1) then
        let c := Cmd.copy (place id) id (place j) j false
        if (← entOf j) matches .num .. && (c.run G (← get).S).isSome then issue G c
      for j in cuts.getD id [] do
        if ← tryAlias G id j then break
      if o.scalar && used'.contains id && (← entOf id) matches .bit .. then discard <| tryLemma C G (key id 0 64 false) true
      unless inside.contains id && !verdicts.contains id do lemmasAt C G id (verdicts.contains id) (if o.narrow then used.getD id 64 else 64)
      let e ← entOf id
      if !long && e matches .num .. && tg.contains e.word.v.ts.toList then
        if let some (len, sg) := wantAnchor C o f.nIn tg (← get) id e false none then
          issue G (.anchor (place id) id len sg); mean (key id 0 len sg)
      hook id
      emits id
  (·.2) <$> go.run { S := ⟨f.nIn, f.body, .nil, []⟩, meant := seed, kn := { kn with forms := {}, parts := {}, grown := false, prints := if C.small.isEmpty && !C.lines.any (· matches .red _) then {} else .of C } }

/-- Repeats the search until the ranges of the lemmas are stable. -/
def findFirst (C : Claim) (f : Fn) (o : Options) (library : List Lemma := []) : Except String Search := do
  let mut kn := library.foldl (·.learn C ·) {}
  for _ in [0:4] do
    let st ← firstPass C f o (fun _ => pure ()) kn
    if !st.kn.grown then
      -- keep only the lemmas that are used
      let used := (st.cmds.filterMap fun | .ext (.apply j ..) | .ext (.test j ..) => some j | _ => none).toList.eraseDups
      let num (j : Nat) := used.idxOf j
      let cmds := st.cmds.map fun
        | .ext (.apply j a b c d) => .ext (.apply (num j) a b c d)
        | .ext (.test j a b c d) => .ext (.test (num j) a b c d)
        | c => c
      return { st with cmds, kn := { st.kn with lemmas := (used.map (st.kn.lemmas[·]!)).toArray, names := (used.map (st.kn.names[·]!)).toArray } }
    kn := st.kn
  throw "the ranges of the lemmas do not settle"

partial def keepOf (l : List Nat) (here : Nat := 1) (bit : Nat := 1) : Keep :=
  if l.isEmpty then .nil else
  let below := l.filter (· != 1)
  .node (l.contains 1) (keepOf ((below.filter (· % 2 == 0)).map (· / 2)) here bit) (keepOf ((below.filter (· % 2 == 1)).map (· / 2)) here bit)

/-- Allocates places to the live nodes, and splits the commands where the given numbers of statements have been read. -/
def allocate (cmds : Array Cmd) (cutsAt : List Nat) : Array (List Cmd) := Id.run do
  let mut last : HashMap Nat Nat := {}
  for h : i in [0:cmds.size] do
    let (r, w) := cmds[i].places
    for p in w.toList ++ r do last := last.insert p.num i
  let mut free : TreeSet Nat := {}
  let mut top := 1
  let mut at_ : HashMap Nat Nat := {}
  let mut res := #[]
  let mut cur := #[]
  let mut read := 0
  let mut cutsAt := cutsAt
  for h : i in [0:cmds.size] do
    let c := cmds[i]
    if c.reads && cutsAt.head? == some read then
      res := res.push (cur.push (Cmd.prune (keepOf at_.values))).toList
      cur := #[]; cutsAt := cutsAt.tail
    if c.reads then read := read + 1
    let (r, w) := c.places
    let old := at_
    for p in r do
      if p.num != 1 && last[p.num]! == i then
        if let some s := at_[p.num]? then free := free.insert s; at_ := at_.erase p.num
    let mut new := 1
    if let some d := w then
      if d.num != 1 then
        while top < 128 do free := free.insert top; top := top + 1
        let pick := if last[d.num]! > i + 400 then free.getGE? 64 else free.min?
        new := pick.getD top
        if pick.isNone then top := top + 1
        if last[d.num]! > i then free := free.erase new; at_ := at_.insert d.num new else free := free.insert new
    cur := cur.push (c.map fun p => if some p == w then pathOf new else pathOf (old.getD p.num 1))
  return res.push (cur.push (.prune .nil)).toList

end PQ.Lanes
