import NistP.Arith.Hint.Stage
import NistP.Arith.Lanes
/-!
# A search for certificates of limb code whose words are the integers themselves (not trusted)

For word functions in which every node stands for an integer of its range as it is (code on lanes after `Lanes.lift`, and
products in pairs of words).  Cuts (shifts, masks, sign extensions) make atoms; what a cut leaves is an atom; the limbs that a
carry gives and that are multiplied again are atoms, grouped into elements by the carries that they share; the line of an
element is read off its polynomial.
-/
namespace NistP.Arith.Hint.Lanes
open Isa NistP.Word Isa.Word Std

def hashP : Poly → UInt64
  | .nil => 7
  | .cons c m r => mixHash (mixHash (hash c) (hash m)) (hashP r)
instance : Hashable Poly := ⟨hashP⟩

inductive Kind where
  | input | limb
  | temp (z : Nat)              -- defined by the zero fact z
  | split (l k : Nat)           -- the high part of a cut at k, l the fact of the low part
  | bound (i : Nat) (c : Int)   -- an input with the coefficient c in the assumed sum i
  deriving Inhabited

structure Limb where
  atom : Nat
  z : Nat
  owned : List Nat
  deriving Inhabited

structure G where
  cx : Ctx
  st : St
  cmds : Array Cmd := #[]
  kind : Array Kind := #[.input]
  memo : HashMap (Poly × Nat) (Nat × Nat × Nat) := {}     -- a cut: the fact that was cut, high, low
  deep : HashMap (Poly × Nat) (Nat × Nat × Nat × Cof) := {}   -- the same, with what cuts left put out
  signed : HashMap Nat (Nat × List Nat) := {}
  pairs : HashMap (Nat × Atom × Atom × Atom) (Nat × Nat × Nat × Nat × Nat) := {}
  owned : HashMap Nat (List Nat) := {}
  wide : HashSet Nat := {}      -- high words of products, and carries
  notes : String := ""
  limbs : Array Limb := #[]
  twins : HashMap Poly Nat := {}
  lines : Array NistP.Expr := #[]
  elems : Array (Poly × Nat) := #[]      -- by variable: polynomial and the atom of reference
  weight : HashMap Nat (Nat × Int) := {}  -- atom ↦ variable, weight
  rels : List Nat := []                   -- facts for the assumed relations
  pivots : List (Nat × Nat) := []         -- multiple, atom

instance : Hashable Atom := ⟨fun | .c v => hash v.toNat | .n i => mixHash 3 (hash i)⟩

abbrev M := StateT G (Except String)

def terms : Poly → List (Int × Nat)
  | .nil => []
  | .cons c m r => (c, m) :: terms r
def ofTerms (l : List (Int × Nat)) : Poly := l.foldr (fun t p => .cons t.1 t.2 p) .nil
partial def mvars (m : Nat) : List Nat := if m = 0 then [] else m % monoBase :: mvars (m / monoBase)
def coef (p : Poly) (m : Nat) : Int := ((terms p).find? (·.2 == m)).map (·.1) |>.getD 0
def showP (p : Poly) : String := " ".intercalate (((terms p).take 12).map fun t => s!"{numText t.1}*{mvars t.2}") ++ s!" ({(terms p).length} terms)"

def emit (c : Cmd) (k : Kind := .input) : M Unit := do
  let g ← get
  let some s := step g.cx g.st c | throw s!"refused at node {g.st.cur}: {repr c}"
  set { g with st := s, cmds := g.cmds.push c, kind := if c.definesAtom then g.kind.push k else g.kind }

def nF : M Nat := return (← get).st.nF
def fact (i : Nat) : M Fact := do
  let some f := (← get).st.facts.get i | throw s!"no fact {i}"
  pure f
def fLin (c0 : Int) (l : Lin) : M Nat := do let i ← nF; emit (.lin c0 l false); pure i
def rep (a : Atom) : M Nat := do
  match a with
  | .c v => fLin v.toNat []
  | .n n => let some i := (← get).st.rep.get n | throw s!"node {n} has no fact"
            pure i
def srep (a : Atom) : M Nat := match a with | .c v => fLin v.toInt [] | a => rep a

/-- Narrows the range of fact `i`: term by term, then with atoms of cuts put out, newest first. -/
def narrow (i : Nat) (goal : Option (Int × Int)) (wideOnly := false) (fuel := 400) : M Bool := do
  let ok := fun (r : Rng) => match goal with | some (lo, hi) => r.within lo hi | none => false
  let f ← fact i
  if ok f.r then return true
  let g ← get
  let mut k : Int := 1
  let mut l : Lin := []
  let mut q := f.p
  let mut e : Rng := .pt 0
  let mut best : Rng × Int × Lin := (f.r, 0, [])
  let mut below := monoBase
  for _ in [0:fuel] do
    if let some r := q.range g.st.atoms then
      let r := f.r.meet ((r.sub e).exactDiv k)
      if r.hi - r.lo < best.1.hi - best.1.lo || ok r then best := (r, k, l)
      if ok r then break
    if goal.isSome && below = monoBase && l.isEmpty then      -- parts that the assumptions bound
      for j in g.rels do
        let x ← fact j
        let (c, mo) := (terms x.p).head!
        let d := coef q mo / c
        if d ≠ 0 && (terms x.p).all (fun t => coef q t.2 = d * t.1) then
          q := q.addMul (-d) x.p; e := e.add (x.r.scale (-d)); l := (-d, j) :: l
      if !l.isEmpty then continue
    let next := (terms q).find? fun t => 0 < t.2 && t.2 < below && match g.kind[t.2]! with
      | .split _ w => !wideOnly || w ≥ 63 || g.wide.contains t.2 | .temp _ => !wideOnly | .bound .. => true | _ => false
    let some (c, a) := next | break
    below := a
    match g.kind[a]! with
    | .temp z =>
      let z' ← fact z
      q := q.addMul c z'.p; l := (c, z) :: l
    | .split lf w =>
      let d : Int := Int.gcd c (pow2 w)
      let s := pow2 w / d
      let L ← fact lf
      q := (q.scale s).addMul (c / d) L.p
      e := (e.scale s).add (L.r.scale (c / d))
      l := (c / d, lf) :: l.map fun x => (x.1 * s, x.2)
      k := k * s
    | .bound j w =>
      let d : Int := Int.gcd c w
      let s : Int := w.natAbs / d
      let u := -c * s / w
      let L ← fact j
      q := (q.scale s).addMul u L.p
      e := (e.scale s).add (L.r.scale u)
      l := (u, j) :: l.map fun x => (x.1 * s, x.2)
      k := k * s
    | _ => pure ()
  if best.2.1 ≠ 0 then emit (.refine i best.2.1 best.2.2)
  if goal.isSome && fuel > 1 && !ok (← fact i).r then
    for m in ((terms f.p).flatMap (mvars ·.2)).eraseDups do
      if (g.st.atoms.get m).any (fun r => r.lo = -1 && r.hi = 0) && g.kind[m]! matches .input then
        emit (.refineCases i [m] [[(1, [])], [(1, [])]])
  return ok (← fact i).r

/-- Puts the definitions for the atoms that stand for what cuts left; gives the cofactors. -/
def unfold (q : Poly) (m : Int) : M (Poly × Cof) := do
  let g ← get
  let red := fun (q : Poly) => if m = 0 then q else q.reduce m
  let mut q := red q
  let mut z : Cof := []
  let mut below := monoBase
  repeat
    let some (c, a) := (terms q).find? (fun t => 0 < t.2 && t.2 < below && (g.kind[t.2]! matches .temp _)) | break
    let .temp i := g.kind[a]! | break
    q := red (q.addMul c (← fact i).p)
    z := (.const c, i) :: z
    below := a
  pure (q, z)

def keyOf (p : Poly) (k : Nat) : Poly := ofTerms ((terms p).filterMap fun t =>
  if t.2 = 0 then (if t.1 % pow2 k = 0 then none else some (t.1 % pow2 k, 0)) else if t.1 % pow2 k = 0 then none else some t)

/-- The high and the low part of fact `i` cut at `k`, and the atom. -/
partial def cutAt (i k : Nat) : M (Nat × Nat × Option Nat) := do
  let f ← fact i
  if f.r.within 0 (pow2 k - 1) then return (← fLin 0 [], i, none)
  if f.r.lo / pow2 k = f.r.hi / pow2 k then
    return (← fLin (f.r.lo / pow2 k) [], ← fLin (-(f.r.lo / pow2 k) * pow2 k) [(1, i)], none)
  if f.r.within (-1) 0 then return (i, ← fLin 0 [(1 - pow2 k, i)], none)
  if f.p.allDvd (pow2 k) then
    let h ← nF; emit (.div i (pow2 k)); return (h, ← fLin 0 [], none)
  let j := ((List.range k).reverse.find? fun j => (terms f.p).all fun t => t.2 = 0 || t.1 % pow2 j = 0).getD 0
  if j > 0 then      -- a multiple of a smaller integer
    let c := coef f.p 0 % pow2 j
    let x ← fLin (-c) [(1, i)]
    let y ← nF; emit (.div x (pow2 j))
    let (h, l, a) ← cutAt y (k - j)
    return (h, ← fLin c [(pow2 j, l)], a)
  let key := keyOf f.p k
  match (← get).memo[(key, k)]? with
  | some (j, h, l) =>
    let a := (terms (← fact h).p).head!.2
    if (← fact j).p = f.p then
      if j ≠ i then emit (.refine h (pow2 k) [(1, l), (-1, i)]); emit (.tighten a h)
      return (h, l, some a)
    let d ← fLin 0 [(1, i), (-1, j)]
    let q ← nF; emit (.div d (pow2 k))
    let h' ← fLin 0 [(1, h), (1, q)]
    emit (.refine h' (pow2 k) [(1, l), (-1, i)])
    if (← fact q).p.isConst.isSome then
      emit (.refine h 1 [(-1, h')]); emit (.tighten a h)
    return (h', l, some a)
  | none =>
    let (e, z) ← unfold f.p 0
    if let some (j, h, l, z0) := (← get).deep[(keyOf e k, k)]? then
      let x ← nF; emit (.reexp i z); emit (.reexp j z0)
      let d ← fLin 0 [(1, x), (-1, x + 1)]
      let q ← nF; emit (.div d (pow2 k))
      let h' ← fLin 0 [(1, h), (1, q)]
      let l' ← nF; emit (.reexp l (z0 ++ z.map fun c => (c.1.scale (-1), c.2)))
      emit (.refine h' (pow2 k) [(1, l'), (-1, i)])
      return (h', l', some (terms (← fact h).p).head!.2)
    let h ← nF
    let a := (← get).st.nA
    emit (.split i k) (.split (h + 1) k)
    modify fun g => { g with memo := g.memo.insert (key, k) (i, h, h + 1), deep := g.deep.insert (keyOf e k, k) (i, h, h + 1, z) }
    return (h, h + 1, some a)

def viewU (a : Atom) (w : Nat) : M Nat := do
  if let .c v := a then return ← fLin (v.toNat % 2 ^ w : Nat) []
  let i ← rep a
  if ← narrow i (some (0, pow2 w - 1)) (fuel := 1) then return i
  if w = 64 then if (← narrow i (some (0, pow2 64 - 1)) true) then return i
  if w = 64 then if (← narrow i (some (0, pow2 64 - 1))) then return i
  if w = 64 && (← narrow i (some (-pow2 63, pow2 64 - 1))) then
    if (← fact i).r.within 0 (pow2 64 - 1) then return i
    if (← fact i).r.within (-pow2 63) (pow2 63 - 1) then
      let (h, l, _) ← cutAt i 63
      return ← fLin 0 [(1, l), (-pow2 63, h)]
  return (← cutAt i w).2.1

def viewS (a : Atom) (w : Nat) : M (Option Nat) := do
  if let .c v := a then return some (← fLin (W.sval v w) [])
  let i ← rep a
  let h := pow2 (w - 1)
  if ← narrow i (some (-h, h - 1)) then return some i
  let r := (← fact i).r
  let t := (r.lo + h) / (2 * h)
  if t ≠ 0 && r.hi - t * 2 * h < h then return some (← fLin (-t * 2 * h) [(1, i)])
  return none

def needS (a : Atom) (w : Nat) : M Nat := do
  let some i ← viewS a w | do
    let f ← fact (← rep a)
    throw s!"at node {(← get).st.cur}: [{numText f.r.lo}, {numText f.r.hi}] leaves {w} bits: {showP f.p}"
  pure i

structure Pre where
  cuts : HashMap Nat (List Nat) := {}
  sib : HashSet (Nat × Atom × Atom × Atom) := {}
  limb : HashSet Nat := {}
  closing : HashSet Nat := {}
  lows : HashMap Nat Nat := {}  -- words whose low bits, so many, are a limb
  factor : HashSet Nat := {}    -- nodes on the way to a multiplication
  tops : HashSet Nat := {}      -- the top bits of a word, to be read with their sign
  loose : HashSet Nat := {}     -- limbs of products that become factors without a carry

def shlOf : Stmt → Option (Atom × Nat)
  | .op .shl a (.c v) _ => some (a, v.toNat)
  | .cat [⟨.c 0, _, p⟩, ⟨a, 0, n⟩] => if p + n = 64 then some (a, p) else none
  | _ => none

def isCut (s : Stmt) : Bool := (shlOf s).isNone && match s with
  | .op .sar _ (.c _) _ => true
  | .op (.sext w) _ _ _ => w ≠ 32
  | .op .xor (.n _) (.n _) _ | .op (.tern 202) (.n _) _ _ => true
  | s => (asCat s).isSome

def pre (f : Fn) (masks : List Nat) : Pre := Id.run do
  let b := (f.body.zipIdx f.nIn).toArray
  let mark := fun (t : HashSet Nat) (l : List Atom) => l.foldl (fun t a => match a with | .n k => t.insert k | _ => t) t
  let live := b.foldr (fun (s, n) t => if t.contains n then mark t s.atoms else t) (mark {} f.outs)
  let mut p : Pre := {}
  let mut still : HashSet Nat := masks.foldl (·.insert ·) {}      -- constants and masks
  let mut uses : HashMap Nat (List Nat) := {}
  for (s, n) in b do
    if live.contains n then for a in s.atoms do if let .n k := a then uses := uses.insert k (n :: uses.getD k [])
    match s with
    | .op .sar (.n k) _ _ | .op (.sext _) (.n k) _ _ => if still.contains k then still := still.insert n
    | .cat [⟨.n _, lo, len⟩] => if lo + len = 64 || (len > 32 && lo > 0) then p := { p with tops := p.tops.insert n }
    | .op (.carry 64) x y z => p := { p with sib := p.sib.insert (0, x, y, z) |>.insert (0, y, x, z) }
    | .op (.borrow 64) x y z => p := { p with sib := p.sib.insert (1, x, y, z) }
    | .op .umulh x y _ => p := { p with sib := p.sib.insert (2, x, y, .c 0) |>.insert (2, y, x, .c 0) }
    | .op .smulh x y _ => p := { p with sib := p.sib.insert (3, x, y, .c 0) |>.insert (3, y, x, .c 0) }
    | _ => pure ()
    let add := fun (p : Pre) (a : Atom) (k : Nat) => match a with
      | .n i => if 0 < k && k < 64 then { p with cuts := p.cuts.insert i (k :: (p.cuts.getD i []).filter (· ≠ k)) } else p
      | _ => p
    if (shlOf s).isNone then
      if let .op .sar a (.c v) _ := s then p := add p a v.toNat
      else if let some l := asCat s then
        let mut pos := 0
        for sl in l do
          p := add p sl.src sl.lo
          if pos + sl.len < 64 then p := add p sl.src (sl.lo + sl.len)
          pos := pos + sl.len
  let tops := p.tops.filter fun n => uses.contains n && (uses.getD n []).all fun u =>
    match b[u - f.nIn]!.1, b[n - f.nIn]!.1 with | .op (.sext w) .., .cat [t] => w ≤ t.len | _, _ => false
  p := { p with tops }
  let mut hot : HashSet Nat := {}      -- sums with high words of products
  for (s, n) in b do
    match s with
    | .op .adc .. | .op .smulh .. => hot := hot.insert n
    | .op .add (.n x) (.n y) _ | .op .sub (.n x) (.n y) _ =>
      let given := fun (u v : Nat) => u < f.nIn && v ≥ f.nIn && match b[v - f.nIn]!.1 with      -- a product that comes in pairs of words
        | .cat [⟨.n k, lo, len⟩] => k < f.nIn && lo + len = 64 | _ => false
      if hot.contains x || hot.contains y || given x y || given y x then hot := hot.insert n
    | _ => pure ()
  let mut r : HashSet Nat := {}
  for (s, n) in b.reverse do
    let mark := fun (r : HashSet Nat) (l : List Atom) => l.foldl (fun r a => match a with | .n k => r.insert k | _ => r) r
    match s with
    | .op .mul (.n x) (.n y) _ | .op .umulh (.n x) (.n y) _ | .op .smulh (.n x) (.n y) _ | .op .mul32s (.n x) (.n y) _ => r := mark r [.n x, .n y]
    | .op .add x y _ | .op .sub x y _ | .op .mul x y _ | .op .xor x y _ => if r.contains n then r := mark r [x, y]
    | .op (.tern 202) _ x y => if r.contains n then r := mark r [x, y]
    | .op (.sext w) x _ _ => if w ≥ 32 && r.contains n then r := mark r [x]
    | s => if let some (.n x, _) := shlOf s then if r.contains n then
        if hot.contains x then p := { p with loose := p.loose.insert x } else r := r.insert x
  let mut c : HashSet Nat := {}
  let mut l : HashSet Nat := {}
  for (s, n) in b do
    if still.contains n then continue
    let part := fun (a : Atom) => match a with
      | .n k => still.contains k || (c.contains k && !l.contains k) | _ => true
    let yes := match s with
      | .op .add x y _ | .op .sub x y _ => part x && part y
      | s => isCut s
    if yes then
      c := c.insert n
      if r.contains n && (uses.getD n []).length > 1 then l := l.insert n
  for (_, n) in b do
    if c.contains n && r.contains n && (uses.getD n []).any (fun u => !c.contains u) then l := l.insert n
  for (s, n) in b do if let .cat [⟨.n k, 0, len⟩] := s then if l.contains n then p := { p with lows := p.lows.insert k len }
  pure { p with limb := l, closing := c, factor := r }

/-- The parts of node `n` below `lo` and from `lo` up to `hi` (64: all the rest), and the atom of the cut at `hi`. -/
def slice (p : Pre) (n lo hi : Nat) (i? : Option Nat := none) : M (Nat × Nat × Option Nat) := do
  let i ← match i? with | some i => pure i | none => rep (.n n)
  let ks := ((p.cuts.getD n []).filter (· ≤ hi)).toArray.qsort (· < ·)
  let mut h := i
  let mut at' := 0
  let mut low : Lin := []
  let mut mid : Lin := []
  let mut own := none
  for k in ks do
    let _ ← narrow h none true
    let (h', d, a) ← cutAt h (k - at')
    if k ≤ lo then low := (pow2 at', d) :: low else mid := (pow2 (at' - lo), d) :: mid
    h := h'; at' := k; own := a
  if hi ≥ 64 then mid := (pow2 (at' - lo), h) :: mid
  let one := fun (l : Lin) => match l with
    | [(1, d)] => pure d
    | l => do let j ← fLin 0 l; let _ ← narrow j none (fuel := 1); pure j
  return (← one low, ← one mid, own)

def twoValued (a : Atom) : M (Option Nat) := do
  let .n n := a | return none
  let some i := (← get).st.rep.get n | return none
  match (terms (← fact i).p).filter (·.2 ≠ 0) with
  | [(_, m)] => if m < monoBase then if let some r := (← get).st.atoms.get m then if r.hi = r.lo + 1 then return some m
                return none
  | _ => return none

def doCases (s : Stmt) (m : Nat) : M Unit := do
  let st := (← get).st
  let lo := (st.atoms.get m).get!.lo
  let at' := fun (v : Int) => do
    let some f := st.stmtBase [(m, v)] s | throw s!"no cases at node {st.cur}"
    pure (match f.p.isConst with | some c => Poly.const ((c + pow2 63) % pow2 64 - pow2 63) | none => f.p)
  let (a, b) := (← at' lo, ← at' (lo + 1))
  emit (.cases [m] (a.add (((Poly.var m).sub (.const lo)).mul (b.sub a))))

/-- An atom for fact `i`: its fact, followed by the zero that defines it. -/
def atomFor (i : Nat) (limb : Bool) (own : List Nat) : M Nat := do
  let p := (← fact i).p
  if limb then if let some j := (← get).twins[p]? then return j
  for m in ((terms p).flatMap (mvars ·.2)).eraseDups do
    if let some r := (← get).st.atoms.get m then
      if r.lo + 1 = r.hi && (← get).kind[m]! matches .input then emit (.refineCases i [m] [[(1, [])], [(1, [])]])
  let j ← nF
  let a := (← get).st.nA
  emit (.atomise i) (if limb then .limb else .temp (j + 1))
  if limb then modify fun g => { g with limbs := g.limbs.push ⟨a, j + 1, own⟩, twins := g.twins.insert p j }
  pure j

def atomise (n : Nat) (limb : Bool) : M Unit := do
  let i ← rep (.n n)
  let p := (← fact i).p
  let k := ((List.range 64).reverse.find? fun k => p.allDvd (pow2 k)).getD 0
  if k = 0 then
    let j ← atomFor i limb ((← get).owned.getD n [])
    emit (.renode n j [(.const (-1), j + 1)])
  else
    let y ← nF; emit (.div i (pow2 k))
    let j ← atomFor y limb ((← get).owned.getD n [])
    emit (.renode n (← fLin 0 [(pow2 k, j)]) [(.const (-pow2 k), j + 1)])

def pair (t : Nat) (a b c : Atom) : M (Nat × Nat × Nat × Nat × Nat) := do
  if let some r := (← get).pairs[(t, a, b, c)]? then return r
  if t ≠ 1 then if let some (x, y, z, l, h) := (← get).pairs[(t, b, a, c)]? then return (y, x, z, l, h)
  let a0 := (← get).st.nA
  let r ← if t ≤ 1 then do
      let (x, y, z) := (← viewU a 64, ← viewU b 64, ← viewU c 1)
      let s : Int := if t = 0 then 1 else -1
      let (h, l, _) ← cutAt (← fLin 0 [(1, x), (s, y), (s, z)]) 64
      pure (x, y, z, l, ← if t = 0 then pure h else fLin 0 [(-1, h)])
    else do
      let (x, y) ← if t = 2 then pure (← viewU a 64, ← viewU b 64) else pure (← needS a 64, ← needS b 64)
      let j ← nF; emit (.mul x y)
      let (h, l, _) ← cutAt j 64
      pure (x, y, 0, l, h)
  modify fun g => { g with pairs := g.pairs.insert (t, a, b, c) r, wide := (List.range' a0 (g.st.nA - a0)).foldl (·.insert ·) g.wide }
  pure r

def forward (f : Fn) (p : Pre) : M Unit := do
  let body := f.body.toArray
  let mark := fun (t : HashSet Nat) (l : List Atom) => l.foldl (fun t a => match a with | .n k => t.insert k | _ => t) t
  let live := (f.body.zipIdx f.nIn).foldr (fun (s, n) t => if t.contains n then mark t s.atoms else t) (mark {} f.outs)
  let turns : HashSet Nat := body.foldl (fun t s => match s with | .op .xor (.n a) (.n b) _ => (t.insert a).insert b | _ => t) {}
  for (s, n) in f.body.zipIdx f.nIn do
    if !live.contains n then emit (.skip 1); continue
    let mut own : List Nat := []
    let mut sign : Option (Nat × Nat) := none
    let fixed ← match s with
      | .op .xor a b _ | .op .and a b _ | .op .or a b _ => do
        let z := fun (x : Atom) => do pure ((x matches .n _) && (← fact (← rep x)).p.isConst.isSome)
        pure ((← z a) || (← z b))
      | _ => pure false
    if fixed then
      let some r := (← get).st.stmtBase [] s | throw s!"operation at node {n}"
      emit (.cases [] r.p); continue
    if let .op .or a b _ := s then if (← twoValued a).isNone && (← twoValued b).isNone then
      let (a, b) := if ((← fact (← rep a)).p.allDvd 2) then (b, a) else (a, b)
      let q := (← fact (← rep b)).p
      emit (.disj (((List.range 65).reverse.find? fun k => q.allDvd (pow2 k)).getD 0) (← viewU a 64)); continue
    let two ← match s with
      | .op .xor a b _ | .op .and a b _ | .op .or a b _ => do pure ((← twoValued b) <|> (← twoValued a))
      | .op .sar a _ _ | .op (.sext _) a _ _ | .op .mux a _ _ | .op (.tern 202) a _ _ => twoValued a
      | .cat (x :: y :: r) => if turns.contains n && (y :: r).all (· == x) then twoValued x.src else pure none      -- a mask from a byte
      | _ => pure none
    if let (true, .cat [⟨.n k, lo, len⟩]) := (p.tops.contains n, s) then
      let (l, h, o) ← slice p k lo 64 (some (← needS (.n k) 64))
      emit (.cat [⟨l, (← cutAt h len).2.1⟩] true)
      modify fun g => { g with signed := g.signed.insert n (h, o.toList) }
      continue
    if let some m := two then doCases s m
    else if let some (a, k) := shlOf s then
      if let .n x := a then if p.factor.contains n then      -- a difference that a constant keeps from being negative
        let f ← fact (← rep a)
        let ts := terms f.p
        if 0 ≤ f.r.lo && ts.all (·.2 < monoBase) && ts.any (fun t => t.2 ≠ 0 && t.1 < 0) then
          modify fun g => { g with owned := g.owned.erase x }
          atomise x true
      if s matches .op .. then emit (.raw 0) else emit (.cat [⟨0, 0⟩, ⟨0, ← rep a⟩] true)
      let _ := k
    else match s with
    | .op o a b c =>
      match o with
      | .add | .adc | .sub | .sbb =>
        let t := if o = .add || o = .adc then 0 else 1
        let c := if o = .add || o = .sub then .c 0 else c
        if p.sib.contains (t, a, b, c) then
          let (_, _, z, l, _) ← pair t a b c
          emit (.alias l z)
        else
          let z ← viewU c 1
          if (a matches .c _) || (b matches .c _) then
            let s : Int := if t = 0 then 1 else -1
            emit (.alias (← fLin 0 [(1, ← srep a), (s, ← srep b), (s, z)]) z)
          else emit (.raw z)
          for x in [a, b] do if let .n k := x then own := (← get).owned.getD k [] ++ own
      | .carry 64 => let (x, y, z, l, h) ← pair 0 a b c; emit (.carry x y z l h)
      | .borrow 64 => let (x, y, z, l, h) ← pair 1 a b c; emit (.carry x y z l h)
      | .umulh => let (x, y, _, l, h) ← pair 2 a b (.c 0); emit (.prodHi x y l h)
      | .smulh => let (x, y, _, l, h) ← pair 3 a b (.c 0); emit (.prodHi x y l h)
      | .mul =>
        if p.sib.contains (2, a, b, .c 0) then emit (.alias (← pair 2 a b (.c 0)).2.2.2.1 0)
        else if p.sib.contains (3, a, b, .c 0) then emit (.alias (← pair 3 a b (.c 0)).2.2.2.1 0)
        else let (x, y) := (← srep a, ← srep b); let j ← nF; emit (.mul x y); emit (.alias j 0)
      | .mul32s => let (x, y) := (← needS a 32, ← needS b 32); let j ← nF; emit (.mul x y); emit (.prodLo x y j)
      | .sar =>
        let (.n k, .c v) := (a, b) | throw s!"shift at node {n}"
        let (x, o') ← match (if k < f.nIn then none else shlOf body[k - f.nIn]!) with
          | some (y, j) => do      -- the low bits, signed
            if ← narrow (← rep a) (some (-pow2 63, pow2 63 - 1)) (fuel := 1) then pure (← rep a, none) else
            let mut y' ← rep y
            if let .n t := y then if let some len := p.lows[t]? then if 64 - j ≤ len then
              let (_, x, o) ← slice p t 0 len
              y' ← atomFor x true o.toList
              emit (.renode k (← fLin 0 [(pow2 j, y')]) [(.const (-pow2 j), y' + 1)])
            let u ← fLin (pow2 (63 - j)) [(1, y')]
            let _ ← narrow u none (fuel := 1)
            let (_, l, o) ← cutAt u (64 - j)
            pure (← fLin (-pow2 63) [(pow2 j, l)], o)
          | none => do pure (← needS a 64, none)
        let (l, h, o) ← slice p k (min v.toNat 63) 64 (some x)
        emit (.sar x l h); own := (o' <|> o).toList
      | .sext w =>
        let sg := (← get).signed
        if let some (h, o) := (match a with | .n k => sg[k]? | _ => none) then emit (.sext h); own := o else
        match ← (if w ≥ 32 then viewS a w else pure none) with
        | some i => emit (.sext i)
        | none =>
          if w = 32 then let _ ← needS a w
          if w = 1 && (← fact (← rep a)).r.within 0 1 then emit (.sext (← fLin 0 [(-1, ← rep a)])); continue
          let x ← fLin (pow2 (w - 1)) [(1, ← rep a)]
          let _ ← narrow x none (fuel := 1)
          let (_, l, o) ← cutAt x w
          emit (.sext (← fLin (-pow2 (w - 1)) [(1, l)])); own := o.toList
      | _ =>
        let some l := asCat s | throw s!"operation at node {n}: {repr s}"
        own ← (·.1) <$> doCat p l
    | .cat l => let r ← doCat p l; own := r.1; sign := r.2
    | _ => throw s!"statement at node {n}"
    if p.closing.contains n then modify fun g => { g with owned := g.owned.insert n own }
    if p.loose.contains n then
      let ts := terms (← unfold (← fact (← rep (.n n))).p 0).1
      let _ ← narrow (← rep (.n n)) none
      modify fun g => { g with owned := g.owned.insert n (ts.filterMap fun t => if 0 < t.2 && t.2 < monoBase && g.kind[t.2]! matches .split .. then some t.2 else none) }
      atomise n true
    else if p.limb.contains n && !(two.isSome && s matches .cat _) then atomise n true
    else if isCut s && two.isNone then
      let i ← rep (.n n)
      if ((terms (← fact i).p).filter (·.2 ≠ 0)).length > 1 then
        let _ ← narrow i none true
        atomise n false
        if let some (h, l) := sign then      -- the sign of this word is known as a cut of its upper part
          let j ← rep (.n n)
          if (← fact j).p matches .cons 1 _ .nil then
          let l' ← nF; emit (.reexp l [(.const (-1), j + 1)])
          let key := ((← fact j).p, 63)
          modify fun g => { g with memo := g.memo.insert key (j, h, l') }
where
  doCat (p : Pre) (l : List Slice) : M (List Nat × Option (Nat × Nat)) := do
    let mut low : Option Lin := some []
    let mut sign := none
    let mut ps := []
    let mut pos := 0
    let mut own := []
    for sl in l do
      match sl.src with
      | .c _ => ps := ps ++ [⟨0, 0⟩]; low := none
      | .n k =>
        let top := pos + sl.len ≥ 64
        let full := sl.lo + sl.len ≥ 64 && !top
        let i ← if full then some <$> viewU sl.src 64 else pure none
        if let some i := i then if (← fact i).p ≠ (← fact (← rep sl.src)).p then
          let f ← fact (← rep sl.src)
          modify fun g => { g with notes := g.notes ++ s!"; node {k} in [{numText f.r.lo}, {numText f.r.hi}] wraps: {showP f.p}" }
        let (a, b, o) ← slice p k sl.lo (if top || full then 64 else sl.lo + sl.len) i
        ps := ps ++ [⟨a, b⟩]
        if let (true, some lw) := (top && pos > 0 && (p.cuts.getD k []).contains (sl.lo + 63 - pos), low) then
          let (_, x, _) ← slice p k sl.lo (sl.lo + 63 - pos)
          let (_, h, _) ← slice p k (sl.lo + 63 - pos) 64
          sign := some (h, ← fLin 0 ((pow2 pos, x) :: lw))
        low := low.map ((pow2 pos, b) :: ·)
        if !top && !full then own := o.toList ++ own
      pos := pos + sl.len
    emit (.cat ps true)
    pure (own, sign)

def expand (q : Poly) : M (Poly × Cof) := do
  let m : Int := (← get).cx.spec.m
  let (q, z) ← unfold q m
  pure (ofTerms ((terms q).filterMap fun t => if t.1 % m = 0 then none else some (t.1 % m, t.2)), z)

partial def inv (a m : Int) : Int :=
  let rec go (r0 r1 s0 s1 : Int) : Int := if r1 = 0 then s0 % m else go r1 (r0 % r1) s1 (s0 - r0 / r1 * s1)
  go (a % m) m 1 0
def centre (c m : Int) : Int := let c := c % m; if 2 * c > m then c - m else c

def lessMults (q : Poly) : M (Poly × Cof) := do
  let m : Int := (← get).cx.spec.m
  let mut q := q
  let mut z : Cof := []
  for (k, a) in (← get).pivots do
    let c := coef q a
    if c % m ≠ 0 then
      let some t := (← get).st.mults.get k | throw "multiple"
      let d := centre (-c * inv (coef t a) m) m
      q := (q.addMul d t).reduce m; z := (.const d, k) :: z
  pure (q, z)

/-- The terms on atoms of reference: coefficient and variables. -/
def readOff (q : Poly) : M (List (Int × List Nat)) := do
  let g ← get
  let m : Int := g.cx.spec.m
  pure ((terms q).filterMap fun (c, mo) =>
    let ws := (mvars mo).filterMap fun a => g.weight[a]?.bind fun (v, w) => if g.elems[v]!.2 = a then some (v, w) else none
    if ws.length = (mvars mo).length && c % m ≠ 0 then some (centre (ws.foldl (fun c x => c * inv x.2 m % m) c) m, ws.map (·.1)) else none)

def infer (q : Poly) : M NistP.Expr := do
  let g ← get
  let m : Int := g.cx.spec.m
  let ts ← readOff q
  let rest := ts.foldl (fun q (c, vs) => (q.addMul (-c) (vs.foldl (fun p v => (p.mul g.elems[v]!.1).reduce m) (.const 1))).reduce m) q
  if !rest.allDvd m then
    let left := ofTerms ((terms rest).filterMap fun t => if t.1 % m = 0 then none else some (centre t.1 m, t.2))
    let mut why := ""
    for t in (terms left).take 4 do
      if t.2 < monoBase then if let .split l k := g.kind[t.2]! then why := why ++ s!"; {t.2} cuts at {k}, leaving {showP (← fact l).p}"
      if let some l := g.limbs.find? (·.atom = t.2) then why := why ++ s!"; {t.2} is a limb of {g.weight[t.2]?.map (·.1)}, cut by {l.owned}: {showP (← fact l.z).p}"
    throw s!"no line {g.elems.size}{g.notes.take 900}; what is left: {showP left}{why}"
  let term := fun (c, vs) => match vs with
    | [] => NistP.Expr.const c
    | v :: r => let e := if r = [v] then NistP.Expr.sq (.var v) else r.foldl (fun e u => .mul e (.var u)) (.var v)
                if c = 1 then e else .smul c e
  pure (match ts.map term with | [] => .const 0 | e :: r => r.foldl .add e)

def line (e : NistP.Expr) : M Nat := do
  let v := (← get).st.nV
  modify fun g => { g with st := { g.st with lines := [e] }, lines := g.lines.push e }
  emit .line
  pure v

partial def root (u : Array Nat) (i : Nat) : Nat := if u[i]! = i then i else root u u[i]!

def elements : M Unit := do
  let ls := (← get).limbs
  let m : Int := (← get).cx.spec.m
  let mut ps : Array (Poly × Cof) := #[]
  for l in ls do ps := ps.push (← expand ((← fact l.z).p.add (.var l.atom)))
  let mut u := Array.range ls.size
  let mut holds : HashMap Nat (List Nat) := {}
  for i in [0:ls.size] do
    for t in terms ps[i]!.1 do if 0 < t.2 && t.2 < monoBase then holds := holds.insert t.2 (i :: holds.getD t.2 [])
  for i in [0:ls.size] do
    for a in ls[i]!.owned do for j in holds.getD a [] do u := u.set! (root u j) (root u i)
  let mut done : HashSet Nat := {}
  for i in [0:ls.size] do
    if done.contains i then continue
    let g ← get
    -- limbs that no carry made: the elements that they combine, and the weight
    let src : Nat → Option (List (Nat × Int) × Int) := fun j => do
      let ts := (terms ps[j]!.1).filter fun (t : Int × Nat) => 0 < t.2 && t.2 < monoBase && (g.st.atoms.get t.2).any (fun r => r.hi > r.lo + 1)
      let ws : List (Nat × Int) ← ts.mapM fun t => g.weight[t.2]?.map fun x => (x.1, t.1 * inv x.2 m % m)
      let ws := ws.mergeSort fun a b => decide (a.1 ≤ b.1)
      let w := inv (← ws.head?).2 m
      pure ((ws.map fun x => (x.1, x.2 * w % m)).eraseDups, w)
    let free := ls[i]!.owned.isEmpty
    let grp := (List.range ls.size).filter fun j => !done.contains j &&
      if free then ls[j]!.owned.isEmpty && (src j).map (·.1) == (src i).map (·.1) else root u j = root u i
    let mut w : HashMap Nat Int := {}
    if free then for j in grp do w := w.insert j (((src j).map (·.2)).getD 1)
    else
      w := w.insert i 1
      for _ in [0:grp.length] do
        if w.size = grp.length then break
        for j in grp do for a in ls[j]!.owned do
          let hs := (holds.getD a []).filter grp.contains
          if let [x] := hs.filter (!w.contains ·) then
            let s := (hs.filter w.contains).foldl (fun s y => s + w[y]! * coef ps[y]!.1 a) 0
            if s % m ≠ 0 then w := w.insert x (-s * inv (coef ps[x]!.1 a) m % m)
    if w.size ≠ grp.length then      -- by words of an element that one limb alone holds
      for j in grp do
        if let some x := (terms ps[j]!.1).findSome? fun t => if (holds.getD t.2 []).filter grp.contains = [j] then g.weight[t.2]?.map (·.2 * inv t.1 m % m) else none then
          w := w.insert j x
    if w.size ≠ grp.length then throw s!"no weights for the limbs from atom {ls[i]!.atom}"
    let sum := fun (s : Int) => grp.foldl (fun q j => (q.addMul (w[j]! * s % m) ps[j]!.1).reduce m) Poly.nil
    let ts ← readOff (← lessMults (sum 1)).1
    let size := fun (c : Int) => min (centre c m).natAbs.log2 ((centre (2 * c) m).natAbs.log2 + 1)
    let score := fun (s : Int) => (ts.map fun t => size (t.1 * s)).sum
    let s : Int := if free then ((List.range 27).flatMap fun (k : Nat) => [((k + 1 : Nat) : Int), -((k + 1 : Nat) : Int)]).foldl (fun (s : Int) t => if score t < score s then t else s) 1 else grp.foldl (fun (s : Int) j => let t := inv w[j]! m; if score t < score s then t else s) (inv w[i]! m)
    let (q, mz) ← lessMults (sum s)
    let e ← infer q
    let v ← line e
    let gp := grp.foldl (fun q j => q.addMul (w[j]! * s % m) (.var ls[j]!.atom)) Poly.nil
    let z := grp.flatMap fun j => let c := w[j]! * s % m
      (Poly.const c, ls[j]!.z) :: ps[j]!.2.map fun (k, x) => ((k.scale c).reduce m, x)
    emit (.cut v gp [] z mz)
    let ref := (grp.find? fun j => w[j]! * s % m = 1).getD i
    modify fun g => { g with elems := g.elems.push (gp, ls[ref]!.atom),
                             weight := grp.foldl (fun h j => h.insert ls[j]!.atom (v, w[j]! * s % m)) g.weight }
    done := grp.foldl (·.insert ·) done

def search (spec : Spec) (f : Fn) (infer' := false) : Except String (Spec × List Cmd × Final) := do
  let cx : Ctx := ⟨spec, f.nIn, []⟩
  let m : Int := spec.m
  let masks := spec.inp.words.filterMap fun (i, r) => if r.lo = -1 && r.hi = 0 then some i else none
  let act : M Final := do
    for i in [0:f.nIn] do emit (.input i)
    for (i, r) in spec.inp.words do
      if r.lo = r.hi then emit (.renode i (← fLin r.lo []) [(.const (-1), ← fLin (-r.lo) [(1, ← rep (.n i))])])
    let tied := fun (e : Fe) (r : Rng) => if r.lo = 0 && r.hi = 0 then      -- the word that a tie defines
      (e.filter (·.2.natAbs = 1)).foldl (fun (o : Option (Nat × Int)) x => if o.all (·.1 < x.1) then some x else o) none else none
    let defined := spec.inp.sums.filterMap fun (e, r) => (tied e r).map (·.1)
    for ((e, d), k) in spec.inp.dvds.zipIdx do
      if let .var i := e then if d % m ≠ 0 && !defined.contains i then
        let q ← nF; emit (.inDvd k (← rep (.n i)))
        emit (.renode i (← fLin 0 [(d, q)]) [(.const (-1), q + 1)])
    for ((e, r), k) in spec.inp.sums.zipIdx do
      if let some (j, c) := tied e r then
        let z ← nF; emit (.inSum k)
        let x ← rep (.n j)
        let l : Lin ← (e.filter (·.1 ≠ j)).mapM fun (i, d) => do pure (-c * d, ← rep (.n i))
        let y ← match l with | [(1, y)] => pure y | l => do
          let y ← fLin 0 l
          emit (.refine y 1 [(-1, x), (c, z)]); pure y
        emit (.renode j y [(.const (-c), z)])
    for ((e, r), k) in spec.inp.sums.zipIdx do
      if (tied e r).isNone then
        let z ← nF; emit (.inSum k)
        if let (true, some (j, c)) := (r.lo = 0 && r.hi = 0, e.foldl (fun (o : Option (Nat × Int)) x => if o.all (·.1 < x.1) then some x else o) none) then
          if (← fact z).p.allDvd c.natAbs then      -- a multiple of a tie that defines the last word
            emit (.div z c.natAbs)
            emit (.renode j (← fLin 0 [(1, ← rep (.n j)), (-c.sign, z + 1)]) [(.const (-c.sign), z + 1)])
            continue
        let g ← get
        let free := (terms (← fact z).p).filter fun t => t.2 ≠ 0 && (g.kind[t.2]! matches .input)
        if let some t := free.foldl (fun (o : Option (Int × Nat)) t => if o.all (·.1.natAbs < t.1.natAbs) then some t else o) none then
          modify fun g => { g with kind := g.kind.set! t.2 (.bound z t.1) }
    for (e, j) in spec.inp.elems.zipIdx do
      emit (.feIn j)
      let p := ((← get).st.fe.get j).get!
      let ref := (((terms p).find? (·.1 = 1)).getD (terms p).head!).2
      modify fun g => { g with elems := g.elems.push (p, ref), weight := (terms p).foldl (fun h t => h.insert t.2 (j, t.1)) g.weight }
      let _ := e
    for ((_, d), k) in spec.inp.dvds.zipIdx do
      if d % m ≠ 0 then continue
      let i := (← get).st.nM
      emit (.inMult k)
      let g ← get
      if let some t := (terms (g.st.mults.get i).get!).find? fun t => 0 < t.2 && t.2 < monoBase && !g.weight.contains t.2 then
        modify fun g => { g with pivots := (i, t.2) :: g.pivots }
    for k in [0:spec.inp.rels.length] do
      let i ← nF; emit (.inRel k)
      modify fun g => { g with rels := i :: g.rels }
    forward f (pre f masks)
    elements
    let at' := listAt f.outs
    let mut found := []
    if infer' then for e in spec.out.elems.flatten do
      if let (none, some (.n n)) := (spec.out.words.lookup e.1, at' e.1) then
        let _ ← narrow (← rep (.n n)) none
        found := found ++ [(e.1, (← fact (← rep (.n n))).r)]
    let spec := { spec with out := { spec.out with words := spec.out.words ++ found } }
    for (i, r) in spec.out.words ++ (spec.out.elems.flatten.filterMap fun e => if (spec.out.words.lookup e.1).isNone then some (e.1, Rng.full) else none) do
      if let some (.n n) := at' i then
        if !(← narrow (← rep (.n n)) (some (r.lo, r.hi))) then
          let x ← fact (← rep (.n n))
          throw s!"result {i}: [{numText x.r.lo}, {numText x.r.hi}] is not within [{numText r.lo}, {numText r.hi}]"
    let mut hints := []
    for (e, r) in spec.out.sums do
      let mut l := []
      let mut c0 : Int := 0
      for (i, c) in e do
        match at' i with
        | some (.n n) => l := (c, ← rep (.n n)) :: l
        | some (.c v) => c0 := c0 + c * dec (spec.out.words.get i).lo v
        | none => throw "result"
      let j ← fLin c0 l
      if !(← narrow j (some (r.lo, r.hi))) then
        let x ← fact j
        throw s!"a sum of results, {e.map (·.1)}: [{numText x.r.lo}, {numText x.r.hi}] is not within [{numText r.lo}, {numText r.hi}]"
      hints := hints ++ [j]
    if !spec.out.rels.isEmpty then throw "relations of results"
    for (e, d) in spec.out.dvds do
      let some p := (← get).st.relOf spec.out.words at' e | throw "a divisibility"
      if p.allDvd d then hints := hints ++ [0, 0]; continue
      let (q, z) ← expand p
      let (q, mz) ← lessMults q
      if !q.allDvd d then throw s!"not divisible: {showP q}"
      let t := (← get).st.nM
      emit (.multComb (z.map fun (c, i) => (c.scale (-1), i)) (mz.map fun (c, i) => (c.scale (-1), i)))
      hints := hints ++ [0, t + 1]
    let mut es := []
    let mut outs := []
    for e in spec.out.elems do
      let some p := (← get).st.feOf spec.out.words at' e | throw "a result element"
      let (q, z) ← expand p
      let (q, mz) ← lessMults q
      let x ← infer q
      outs := outs ++ [← match x with | .var v => pure v | x => do
        let v ← line x
        modify fun g => { g with elems := g.elems.push (.nil, 0) }
        pure v]
      es := es ++ [(z, mz)]
    modify fun g => { g with cx := { g.cx with spec := { spec with prog := ⟨spec.inp.elems.length, g.lines.toList, outs⟩ } } }
    pure ⟨hints, es⟩
  let (h, g) ← act.run { cx, st := initSt { spec with prog := ⟨spec.inp.elems.length, [], []⟩ } f }
  let _ := m
  pure (g.cx.spec, g.cmds.toList, h)

/-- The first statement of which the lift knows too little. -/
def lost (f : Fn) (ins outs : List (Nat × Arith.Lanes.Part)) (sigs : Arith.Lanes.Sigs := []) : String :=
  let need := Arith.Lanes.demand sigs f outs
  let s := f.body.foldl (Arith.Lanes.step sigs need) (⟨#[], ins.length⟩, ((List.range f.nIn).map (Arith.Lanes.start 0 ins)).toArray)
  match ((f.body.flatMap fun s => List.replicate s.width s).zipIdx f.nIn).find? fun (_, n) => (s.2[n]!).k < min need[n]! 32 || (need[n]! > 33 && (s.2[n]!).k < need[n]!) with
  | some (st, n) => s!"node {n}, {stmtText st}"
  | none => "a result"

def part (parts : Array String) (n t : String) : Option (List (Nat × Arith.Lanes.Part)) :=
  parts.findSome? fun l => match (l.splitOn " ").filter (· ≠ "") with
    | a :: b :: r => if a == n && b == t then some (r.map fun w => match w.splitOn ":" with
        | [i, k] => (i.toNat!, [Arith.Lanes.Part.word, .lo, .hi][k.toNat!]!) | _ => default) else none
    | _ => none

/-- `lanex FUNCTIONS SPECS CHAINS DIR [NAME..]`, as stagex; DIR/parts names the halves of words, in lines `NAME in|out WORD:PART ..`.
With LANEX_RANGES set, NAME.spec gets the ranges of results for which none is given. -/
def cli (args : List String) : IO UInt32 := do
  let fnFile :: specFile :: chFile :: dir :: only := args | IO.eprintln "lanex FUNCTIONS SPECS CHAINS DIR [NAME..]"; return 2
  let t ← IO.ofExcept (parseTable (← IO.FS.readFile fnFile))
  let jobs ← IO.ofExcept (parseJobs (← IO.FS.readFile specFile))
  let chains ← IO.ofExcept (parseChains (← IO.FS.readFile chFile))
  let parts ← if ← System.FilePath.pathExists s!"{dir}/parts" then IO.FS.lines s!"{dir}/parts" else pure #[]
  let part := part parts
  let mut bad := 0
  for j in jobs do
    if !only.isEmpty && !only.contains j.name then continue
    let some (_, some f) := t.find? (·.1 == j.fn) | throw (IO.userError s!"no function {j.fn}")
    let some f := (match part j.name "in", part j.name "out" with | some a, some b => Arith.Lanes.lift f a b | _, _ => some f)
      | bad := bad + 1; IO.println s!"{j.name}: NOT PROVED (the halves cannot be taken apart: {lost f (part j.name "in").get! (part j.name "out").get!})"; continue
    if (← IO.getEnv "ARITH_V").isSome then IO.FS.writeFile s!"{dir}/{j.name}.lifted" ("\n".intercalate ((f.body.zipIdx f.nIn).map fun (s, n) => s!"{n} {stmtText s}"))
    let t0 ← IO.monoMsNow
    match search j.spec f (← IO.getEnv "LANEX_RANGES").isSome with
    | .error e => bad := bad + 1; IO.println s!"{j.name}: NOT PROVED (search): {e.take 1500}"
    | .ok (s, cmds, fin) =>
      let t1 ← IO.monoMsNow
      IO.FS.writeFile s!"{dir}/{j.name}.spec" (jobText j s)
      if !check s [] f cmds fin then bad := bad + 1; IO.println s!"{j.name}: NOT PROVED (words)"; continue
      let t2 ← IO.monoMsNow
      let (ch, kp) := (chains.lookup j.name).getD (s.prog.chain, [])
      let c : Cert := ⟨s.prog, cmds, fin, EquivFind.find s.m s.prog ch kp⟩
      let txt := (Lean.toJson c).compress
      IO.FS.writeFile s!"{dir}/{j.name}.cert" txt
      let ok := (Cert.ofText txt).check s.m s.inp s.out [] f ch
      let t3 ← IO.monoMsNow
      if ok then IO.println s!"{j.name}: PROVED ({f.body.length} statements, {cmds.length} commands, {txt.length} bytes; search {t1 - t0} ms, check {t2 - t1} ms, formulas {t3 - t2} ms)"
      else
        bad := bad + 1
        IO.println s!"{j.name}: words proved, FORMULA DIFFERS; terms and degree by line: {EquivFind.report s.m s.prog ch kp}"
        IO.println (EquivFind.explain s.m s.prog ch kp)
  pure (if bad = 0 then 0 else 1)

end NistP.Arith.Hint.Lanes
