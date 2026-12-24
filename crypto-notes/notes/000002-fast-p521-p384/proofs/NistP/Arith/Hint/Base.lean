import Std.Data.HashMap
import Std.Data.HashSet
import NistP.Arith.Check
/-!
# Search for certificates: state, polynomial helpers, splitting and bounding

Nothing here is trusted: the commands found are replayed by `check`.  The search runs the checker's own
step function as it goes, and keeps the values of all atoms and facts at some sample inputs, which tell it
what is worth trying to prove.
-/
namespace NistP.Arith.Hint
open Isa Std

/-! ## Polynomials as lists of terms -/

def terms : Poly → List (Int × Nat)
  | .nil => []
  | .cons c m p => (c, m) :: terms p

def psize : Poly → Nat
  | .nil => 0
  | .cons _ _ p => psize p + 1

def phash : Poly → UInt64
  | .nil => 7
  | .cons c m p => mixHash (mixHash (hash c) (hash m)) (phash p)

instance : Hashable Poly := ⟨phash⟩
deriving instance Hashable for Atom

partial def monoVars (m : Nat) : List Nat := if m = 0 then [] else (m % monoBase) :: monoVars (m / monoBase)
def isLinMono (m : Nat) : Bool := 0 < m && m < monoBase
def term (c : Int) (m : Nat) : Poly := if c = 0 then .nil else .cons c m .nil
def coef (p : Poly) (m : Nat) : Int := ((terms p).find? (·.2 == m)).map (·.1) |>.getD 0
def pvars (p : Poly) : List Nat := ((terms p).flatMap (monoVars ·.2)).eraseDups
def quadVars (p : Poly) : List Nat := (((terms p).filter (monoBase ≤ ·.2)).flatMap (monoVars ·.2)).eraseDups
def linVars (p : Poly) : List Nat := ((terms p).filter (isLinMono ·.2)).map (·.2)
def content (p : Poly) : Nat := (terms p).foldl (fun g t => Nat.gcd g t.1.natAbs) 0
def pfilter (f : Int → Nat → Bool) : Poly → Poly
  | .nil => .nil
  | .cons c m p => if f c m then .cons c m (pfilter f p) else pfilter f p
/-- The terms without `v`, and the cofactor of `v`. -/
def split1 (v : Nat) (p : Poly) : Poly × Poly := p.splitVar v
def psubst (asg : List (Nat × Int)) (p : Poly) : Poly := if asg.isEmpty then p else p.subst asg
/-- Coefficients reduced to the centred residues. -/
def centre (m : Int) : Poly → Poly
  | .nil => .nil
  | .cons c n p =>
    if m = 0 then .cons c n p else
    let r := c % m
    let r := if 2 * r > m then r - m else r
    if r = 0 then centre m p else .cons r n (centre m p)

partial def egcd (a b : Int) : Int × Int × Int :=
  if b = 0 then (a, 1, 0) else let (g, x, y) := egcd b (a % b); (g, y, x - (a / b) * y)

/-- `x` with `b * x = a` modulo `m`. -/
def ratio (m a b : Int) : Option Int :=
  if b ≠ 0 && a % b = 0 then some (a / b) else
  if m = 0 then none else
  let (g, x, _) := egcd (b % m) m
  if g ≠ 0 && a % g = 0 then
    let r := (a / g * x) % m
    some (if 2 * r > m then r - m else r) else none

/-! ## State -/

inductive Kind where
  | quot (low : Nat)                          -- defined by a split; the fact for the low part
  | copy (zf node : Nat) (operand : Bool)   -- stands for a polynomial
  | word (node : Nat)
  deriving Inhabited

structure Opts where
  samples : Nat := 16
  lowAtomise : Nat := 6      -- low pieces with more terms become atoms
  relaxed : Bool := false    -- first pass: do not try to prove bounds
  verbose : Bool := false
  keepSpec : Bool := false   -- output words that the specification does not name are read as unsigned
  zero : List Nat := []      -- nodes that are assumed to be 0: tests of guessed carries
  /-- finds a specification of a called function for the ranges of its arguments at a call -/
  grow : Option (Nat → Side → Option (Spec × List Cmd × Final)) := none
  vectors : Bool := false    -- look for congruences between vectors of factors first
  limbs : HashSet Nat := {}  -- if given: the nodes that become atoms; factors that are linear in them do not
  plain : Bool := false      -- every factor becomes an atom as it is
  atomLo : Bool := false     -- low halves of products become atoms
  patience : Nat := 6        -- bounds that may fail before the thorough methods are given up
  keepInputs : Bool := false -- factors that are linear in input words do not become atoms
  sameRounding : Bool := false  -- equal exact values share the atom of their rounding
  lateRel : Bool := false    -- look for relations between factors at the end, too
  ends : Bool := false       -- sums of products of input words are bounded by moving the words to their ends
  signed : Bool := false     -- three further ways for signed limbs (ARITH_SIGNED)
  lpWork : Nat := 3000000    -- budget of the linear programs, in entries of rows
  lpLong : Nat := 1          -- the largest of them may run so many times as long
  deriving Inhabited

structure G where
  cx : Ctx
  st : St
  opts : Opts := {}
  cmds : Array Cmd := #[]
  nearest : List ((Poly × Nat) × Nat × Nat × Nat × Nat × Nat × Nat) := []
  fs : Array (Array Int) := #[]          -- samples of facts
  as : Array (Array Int) := #[#[]]       -- samples of atoms
  kind : Array Kind := #[.word 0]
  afact : Array Nat := #[0]
  pieces : HashMap Nat (Array (Nat × Nat × Nat)) := {}
  consts : HashMap Int Nat := {}
  splits : HashMap (Poly × Nat) Nat := {}   -- remainder modulo 2^k ↦ its low part
  byPoly : HashMap Poly Nat := {}        -- primitive polynomial ↦ atom
  rel : HashMap Nat (Poly × Nat) := {}   -- atom ↦ combination of other atoms, zero fact
  relNodes : HashMap Nat (List (Int × Nat) × Int) := {}   -- the same by originating nodes (for the next pass)
  origin : HashMap Nat Nat := {}         -- node ↦ atom made from it
  pending : List Nat := []
  low32 : HashMap Nat Nat := {}          -- node ↦ a small integer congruent to it modulo 2^32
  packed : HashMap Nat (Nat × Nat × Nat) := {}   -- node ↦ two limbs of 29 bits and the three bits between them
  callLog : Array (List Poly × List (Poly × Nat)) := #[]   -- forms of the arguments and results of each call
  lowZ : HashMap Nat Nat := {}    -- low part of a split ↦ the zero that names it
  low : HashMap (Nat × Nat) Nat := {}    -- atom, k ↦ the fact for its low k bits
  zeros : List (Poly × Nat) := []
  mults : HashMap Nat Nat := {}          -- atom ↦ the multiple of the modulus that eliminates it
  bits : HashMap Nat Nat := {}           -- atom in [0,1] ↦ the zero a^2 - a
  excl : List (Nat × Nat × Nat) := []    -- two bits and the zero a b
  extras : List Nat := []                -- facts whose ranges say more than their polynomials
  index : HashMap Nat Int := {}          -- weight of an atom in the element it is a limb of
  made : HashSet Nat := {}               -- operands that have their final form
  used : HashSet Nat := {}               -- operands that have been multiplied
  seen : HashMap Nat Nat := {}           -- product ↦ number of operands looked at
  sumDef : HashMap Nat Nat := {}         -- atom ↦ bounded sum in which it is the heaviest
  cutLog : List (Nat × Nat) := []        -- node at which a fact was first cut inside a word, fact
  aux : HashMap (List Nat) Nat := {}     -- facts ↦ atom that tells whether their sum is positive
  lpFail : HashSet (Poly × Int × List (Nat × Int) × Nat) := {}
  chains : List (Nat × List Nat) := []   -- top words whose ranges were found by cases, and the atoms of the cases
  extraBy : HashMap Nat (List Nat) := {}  -- bounded sums by their newest atom
  chainBy : HashMap Nat Nat := {}        -- atom of a case distinction ↦ top word
  lowAtom : HashMap Nat Nat := {}        -- low piece ↦ the zero (piece - its atom)
  relB : HashMap Nat (Poly × Nat) := {}  -- relations between factors of different products, for bounds only
  nLP : Nat := 0
  lpUsed : Nat := 0
  limbAtoms : HashSet Nat := {}
  given : HashMap Poly Nat := {}         -- assumed sums of input words
  basis : HashMap Nat (Array (Nat × Poly × Poly)) := {}
  vals : Array (Nat → W) := #[]         -- samples of nodes
  grid : HashMap Nat Nat := {}           -- node ↦ grid on which it is known as a double
  flin : HashSet Nat := {}               -- doubles with several uses that reach a factor of a product through linear steps
  flimb : HashSet Nat := {}              -- atoms in which factors of products of doubles are written
  prods : HashMap (Nat × Nat) Nat := {}
  unrounded : HashSet Nat := {}
  grown : Array (Nat × Spec × List Cmd × Final) := #[]
  log : Array String := #[]
  nRef : Nat := 0
  nFail : Nat := 0
  nSteps : Nat := 0
  deriving Inhabited

abbrev M := EStateM String G

def say (s : String) : M Unit := do
  if (← get).opts.verbose then dbgTrace (s.take 300).toString fun _ => pure ()
  modify fun g => { g with log := g.log.push s }
def trace (s : Unit → M String) : M Unit := do
  if (← get).opts.verbose then let t ← s (); dbgTrace t fun _ => pure ()
def ns : M Nat := return (← get).opts.samples

def emit (c : Cmd) : M Unit := do
  let g ← get
  let st := g.st
  match step g.cx st c with
  | some s => modify fun g => { g with st := s, cmds := g.cmds.push c }
  | none => throw s!"refused at node {st.cur}: {(toString (repr c)).take 300} on {(toString (repr st.body.head?)).take 300}"

def fact (i : Nat) : M Fact := do
  match (← get).st.facts.get i with
  | some f => pure f
  | none => throw s!"no fact {i}"
def arng (a : Nat) : M Rng := return ((← get).st.atoms.get a).getD default
def prange (p : Poly) : M Rng := return (p.range (← get).st.atoms).getD ⟨-(pow2 4000), pow2 4000⟩
def smp (i : Nat) : M (Array Int) := return (← get).fs[i]!
def pushS (v : Array Int) : M Nat := modifyGet fun g => (g.fs.size, { g with fs := g.fs.push v })
def pushAtom (k : Kind) (v : Array Int) (f : Nat) : M Nat :=
  modifyGet fun g => (g.as.size, { g with as := g.as.push v, kind := g.kind.push k, afact := g.afact.push f })

def evalP (p : Poly) : M (Array Int) := do
  let g ← get
  let mut r := Array.replicate g.opts.samples (0 : Int)
  for (c, m) in terms p do
    let vs := monoVars m
    r := r.mapIdx fun s x => x + vs.foldl (fun a v => a * g.as[v]![s]!) c
  pure r

def fLin (c0 : Int) (l : Lin) : M Nat := do
  match c0, l with
  | 0, [(1, i)] => pure i
  | _, _ =>
    if l.isEmpty then if let some i := (← get).consts[c0]? then return i
    let mut v := Array.replicate (← ns) c0
    let mut sz := 0
    for (c, i) in l do
      v := Array.zipWith (fun x y => x + c * y) v (← smp i)
      sz := sz + psize (← fact i).p
    emit (.lin c0 l (sz ≤ 12 && l.length > 1))
    let i ← pushS v
    if l.isEmpty then modify fun g => { g with consts := g.consts.insert c0 i }
    pure i

def fMul (i j : Nat) : M Nat := do
  emit (.mul i j); pushS (Array.zipWith (· * ·) (← smp i) (← smp j))

def fDiv (i : Nat) (d : Int) : M Nat := do
  if d = 1 then return i
  emit (.div i d); pushS ((← smp i).map (· / d))

/-- Narrows the range of a fact by replacing all rounded values by the exact ones and the errors. -/
def unround (i : Nat) : M Unit := do
  if (← get).grid.isEmpty || (← get).unrounded.contains i then return
  modify fun g => { g with unrounded := g.unrounded.insert i }
  let mut p := (← fact i).p
  let mut k : Int := 1
  let mut l : Lin := []
  for _ in [0:400] do
    let g ← get
    let some (a, e) := (linVars p).foldl (fun (r : Option (Nat × Nat)) a => match g.kind[a]! with
      | .quot e => if ((g.st.facts.get e).any (·.r.lo < 0)) && r.all (·.1 < a) then some (a, e) else r
      | _ => r) none | break
    let q := (← fact e).p
    let d := (coef q a).natAbs
    if d = 0 then break
    let m : Int := d / Nat.gcd d (coef p a).natAbs
    if m ≠ 1 then p := p.scale m; k := k * m; l := l.map fun (c, j) => (c * m, j)
    let c := -(coef p a / coef q a)
    p := p.addMul c q
    l := (c, e) :: l
  if !l.isEmpty then emit (.refine i k l)

def twoValued (a : Nat) : M Bool := do let r ← arng a; pure (r.hi - r.lo ≤ 1)

/-- The atoms of the polynomials, if they are at most three and take two values each. -/
def smallAtoms (ps : List Poly) : M (Option (List Nat)) := do
  if ps.any (psize · > 8) then return none
  let vs := (ps.flatMap pvars).eraseDups
  if vs.length ≤ 3 && (← vs.allM twoValued) then pure (some vs) else pure none

/-- The multilinear polynomial in two-valued atoms with given values. -/
partial def interp (vs : List Nat) (asg : List (Nat × Int)) (f : List (Nat × Int) → M Poly) : M Poly := do
  match vs with
  | [] => f asg
  | a :: r =>
    let g ← arng a
    let p0 ← interp r ((a, g.lo) :: asg) f
    if g.hi = g.lo then return p0
    let p1 ← interp r ((a, g.lo + 1) :: asg) f
    pure (p0.add (((Poly.var a).sub (.const g.lo)).mul (p1.sub p0)))

/-- A fact for any polynomial. -/
def polyFact (p : Poly) : M Nat := do
  let mut l : Lin := []
  let mut c0 := 0
  for (c, m) in terms p do
    match monoVars m with
    | [] => c0 := c
    | v :: vs =>
      let mut f := (← get).afact[v]!
      for w in vs do f ← fMul f (← get).afact[w]!
      l := (c, f) :: l
  let i ← fLin c0 l
  if l.length > 1 then
    if let some vs ← smallAtoms [p] then
      emit (.refineCases i vs (List.replicate 8 [(1, [])]))
  pure i

def mapConst (vs : List Nat) (p : Poly) (f : Int → Int) : M Poly :=
  interp vs [] fun asg => pure (.const (f ((p.subst asg).isConst.getD 0)))

/-- `F = L + 2^k H`; returns `(H, L)`. -/
def splitFact (i k : Nat) : M (Nat × Nat) := do
  unround i
  let f ← fact i
  let K := pow2 k
  if f.r.lo / K = f.r.hi / K then
    let c := f.r.lo / K
    return (← fLin c [], ← fLin (-c * K) [(1, i)])
  if let some vs ← smallAtoms [f.p] then
    if (terms f.p).all (fun t => (monoVars t.2).eraseDups.length == (monoVars t.2).length) then
      return (← polyFact (← mapConst vs f.p (· / K)), ← polyFact (← mapConst vs f.p (· % K)))
  let rem := pfilter (fun c _ => c % K ≠ 0) f.p
  let rem := if psize rem ≤ 4 && (terms rem).any (fun t => t.2 ≠ 0 && t.1.natAbs > K.natAbs) then centre K rem else rem
  if psize rem ≤ 4 && (quadVars rem).isEmpty then
    let r ← prange rem
    if r.lo / K = r.hi / K then
      let l ← polyFact (rem.sub (.const (r.lo / K * K)))
      let fl ← fact l
      if fl.r.within 0 (K - 1) then
        return (← fDiv (← fLin 0 [(1, i), (-1, l)]) K, l)
  let rem2 := centre K f.p
  if psize rem2 ≤ 4 && (quadVars rem2).isEmpty then
    let r ← prange rem2
    if r.lo / K = r.hi / K then
      let l ← polyFact (rem2.sub (.const (r.lo / K * K)))
      if (← fact l).r.within 0 (K - 1) then return (← fDiv (← fLin 0 [(1, i), (-1, l)]) K, l)
  if let some l := (← get).splits[(rem2, k)]? then return (← fDiv (← fLin 0 [(1, i), (-1, l)]) K, l)
  let g ← get
  if psize rem ≤ 4 && (quadVars rem).isEmpty && (linVars rem).any (fun a => g.low.contains (a, k)) then
    let ts := (terms rem).filter (·.2 ≠ 0) |>.map fun t => (t.1, g.low.getD (t.2, k) g.afact[t.2]!)
    let mut r := Rng.pt (coef rem 0)
    for (c, j) in ts do r := r.add ((← fact j).r.scale c)
    if r.lo / K = r.hi / K then
      let l ← fLin (coef rem 0 - r.lo / K * K) ts
      if (← fact l).r.within 0 (K - 1) then
        return (← fDiv (← fLin 0 [(1, i), (-1, l)]) K, l)
  emit (.split i k)
  let v ← smp i
  let h ← pushS (v.map (· / K))
  let l ← pushS (v.map (· % K))
  if let .cons 1 a .nil := f.p then if isLinMono a then modify fun g => { g with low := g.low.insert (a, k) l }
  modify fun g => { g with splits := g.splits.insert (rem2, k) l }
  let _ ← pushAtom (.quot l) (v.map (· / K)) h
  pure (h, l)

def inf : Nat := 100000

def cutAt (i k : Nat) : M Unit := do
  if k = 0 || k = inf then return
  let ps := (← get).pieces.getD i #[(0, inf, i)]
  match ps.findIdx? (fun p => p.1 < k && k < p.2.1) with
  | none => pure ()
  | some t =>
    let (a, b, f) := ps[t]!
    if ps.size = 1 && k < 64 then modify fun g => { g with cutLog := (g.st.cur, i) :: g.cutLog }
    let (h, l) ← splitFact f (k - a)
    let ps := (ps.extract 0 t).push (a, k, l) |>.push (k, b, h) |>.append (ps.extract (t + 1) ps.size)
    modify fun g => { g with pieces := g.pieces.insert i ps }

/-- Bits `a .. b-1` of the integer `F_i` (`b = inf`: all from `a` on). -/
def sliceF (i a b : Nat) : M Nat := do
  if a = b then return ← fLin 0 []
  cutAt i a; cutAt i b
  let ps := (← get).pieces.getD i #[(0, inf, i)]
  if a = 0 && b = inf then return i
  fLin 0 ((ps.toList.filter fun p => a ≤ p.1 && p.2.1 ≤ b).map fun p => (pow2 (p.1 - a), p.2.2))

def atomise (i node : Nat) (operand : Bool) : M (Nat × Nat × Nat) := do
  emit (.atomise i)
  let v ← smp i
  let f ← pushS v
  let z ← pushS (v.map fun _ => 0)
  let a ← pushAtom (.copy z node operand) v f
  pure (a, f, z)

def defOf (a : Nat) : M (Option (Poly × Nat × Bool)) := do
  match (← get).kind[a]! with
  | .copy z _ o => pure (some ((← fact z).p.add (.var a), z, o))
  | _ => pure none

/-- Replaces atoms that stand for polynomials, in linear position, newest first; returns the rest and the zeros used. -/
partial def expandLin (m : Int) (p : Poly) (only : Bool → Bool) (acc : Cof := []) : M (Poly × Cof) := do
  let mut best := 0
  for v in linVars p do
    if v > best then
      if let .copy _ _ o := (← get).kind[v]! then if only o then best := v
  if best = 0 then return (p, acc)
  let some (_, z, _) ← defOf best | throw "expandLin"
  let c := coef p best
  expandLin m (centre m (p.addMul c (← fact z).p)) only ((.const c, z) :: acc)

/-- A zero fact for a polynomial that vanishes when operand atoms are expanded. -/
def zeroByDefs (p : Poly) : M (Option Nat) := do
  let (r, cs) ← expandLin 0 p id
  if r != .nil then return none
  some <$> fLin 0 (cs.map fun (c, z) => (-(c.isConst.getD 0), z))

def atomNode (a : Nat) : M (Option Nat) := do
  match (← get).kind[a]! with
  | .copy _ n _ => pure (some n)
  | .word n => pure (some n)
  | _ => pure none

def setRel (a : Nat) (q : Poly) : M Bool := do
  let some z ← zeroByDefs (q.sub (.var a)) | return false
  let z ← if (← fact z).p == q.sub (.var a) then pure z else return false
  modify fun g => { g with rel := g.rel.insert a (q, z) }
  let some n ← atomNode a | return true
  let mut l := []
  for (c, m) in terms q do
    if m ≠ 0 then
      let some k ← atomNode m | return true
      l := (c, k) :: l
  modify fun g => { g with relNodes := g.relNodes.insert n (l, coef q 0) }
  pure true

/-- Finds operand atoms that are small integer combinations of the others. -/
def relations (atoms : List Nat) : M Unit := do
  let mut ds : Array (Nat × Poly) := #[]
  for a in atoms do
    if !(← get).rel.contains a then ds := ds.push (a, (← expandLin 0 (.var a) id).1)
  let key := fun (d : Nat × Poly) => (psize d.2, (terms d.2).foldl (fun x t => if t.2 = 0 then x else max x t.1.natAbs) 0, d.1)
  let sorted := ds.qsort fun x y => let a := key x; let b := key y
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let mut basis : Array (Nat × Poly × Poly) := #[]
  for (a, d) in sorted do
    let mut v := d
    let mut e := Poly.var a
    for (piv, w, f) in basis do
      let c := coef v piv
      if c ≠ 0 then
        let k := coef w piv
        let g : Int := Int.gcd c k
        v := (v.scale (k / g)).addMul (-(c / g)) w
        e := (e.scale (k / g)).addMul (-(c / g)) f
        let d : Int := Nat.gcd (content v) (content e)
        if d > 1 then v := v.divBy d; e := e.divBy d
    match v.isConst with
    | some c0 =>
      let g : Int := Nat.gcd (content e) c0.natAbs
      let e' := (e.sub (.const c0)).divBy g
      let k := coef e' a
      if (k = 1 || k = -1) && (terms e').all (fun t => t.2 = 0 || t.1.natAbs ≤ 64) && (← defOf a).isSome then
        let _ ← setRel a ((Poly.var a).addMul (-k) e')
    | none =>
      match v with
      | .cons _ m _ => basis := basis.push (m, v, e)
      | .nil => pure ()

end NistP.Arith.Hint
