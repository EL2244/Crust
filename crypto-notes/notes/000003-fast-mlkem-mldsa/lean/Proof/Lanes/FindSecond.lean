import Proof.Lanes.Second
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeSet
/-!
# The search for the commands of the second pass (not trusted)

Forms modulo q are tracked by their values at a few points. A first walk matches the findings of the first pass
with the lines of the claim; a backward walk drops what no result needs; a last one allocates places in the table.
-/
namespace PQ.Lanes.Second
open Isa Std

instance : Hashable Step := ⟨fun s => s.ctorIdx.toUInt64⟩

abbrev FP := Array Nat

def mix (a : UInt64) : UInt64 :=
  let a := (a ^^^ (a >>> 30)) * 0xbf58476d1ce4e5b9
  let a := (a ^^^ (a >>> 27)) * 0x94d049bb133111eb
  a ^^^ (a >>> 31)

def points : Nat := 7
def FP.unit (q v : Nat) : FP := (Array.range points).map fun r => (mix (mix (v * 8 + r + 1).toUInt64)).toNat % q
def FP.const (c : Nat) : FP := .replicate points c
def FP.mulAdd (q m : Nat) (a b : FP) : FP := a.zipWith (fun x y => (m * x + y) % q) b

partial def powMod (a e q : Nat) : Nat := if e = 0 then 1 % q else
  let h := powMod (a * a % q) (e / 2) q; if e % 2 = 1 then a * h % q else h
def invMod (a q : Nat) : Nat := powMod a (q - 2) q

/-- The first nonzero entry, and the values divided by it. -/
def FP.norm (q : Nat) (a : FP) : Nat × FP :=
  match a.find? (· != 0) with
  | some x => let i := invMod x q; (x, a.map (· * i % q))
  | none => (0, a)

def tsList : Ts → List (Int × Nat)
  | .nil => []
  | .cons c k _ _ r => (c, k) :: tsList r

abbrev XKey := Nat × Int × List (Int × Nat)
def xkey (x : Xf) : XKey := let x := x.over 0; (x.s, x.c, tsList x.ts)
/-- The terms up to a common factor, and the first coefficient. -/
def shape (x : Xf) : List (Int × Nat) × Int :=
  let l := tsList x.ts
  let g : Int := Int.ofNat (l.foldl (fun g t => Nat.gcd g t.1.natAbs) 0)
  let f := (l.headD (1, 0)).1
  let g := if f < 0 then -g else g
  (l.map fun t => (t.1 / g, t.2), f)

def inVars (x : Xf) : Bool := (tsList x.ts).all (·.2 % 2 == 1)

def sortZ (z : Zs) : Zs := (z.toArray.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1).toList

/-- What the search knows of a name, and the entry of the table that says so. -/
structure Kn where
  x : Xf
  q : Option FP := none
  rg : Option (Int × Int) := none
  z : Option Zs := none
  e : Option Nat := none
  ze : Option Nat := none     -- of a verdict: the entry with its conditions
  plain : Bool := false       -- x is the name itself
  deriving Inhabited

def Kn.zeros (k : Kn) : Option Zs := Mean.zeros ⟨k.x, none, none, k.z⟩

/-! Needs, as bit flags: 1 exact form, 2 residue, 4 range, 8 conditions, 16 the item. -/
abbrev Deps := List (Option Nat × Nat)

inductive Stream where
  | none | line (i : Nat) | define (i : Nat) | pre (i : Nat) | found | post
  deriving Inhabited, BEq

structure Ev where
  stream : Stream
  out : Option Nat := none
  /-- An update in place: the entry that it changes, and the needs that it serves. -/
  over : Option (Nat × Nat) := none
  deps : Nat → Deps := fun _ => []
  make : Nat → (Option Nat → Path) → Path → Act
  deriving Inhabited

inductive ArgKey where
  | x (k : XKey)
  | q (f : FP)
  deriving BEq, Hashable

structure Fs where
  C : Claim
  P : Par
  nIn : Nat
  off : HashSet Nat
  solve : Bool := false
  next : Nat := 0
  evs : Array Ev := #[]
  use : Array Kn := #[]
  defs : Array Kn := #[]
  lineE : Array (Option Nat) := #[]
  keys : HashMap Nat Kn := {}
  ones : HashMap Nat (Nat × Zs) := {}
  lows : HashMap Nat (Nat × Nat × Xf) := {}
  twists : HashMap (Nat × Nat) Nat := {}
  byX : HashMap (List (Int × Nat)) (List Nat) := {}
  byQ : HashMap FP Nat := {}
  byRed : HashMap FP (Nat × Nat) := {}
  byMul : HashMap (FP × FP) (Nat × Nat × Nat) := {}
  byFn : HashMap (Nat × List ArgKey) (Nat × List Nat) := {}
  fns : HashMap (List Step × List Nat) (Nat × Option Nat) := {}
  byAny : HashMap Zs (Nat × List Nat) := {}
  cuts : HashSet Nat := {}
  met : HashSet Nat := {}
  targets : HashMap Nat (List (Int × Int)) := {}
  why : HashMap Nat String := {}
  fails : Array String := #[]
  deriving Inhabited

def parOf (q : Nat) : Par := let h := if q < 2 ^ 12 then 32 else 56; ⟨q, h, 2 ^ (2 * h - q.log2 - 3)⟩

namespace Fs

def q (S : Fs) : Nat := S.P.q
def fresh (S : Fs) : Nat × Fs := (S.next, { S with next := S.next + 1 })
def emit (S : Fs) (e : Ev) : Fs := { S with evs := S.evs.push e }
def unitVar (S : Fs) (v : Nat) : Kn := { x := .unit (nameV v), q := some (FP.unit S.q v), plain := true }
def var (S : Fs) (v : Nat) : Kn := S.use.getD v (S.unitVar v)
def key (S : Fs) (k : Nat) : Kn := S.keys.getD k { x := .unit (nameK k), plain := true }

def linX (S : Fs) (a : Lin) : Xf := a.terms.foldr (fun t r => Xf.mulAdd t.1 (S.var t.2).x r) (.const a.c)
def sumQ (S : Fs) (c : Nat) (l : List (Nat × Option FP)) : Option FP :=
  l.foldlM (fun r t => if t.1 = 0 then some r else t.2.map (FP.mulAdd S.q t.1 · r)) (FP.const c)
def linQ (S : Fs) (a : Lin) : Option FP := S.sumQ (res S.P a.c) (a.terms.map fun t => (res S.P t.1, (S.var t.2).q))
def valQ (S : Fs) (v : Val) : Option FP :=
  let i := inv2 S.P v.s
  S.sumQ (res S.P v.c * i % S.q) ((tsList v.ts).map fun t => (res S.P t.1 * i % S.q, (S.key t.2).q))
def valX (S : Fs) (v : Val) : Xf := ((tsList v.ts).foldr (fun t r => Xf.mulAdd t.1 (S.key t.2).x r) (.const v.c)).over v.s
def xQ (S : Fs) (x : Xf) : Option FP :=
  let i := inv2 S.P x.s
  if inVars x then S.sumQ (res S.P x.c * i % S.q) ((tsList x.ts).map fun t => (res S.P t.1 * i % S.q, some (FP.unit S.q (t.2 / 2)))) else none

/-- The entries behind the terms of a sum, with what is read of them. -/
def refs (S : Fs) (get : Nat → Kn) (l : List (Int × Nat)) : Nat → Deps :=
  let l := l.map fun t => let k := get t.2; (k.e, k.plain, res S.P t.1 == 0)
  fun n => l.map fun (e, plain, dead) =>
    let m := (if n &&& 1 != 0 && !plain then 1 else 0) ||| (if n &&& 2 != 0 && !dead then 2 else 0)
    (if m = 0 then none else e, m)
def valRefs (S : Fs) (v : Val) : Nat → Deps := S.refs S.key (tsList v.ts)
def linRefs (S : Fs) (a : Lin) : Nat → Deps := S.refs S.var a.terms
def zRefs (S : Fs) (l : List Nat) : Deps := l.map fun v => let k := S.var v; if k.z.isSome then (k.ze, 8) else (if k.plain || k.zeros.isNone then none else k.e, 1)
def varsZ (S : Fs) (l : List Nat) : Option Zs := l.foldr (fun v r => joinZ ((S.var v).zeros <|> some (Zs.one v 0 0)) r) (some [])

end Fs

def paths (p : Option Nat → Path) (d : Deps) : List Path :=
  let l := d.map fun x => p x.1
  l

def trim (l : List Path) : List Path := (l.reverse.dropWhile (· == .here)).reverse

def argKeys (S : Fs) (g : Nat) (ks : List Kn) : Option (List ArgKey) :=
  ks.zipIdx.mapM fun (k, i) => if periodic S.q i (S.C.small.getD g []) then k.q.map .q else some (.x (xkey k.x))

def addLine (S : Fs) (i : Nat) (l : Line) : Fs := Id.run do
  let v := S.C.free + i
  let u := S.unitVar v
  let keep (S : Fs) : Fs :=
    let (e, S) := S.fresh
    { S.emit { stream := .line i, out := e, make := fun _ _ d => .line d } with lineE := S.lineE.push e }
  let define (S : Fs) (deps : Nat → Deps) : Nat × Fs :=
    let (e, S) := S.fresh
    (e, S.emit { stream := .define i, out := e, deps, make := fun n p d => .define (trim (paths p (deps n))) (n &&& 1 != 0) (n &&& 2 != 0) d })
  match l with
  | .lin a exact cut =>
    let x := if exact then S.linX a else u.x
    let dq := S.linQ a
    let (e, S) := define S (S.linRefs a)
    let d : Kn := { x, q := dq, e, plain := !exact }
    let cut := cut && !S.off.contains v
    let mut S := { S with lineE := S.lineE.push none, defs := S.defs.push d, use := S.use.push (if cut then u else d) }
    S := S.emit { stream := .line i, make := fun _ _ _ => .skipLine }
    if exact then S := { S with byX := S.byX.alter (shape x).1 fun o => some (o.getD [] ++ [v]) }
    if cut then
      S := { S with cuts := S.cuts.insert v }
      if let some f := dq then
        let n := f.norm S.q
        if n.1 != 0 then S := { S with byQ := S.byQ.insertIfNew n.2 v }
    return S
  | .mul a b =>
    let mut S := keep S
    if let (some fa, some fb) := ((S.var a).q, (S.var b).q) then
      S := { S with byMul := S.byMul.insertIfNew ((fa.norm S.q).2, (fb.norm S.q).2) (v, a, b) }
    return { S with use := S.use.push u, defs := S.defs.push u }
  | .red a =>
    let r := S.linRefs ⟨0, [(1, a)]⟩
    let (e, S) := define S fun n => r (n &&& 2)
    let d : Kn := { u with q := (S.var a).q, e }
    let mut S := keep S
    if let some f := d.q then S := { S with byRed := S.byRed.insertIfNew f (v, a) }
    return { S with use := S.use.push d, defs := S.defs.push d }
  | .fn g args =>
    let steps := S.C.small.getD g []
    let mut S := S
    let mut u := u
    if let (true, some (.lin a), some (w, le)) := (S.solve, steps.getLast?, S.fns[(steps.dropLast, args)]?) then
      if let some l := lastTerms args (args.length + steps.length - 2) w a.terms then
        let r := S.linRefs ⟨a.c, l⟩
        let (e, S') := S.fresh
        S := S'.emit { stream := .define i, out := e, deps := fun n => (le, 16) :: r n, make := fun n p d => .unfold (p le) (trim (paths p (r n))) d }
        u := { x := S.linX ⟨a.c, l⟩, q := S.linQ ⟨a.c, l⟩, e }
    S := keep S
    S := { S with fns := S.fns.insert (steps, args) (v, S.lineE.back!) }
    if let some k := argKeys S g (args.map S.var) then S := { S with byFn := S.byFn.insertIfNew (g, k) (v, args) }
    return { S with use := S.use.push u, defs := S.defs.push u }
  | .any l =>
    let r := S.zRefs l
    let (e, S) := define S fun _ => r
    let z := S.varsZ l
    let mut S := keep S
    if let some z := z then S := { S with byAny := S.byAny.insertIfNew (sortZ z) (v, l) }
    -- the entry serves the conditions only: as a term the variable stands for itself
    return { S with use := S.use.push { u with z, ze := e }, defs := S.defs.push u }

/-- Gives the anchor the name of a variable, where one fits. -/
def rename (S : Fs) (k : Nat) : Fs := Id.run do
  let mut S := S
  let mut a := S.key k
  let some e0 := a.e | return S
  let mut e := e0
  let mut named := false
  if !a.plain then
    let (sh, f) := shape a.x
    if let some v := (S.byX.getD sh []).find? S.cuts.contains then
      let d := S.defs[v]!
      let num := f * 2 ^ d.x.s
      let den := (shape d.x).2 * 2 ^ a.x.s
      if !sh.isEmpty && num % den == 0 then
        let m := num / den
        let x := (Xf.mulAdd m (.unit (nameV v)) (Xf.mulAdd (-m) d.x a.x)).over 0
        let (e', S') := S.fresh
        let src := e
        S := S'.emit { stream := .none, out := e', over := (src, 3), deps := fun n => [(src, 1 ||| (n &&& 12)), (d.e, 1)],
                       make := fun _ p t => .nameX t k (p d.e) v m }
        a := { a with x, q := S.xQ x, e := e' }; e := e'; named := true
        S := { S with met := S.met.insert v }
  if !named then
    if let some f := a.q then
      let n := f.norm S.q
      if let some v := S.byQ[n.2]? then
        let d := S.defs[v]!
        let m := n.1 * invMod (d.q.get!.norm S.q).1 S.q % S.q
        let (e', S') := S.fresh
        let src := e
        S := S'.emit { stream := .none, out := e', over := (src, 2), deps := fun n => [(src, n), (d.e, 2)],
                       make := fun _ p t => .nameQ t k (p d.e) v m }
        a := { a with q := some (FP.mulAdd S.q m (FP.unit S.q v) (.const 0)), e := e' }; e := e'
        S := { S with met := S.met.insert v }
  if let (some f, some r) := (a.q, a.rg) then
    if let some (v, t) := S.byRed[f]? then
      if 0 ≤ r.1 && r.2 < S.q && a.x != .unit (nameV v) then
        let (e', S') := S.fresh
        let src := e
        let le := S.lineE[v - S.C.free]!
        let te := (S.var t).e
        S := S'.emit { stream := .none, out := e', over := (src, 1), deps := fun _ => [(src, 6), (le, 16), (te, 2)],
                       make := fun _ p d => .nameRed d k (p le) (p te) }
        a := { a with x := .unit (nameV v), plain := false, z := none, e := e' }; e := e'
  if a.z.isNone then
    if let (0, [(c, n)]) := (a.x.s, tsList a.x.ts) then
      if let some (oe, z) := (if n % 2 == 0 && c == -a.x.c && c != 0 then S.ones[n / 2]? else none) then
        let (e', S') := S.fresh
        let (src, d) := (e, a.x.c)
        S := S'.emit { stream := .none, out := e', over := (src, 8), deps := fun n => [(src, 1 ||| (n &&& 6)), (oe, 16)],
                       make := fun _ p t => .flip t k (p oe) d }
        a := { a with z := some z, e := e' }; e := e'
  if let (some z, some r) := (a.z, a.rg) then
    if let some (v, l) := S.byAny[sortZ z]? then
      let pos := 0 ≤ r.1 && r.2 ≤ 1
      let x : Xf := ⟨0, 0, .cons (if pos then 1 else -1) (nameV v) 0 0 .nil⟩
      if (pos || -1 ≤ r.1 && r.2 ≤ 0) && a.x != x then
        let (e', S') := S.fresh
        let src := e
        let le := S.lineE[v - S.C.free]!
        let zs := S.zRefs l
        S := S'.emit { stream := .none, out := e', over := (src, 3), deps := fun _ => (src, 12) :: (le, 16) :: zs,
                       make := fun _ p t => .nameAny t k (p le) (trim (paths p zs)) }
        a := { a with x, plain := false, q := S.xQ x, e := e' }
  return { S with keys := S.keys.insert k a }

def addPre (S : Fs) (i : Nat) (f : Fact) : Fs :=
  let go (f : Field) (a : Lin) (exact : Bool) : Fs :=
    let (e, S) := S.fresh
    let r := S.linRefs a
    let deps := fun n => r (if exact then n else n &&& 2)
    let k := f.key f.word
    let S := S.emit { stream := .pre i, out := e, deps, make := fun n p d => .pre (trim (paths p (deps n))) d }
    { S with keys := S.keys.insert k { x := if exact then S.linX a else .unit (nameK k), q := S.linQ a, e, plain := !exact } }
  match f with
  | .is f v => go f ⟨0, [(1, v)]⟩ true
  | .cong f a => go f a false
  | _ => S.emit { stream := .pre i, make := fun _ _ _ => .skipPre }

def Fs.init (C : Claim) (nIn : Nat) (off : HashSet Nat := {}) (solve := false) : Fs := Id.run do
  let mut S : Fs := { C, P := parOf C.q, nIn, off, solve }
  S := { S with use := (Array.range C.free).map S.unitVar, defs := (Array.range C.free).map S.unitVar }
  for (l, i) in C.lines.zipIdx do S := addLine S i l
  for (f, i) in C.pre.zipIdx do S := addPre S i f
  for p in C.post do
    if let .within _ l := p then
      for t in l do S := { S with targets := S.targets.alter t.1 fun o => some (t.2 :: o.getD []) }
  return S

def showKey (k : Nat) : String := s!"node {k / 16384} bits {k / 256 % 64}+{k / 2 % 128}{if k % 2 == 1 then "s" else "u"}"

def findWhy (S : Fs) (c : Cond) : Option (Zs × Deps × ((Option Nat → Path) → Why)) := do
  let x := S.valX c.v
  let r := S.valRefs c.v 1
  let (sh, f) := shape x
  if sh.isEmpty then
    return ([], r, fun p => ⟨paths p r, .here, 0, 0, 0, 0, false⟩)
  let direct : List (Nat × Kn) := match sh with
    | [(_, n)] => if n % 2 == 1 then [(n / 2, S.unitVar (n / 2))] else []
    | _ => []
  let cands := direct ++ (S.byX.getD sh []).map fun v => (v, S.defs[v]!)
  let tries := cands.filterMap fun (v, d) =>
    let num := f * 2 ^ d.x.s
    let den := (shape d.x).2 * 2 ^ x.s
    if num % den != 0 then none else
    let m := num / den
    let t := Xf.mulAdd (-m) d.x x
    let said := solve t.c (m * p2 t.s) (c.lo * p2 t.s) (c.hi * p2 t.s)
    let known := solve t.c (m * p2 t.s) (c.v.lo * p2 t.s) (c.v.hi * p2 t.s)
    let ok (w : Int × Int) := max said.1 known.1 == max w.1 known.1 && min said.2 known.2 == min w.2 known.2
    some (v, d, m, ((S.targets.getD v []).find? ok), ok (0, 0), said)
  let (v, d, m, w) ← (tries.findSome? fun (v, d, m, t, _, _) => t.map (v, d, m, ·)) <|>
    (tries.findSome? fun (v, d, m, _, z, _) => if z then some (v, d, m, ((0, 0) : Int × Int)) else none) <|>
    tries.head?.map fun (v, d, m, _, _, s) => (v, d, m, s)
  let u := S.var v
  if w == (0, 0) && u.z.isSome then
    return (u.z.get!, (u.ze, 8) :: r, fun p => ⟨paths p r, p u.ze, v, m, 0, 0, true⟩)
  -- a variable that stands for a multiple of another is zero when the other is
  if w == (0, 0) && !u.plain && u.zeros.isSome && u.zeros != some (Zs.one v 0 0) then
    return (u.zeros.get!, (u.e, 1) :: r, fun p => ⟨paths p r, p u.e, v, m, 0, 0, true⟩)
  let de := if d.plain then none else d.e
  return (.one v w.1 w.2, (de, 1) :: r, fun p => ⟨paths p r, p de, v, m, w.1, w.2, false⟩)

def findWhys (S : Fs) (cs : List Cond) : Option (Zs × Deps × ((Option Nat → Path) → List Why)) := do
  let l ← cs.mapM (findWhy S)
  return (l.foldr (fun x r => x.1.join r) [], l.flatMap (·.2.1), fun p => l.map (·.2.2 p))

def skip (S : Fs) (k : Nat) (why : String) : Fs :=
  { S.emit { stream := .found, make := fun _ _ _ => .skipFound } with why := S.why.insert k why }

/-- Fields of which nothing is known are differences of low parts. -/
def lowParts (S : Fs) (v : Val) : Fs := (tsList v.ts).foldl (init := S) fun S (_, k) =>
  let (n, lo, len) := (k / 16384, k / 256 % 64, k / 2 % 128)
  if !S.solve || lo == 0 || k % 2 == 1 || n < S.nIn || S.keys.contains k then S else
  let (a, b) := (S.key (key n 0 (lo + len) false), S.key (key n 0 lo false))
  let (ae, be) := (if a.plain then none else a.e, if b.plain then none else b.e)
  let (e, S) := S.fresh
  { S.emit { stream := .none, out := e, deps := fun _ => [(ae, 1), (be, 1)], make := fun _ p t => .field n lo len (p ae) (p be) t } with
    keys := S.keys.insert k { x := (Xf.mulAdd (-1) b.x a.x).over lo, e } }

/-- The anchor is `x` modulo `m`. -/
def setModulo (S : Fs) (k m : Nat) (x : Xf) (q : Option FP) (deps : Nat → Deps) (make : Path → (Option Nat → Path) → Nat → Path → Act) : Fs :=
  let S := if m == 0 then lowParts S (.one k 0 0) else S
  let a := S.key k
  let (e, S) := S.fresh
  let ev (d : Nat → Deps) : Ev := { stream := .found, out := e, deps := d, make := fun _ p t => make (p a.e) p m.log2 t }
  if m == 0 then
    let S := { S.emit (ev fun n => (a.e, n &&& 12) :: deps n) with keys := S.keys.insert k { a with x, q, e, plain := false } }
    -- an earlier form of the anchor tells what one of its terms is
    let d := Xf.mulAdd (-1) x a.x
    let free := (tsList d.ts).filter fun t => t.2 % 2 == 0 && t.2 != nameK k && !S.keys.contains (t.2 / 2) && t.1.natAbs == 2 ^ t.1.natAbs.log2
    match (if S.solve && !a.plain then (free.mergeSort fun u v => u.1.natAbs ≤ v.1.natAbs).head? else none) with
    | some (c, n) =>
      let (e', S) := S.fresh
      let y := (solved a.x x (n / 2) (c < 0) c.natAbs.log2).mean n default
      let S := S.emit { stream := .none, out := e', deps := fun _ => [(a.e, 1), (e, 1)],
                        make := fun _ p t => .solve (p a.e) (p e) k (n / 2) (c < 0) c.natAbs.log2 t }
      rename { S with keys := S.keys.insert (n / 2) { x := y.x, e := e' } } k
    | none => rename S k
  else if m % S.q == 0 then
    rename { S.emit (ev fun n => (a.e, n &&& 13) :: deps 2) with keys := S.keys.insert k { a with q, e } } k
  else if m == 2 ^ m.log2 then { S.emit (ev fun _ => deps 1) with lows := S.lows.insert k (e, m.log2, x) }
  else skip S k s!"modulus {m}"

def Fs.push (S : Fs) : Found → Fs
  | .val k v =>
    let S := lowParts S v
    let l := tsList v.ts
    let reduced := l.any fun t => res S.P t.1 == 0 && !inVars (S.key t.2).x
    let size := (l.map fun t => (tsList (S.key t.2).x.ts).length).sum
    let open_ := !reduced && (size ≤ (if S.solve then 400 else 24) || size ≤ 700 && l.all fun t => inVars (S.key t.2).x) ||
      !reduced && size ≤ 400 && l.all fun t => t.1.natAbs == 2 ^ t.1.natAbs.log2 && !(S.key t.2).q.isSome || inVars (S.key t.2).x
    let a := S.key k
    let r := S.valRefs v
    let q := S.valQ v
    let (e, S) := S.fresh
    let need (n : Nat) := (if open_ then n &&& 1 else 0) ||| (if q.isSome then n &&& 2 else 0)
    let S := S.emit { stream := .found, out := e, deps := fun n => (if n &&& 8 != 0 then [(a.e, 8)] else []) ++ r (need n),
                      make := fun n p t => .val (if n &&& 8 != 0 then p a.e else .here) (if need n == 0 then [] else paths p (r (need n)))
                        (need n &&& 1 != 0) (need n &&& 2 != 0) t }
    let x := if open_ then S.valX v else .unit (nameK k)
    let S := if q.isSome then S else
      let bad := l.filter fun t => res S.P t.1 != 0 && (S.key t.2).q.isNone
      { S with why := S.why.insert k s!"its term {showKey (bad.headD default).2} has no residue: {S.why.getD (bad.headD default).2 "nothing was found of it"}" }
    rename { S with keys := S.keys.insert k { x, q, rg := (v.lo, v.hi), z := a.z, e, plain := x == .unit (nameK k) } } k
  | .mul k a b =>
    match S.valQ a, S.valQ b with
    | some fa, some fb =>
      let (na, nb) := (fa.norm S.q, fb.norm S.q)
      let hit := (S.byMul[(na.2, nb.2)]?.map (false, ·)) <|> S.byMul[(nb.2, na.2)]?.map (true, ·)
      match hit with
      | some (swap, v, va, vb) =>
        let (x, y) := if swap then (nb.1, na.1) else (na.1, nb.1)
        let (ka, kb) := (S.var va, S.var vb)
        let ma := x * invMod (ka.q.get!.norm S.q).1 S.q % S.q
        let mb := y * invMod (kb.q.get!.norm S.q).1 S.q % S.q
        let (ra, rb, le) := (S.valRefs a 2, S.valRefs b 2, S.lineE[v - S.C.free]!)
        let (e, S) := S.fresh
        let S := S.emit { stream := .found, out := e, deps := fun _ => (le, 16) :: (ka.e, 2) :: (kb.e, 2) :: ra ++ rb,
                          make := fun _ p t => .mul (p le) (p ka.e) (p kb.e) (paths p ra) (paths p rb) ma mb swap t }
        rename { S with keys := S.keys.insert k { x := .unit (nameK k), plain := true, e,
                                                  q := some (FP.mulAdd S.q (ma * mb % S.q) (FP.unit S.q v) (.const 0)) } } k
      | none => skip S k "a product that no line names"
    | _, _ => skip S k "a product with a factor that has no residue"
  | .fn k m c d g ks =>
    -- a reduced argument stands for the variable of a line red
    let as := ks.zipIdx.map fun ((v, r), i) =>
      let q := S.valQ v
      let red := if r == 0 || periodic S.q i (S.C.small.getD g []) then none else q.bind (S.byRed[·]?)
      (v, red, ({ x := match red with | some t => .unit (nameV t.1) | none => S.valX v, q } : Kn))
    match (argKeys S g (as.map (·.2.2))).bind fun a => S.byFn[(g, a)]? with
    | some (v, vs) =>
      let le := S.lineE[v - S.C.free]!
      let args := (as.zip (vs.map S.var)).zipIdx.map fun (((a, red, _), u), i) =>
        if periodic S.q i (S.C.small.getD g []) then (S.valRefs a 2, (u.e, 2), none, true) else
        match red with
        | some (w, t) => (S.valRefs a 2, ((S.var t).e, 2), S.lineE[w - S.C.free]!, false)
        | none => (S.valRefs a 1, (if u.plain then none else u.e, 1), none, false)
      let u := S.var v
      let ue := if u.plain then none else u.e
      let x := Xf.mulAdd d u.x (.const c)
      setModulo S k m x (S.xQ x) (fun _ => (le, 16) :: (ue, 1) :: args.flatMap fun (a, u, l, _) => u :: (l, 16) :: a)
        fun pa p j t => .fn pa (p le) (p ue) (args.map fun (a, u, l, r) => ⟨paths p a, p u.1, p l, r⟩) j t
    | none => skip S k s!"small function {g} of {as.map fun (v, red, a) => (repr (xkey a.x), red, a.q.isSome,
        (tsList v.ts).map fun (t : Int × Nat) => showKey t.2 ++ " " ++ S.why.getD t.2 "")}, which no line names"
  | .res k m v =>
    let r := S.valRefs v
    let n := if m == 0 then 3 else if m % S.q == 0 then 2 else 1
    setModulo S k m (S.valX v) (S.valQ v) (fun _ => r n) fun pa p j t => .res pa (paths p (r n)) j t
  | .low k j v =>
    let r := S.valRefs v 1
    let (e, S) := S.fresh
    { S.emit { stream := .found, out := e, deps := fun _ => r, make := fun _ p t => .low (paths p r) t } with
      lows := S.lows.insert k (e, j, S.valX v) }
  | .zero k cs =>
    match findWhys S cs with
    | some (z, deps, ws) =>
      let a := S.key k
      let (e, S) := S.fresh
      let S := S.emit { stream := .found, out := e, deps := fun n => (a.e, n &&& 7) :: deps, make := fun _ p t => .zero (p a.e) (ws p) t }
      rename { S with keys := S.keys.insert k { a with z := some z, e, rg := if k % 256 == 2 then some (0, 1) else a.rg } } k
    | none => skip S k s!"a condition in which no variable was found: {repr ((cs.find? fun c => (findWhy S c).isNone).map fun c => xkey (S.valX c.v))}"
  | .one k cs =>
    match findWhys S cs with
    | some (z, deps, ws) =>
      let (e, S) := S.fresh
      let S := { S.emit { stream := .found, out := e, deps := fun _ => deps, make := fun _ p t => .one (ws p) t } with
        ones := S.ones.insert k (e, z) }
      match S.byAny[sortZ z]? with
      | some (v, l) =>
        let (le, zs) := (S.lineE[v - S.C.free]!, S.zRefs l)
        let (e', S) := S.fresh
        let x : Xf := ⟨0, 1, .cons (-1) (nameV v) 0 0 .nil⟩
        { S.emit { stream := .none, out := e', deps := fun _ => (e, 16) :: (le, 16) :: zs,
                   make := fun _ p t => .nameOne (p e) (p le) (trim (paths p zs)) t } with
          keys := S.keys.insert k { x, q := S.xQ x, rg := some (0, 1), e := e' } }
      | none => { S with why := S.why.insert k s!"a verdict that no line names: {z.map fun t => (t.1, t.2.1, popAux 100000 t.2.2)}" }
    | none => skip S k s!"a condition in which no variable was found: {repr ((cs.find? fun c => (findWhy S c).isNone).map fun c => xkey (S.valX c.v))}"
  | .twist k _ _ k' =>
    let (e, S) := S.fresh
    { S.emit { stream := .found, out := e, make := fun _ _ t => .twist t } with twists := S.twists.insert (k, k') e }

def outKn (S : Fs) (outs : Array Atom) (f : Field) : Kn × Nat :=
  match outs.getD f.word (.c 0) with
  | .c w => let v := bits w.toNat f.lo f.len f.signed
    ({ x := .const v, q := some (.const (res S.P v)), rg := (v, v), plain := true }, 0)
  | .n i => (S.key (f.key i), f.key i)

def addPost (S : Fs) (outs : Array Atom) (i : Nat) (p : Fact) : Fs :=
  let go (ok : Bool) (why : Unit → String) (e : Option Nat × Nat) (fs vs : Deps) : Fs :=
    let S := if ok then S else { S with fails := S.fails.push s!"result {i}: {why ()} [{((repr p).pretty 100000).replace "\n" " " |>.take 160}]" }
    S.emit { stream := .post, deps := fun _ => e :: fs ++ vs, make := fun _ p _ => .post (p e.1) (paths p fs) (trim (paths p vs)) }
  let about (k : Nat) : String := s!"{showKey k}: {S.why.getD k (if S.keys.contains k then "" else "nothing was found of it")}"
  let xe (a : Kn) := (if a.plain then none else a.e, 1)
  let zeros (f : Field) (z : Option Zs) (vs : Deps) :=
    let (a, k) := outKn S outs f
    go (sameZ a.zeros z) (fun _ => s!"{about k}; found {repr (a.zeros.map (·.map fun t => (t.1, t.2.1, popAux 100000 t.2.2)))}")
      (if a.z.isSome then (a.e, 8) else xe a) [] vs
  match p with
  | .range f lo hi => let (a, k) := outKn S outs f; go (inRange a.rg lo hi) (fun _ => s!"{about k}; range {a.rg}") (a.e, 4) [] []
  | .is f v =>
    let (a, k) := outKn S outs f
    go (a.x.same (S.var v).x) (fun _ => s!"{about k}; it is {repr (xkey a.x)}") (xe a) [] (S.linRefs ⟨0, [(1, v)]⟩ 1)
  | .cong f l =>
    let (a, k) := outKn S outs f
    go (a.q.isSome && a.q == S.linQ l) (fun _ =>
      match a.q, S.linQ l with
      | some x, some y => if (x.norm S.q).2 == (y.norm S.q).2 then s!"off by the factor {(x.norm S.q).1 * invMod (y.norm S.q).1 S.q % S.q}" else s!"{about k}; another residue"
      | _, _ => about k) (a.e, 2) [] (S.linRefs l 2)
  | .same fs l =>
    let as := fs.map fun t => (t.1, outKn S outs t.2)
    let d := as.foldr (fun t r => Xf.mulAdd t.1 t.2.1.x r) (Xf.mulAdd (-1) (S.linX l) (.const 0))
    go d.isZero (fun _ => let l := tsList d.ts
      s!"left over: {(l.filter (·.2 % 2 == 1)).length} variables, {((l.filter (·.2 % 2 == 0)).take 3).map fun t => about (t.2 / 2)}, constant {d.c != 0}") (none, 0) (as.map fun t => xe t.2.1) (S.linRefs l 1)
  | .zero f l => zeros f (S.varsZ l) (S.zRefs l)
  | .within f l => zeros f (some (rangesZ l)) []
  | .twist f _ _ g =>
    let e := S.twists[((outKn S outs f).2, (outKn S outs g).2)]?
    go e.isSome (fun _ => "not found") (e, 16) [] []
  | .wraps f j l =>
    let (a, k) := outKn S outs f
    let test (x : Xf) := (Xf.mulAdd (-1) (S.linX l) x).multiple j
    match S.lows[k]?.filter fun t => j ≤ t.2.1 && test t.2.2 with
    | some t => go true (fun _ => "") (t.1, 16) [] (S.linRefs l 1)
    | none => go (test a.x) (fun _ => s!"{about k}; it is {repr (xkey ((S.lows[k]?.map (·.2.2)).getD a.x))}") (xe a) [] (S.linRefs l 1)

def lineVars : Line → List Nat
  | .lin a _ _ => a.terms.map (·.2)
  | .mul a b => [a, b]
  | .red a => [a]
  | .fn _ l | .any l => l

/-- The first walk. Cuts that the code does not match are dropped, the earliest first. -/
partial def walk (C : Claim) (nIn : Nat) (outs : Array Atom) (found : Array Found) (off : HashSet Nat := {}) (solve := false) :
    Except String Fs := do
  let mut S := found.foldl Fs.push (Fs.init C nIn off solve)
  for (p, i) in C.post.zipIdx do S := addPost S outs i p
  if S.fails.isEmpty then return S
  let mut tainted : HashSet Nat := {}
  let mut off' := off
  for (l, i) in C.lines.zipIdx do
    let v := C.free + i
    let t := (lineVars l).any tainted.contains
    let miss := S.cuts.contains v && !S.met.contains v
    if miss && !t then off' := off'.insert v
    if t || miss then tainted := tainted.insert v
  if off'.size > off.size then walk C nIn outs found off' solve else
  if !solve && !C.small.isEmpty then walk C nIn outs found off true else
  if let .ok S' := (if S.cuts.isEmpty || S.cuts.size > 512 then throw "" else walk C nIn outs found (off.union S.cuts) solve) then return S' else
    throw s!"{S.fails.size} results are not met ({off.size} cuts given up):\n{"\n".intercalate (S.fails.toList.take 3)}"

partial def pathOf (n : Nat) (acc : Path := .here) : Path :=
  if n ≤ 1 then acc else pathOf (n / 2) (if n % 2 == 0 then .left acc else .right acc)

partial def keepOf (live : HashSet Nat) (top : Nat) (n : Nat := 1) : Keep :=
  if n > top then .nil else
  match live.contains n, keepOf live top (2 * n), keepOf live top (2 * n + 1) with
  | false, .nil, .nil => .nil
  | k, l, r => .node k l r

/-- The commands, in pieces of about `budget` units of work. -/
def arrange (S : Fs) (budget : Nat) : Array (List Act) := Id.run do
  -- needs, backwards
  let n := S.evs.size
  let mut need : Array Nat := .replicate S.next 0
  let mut same : Array Nat := Array.range S.next
  let mut live : Array Bool := .replicate n false
  for j in [0:n] do
    let i := n - 1 - j
    let ev := S.evs[i]!
    let m := match ev.out with | some e => need[e]! | none => 0
    if let (some e, some (src, serves)) := (ev.out, ev.over) then
      same := same.set! e src
      if m &&& serves == 0 then
        need := need.modify src (· ||| m)
        continue
    if ev.stream == .post || m != 0 then
      live := live.set! i true
      for (e, k) in ev.deps m do
        if let some e := e then need := need.modify e (· ||| k)
  for e in [0:S.next] do same := same.set! e same[same[e]!]!
  let needOf (ev : Ev) := match ev.out with | some e => need[e]! | none => 0
  let depsOf (ev : Ev) : List Nat := (ev.deps (needOf ev)).filterMap fun (e, k) => if k == 0 then none else e.map (same[·]!)
  -- order: lines and premises as late as possible, results as early as possible
  let mut origin : Array (Nat × Nat) := .replicate S.next (0, 0)     -- 1 line, 2 premise, 3 other; index of the event
  let mut lines : Array Nat := #[]
  let mut pres : Array Nat := #[]
  let mut main : Array Nat := #[]
  let mut posts : Array Nat := #[]
  let mut last : Array Nat := .replicate S.next 0      -- the last event of main that writes the entry
  for i in [0:n] do
    let ev := S.evs[i]!
    let k := match ev.stream with | .line _ | .define _ => 1 | .pre _ => 2 | .post => 4 | _ => 3
    let at_ := if k == 1 then lines.size else if k == 2 then pres.size else main.size
    if k == 1 then lines := lines.push i else if k == 2 then pres := pres.push i
    else if k == 3 then main := main.push i else posts := posts.push i
    if let some e := ev.out then
      if ev.over.isNone then origin := origin.set! e (k, at_)
      if k == 3 && live[i]! then last := last.set! same[e]! (at_ + 1)
  let mut order : Array Nat := #[]
  let mut nl := 0
  let mut np := 0
  let mut ns := 0
  let mut todo : Array Nat := #[]
  for j in [0:main.size + 1] do
    while ns < posts.size && ((depsOf S.evs[posts[ns]!]!).all fun e => last[e]! ≤ j) do
      todo := todo.push posts[ns]!; ns := ns + 1
    if j < main.size && ns < posts.size then todo := todo.push main[j]!
  for i in todo do
    if live[i]! then
      let ds := depsOf S.evs[i]!
      let p := ds.foldl (fun m e => if origin[e]!.1 == 2 then max m (origin[e]!.2 + 1) else m) np
      let ds := ds ++ ((pres.extract np p).toList.flatMap fun i => if live[i]! then depsOf S.evs[i]! else [])
      let l := ds.foldl (fun m e => if origin[e]!.1 == 1 then max m (origin[e]!.2 + 1) else m) nl
      order := order ++ lines.extract nl l ++ pres.extract np p
      nl := l; np := p
    order := order.push i
  -- allocate places
  let mut use : Array Nat := .replicate S.next 0
  for h : t in [0:order.size] do
    if live[order[t]]! then
      for e in depsOf S.evs[order[t]]! do use := use.set! e t
  let mut slot : Array Nat := .replicate S.next 1
  let mut free : Std.TreeSet Nat := {}
  let mut held : HashSet Nat := {}
  let mut top := 1
  let mut res : Array (List Act) := #[]
  let mut cur : Array Act := #[]
  let mut work := 0
  for h : t in [0:order.size] do
    let ev := S.evs[order[t]]!
    if !live[order[t]]! then
      match ev.stream with
      | .line _ => cur := cur.push .skipLine
      | .pre _ => cur := cur.push .skipPre
      | .found => cur := cur.push .skipFound
      | _ => pure ()
      work := work + 1
      continue
    let ds := depsOf ev
    let sl := slot
    let p : Option Nat → Path := fun e => match e with
      | some e => if need[e]! == 0 then .here else pathOf sl[same[e]!]!
      | none => .here
    for e in ds do
      if use[e]! == t && held.contains slot[e]! && ev.over.all (fun o => same[o.1]! != e) then
        free := free.insert slot[e]!; held := held.erase slot[e]!
    let mut dst := Path.here
    if let some e := ev.out then
      if ev.over.isSome then dst := pathOf slot[same[e]!]! else
        let s := free.min?.getD (top + 1)
        free := free.erase s; top := max top s; held := held.insert s
        slot := slot.set! e s; dst := pathOf s
    cur := cur.push (ev.make (needOf ev) p dst)
    work := work + 3 + (ev.deps (needOf ev)).length
    if work ≥ budget && t + 1 < order.size then
      res := res.push (cur.push (.keep (keepOf held top))).toList; cur := #[]; work := 0
  return res.push (cur.push (.keep .nil)).toList

end PQ.Lanes.Second
