import NistP.Arith.Hint.Bounds
/-!
# Search for certificates: doubles
-/
namespace NistP.Arith.Hint
open Isa Std

def rep0 (n : Nat) : M (Option Nat) := return (← get).st.rep.get n
def wordsOf (n : Nat) : M (Array W) := return (← get).vals.map (· n)
def relaxed : M Bool := return (← get).opts.relaxed

/-- As `refine`; a first pass takes the range for granted if the samples lie in it. -/
def bound (i : Nat) (lo hi : Int) : M Bool := do
  if ← relaxed then
    if !(← smp i).all (fun x => lo ≤ x && x ≤ hi) then return false
    let f ← fact i
    modify fun g => { g with st := { g.st with facts := g.st.facts.set ⟨f.p, f.r.meet ⟨lo, hi⟩⟩ i } }
    pure true
  else refine i lo hi

def tz (x : Nat) : Nat := if x = 0 then 0 else (x &&& (x ^^^ (x - 1))).log2

def havocWord (n : Nat) : M Nat := do
  emit (.havoc n 0)
  let v := (← wordsOf n).map fun w => (w.toNat : Int)
  let f ← pushS v
  let _ ← pushAtom (.word n) v f
  pure f

def setGrid (n k : Nat) : M Unit := modify fun g => { g with grid := g.grid.insert n k }

/-- The view of node `n` on the grid `k'`, from that on the grid `k`. -/
def regrid (n k k' : Nat) : M (Option Nat) := do
  if let some i ← rep0 (vnode k' n) then return some i
  let some i := ((← get).st.wide.get n).map (·.2) <|> (← rep0 (vnode k n)) | return none
  let j ← if k' ≤ k then fLin 0 [(pow2 (k - k'), i)] else
    if (← fact i).p.allDvd (pow2 (k' - k)) then fDiv i (pow2 (k' - k)) else return none
  if !(← bound j (1 - pow2 62) (pow2 62 - 1)) then return none
  emit (.fview n k k' j [])
  pure (some j)

/-- Sign and exponent, if the samples agree on them. -/
def binade (n : Nat) : M (Option (Bool × Nat)) := do
  let ws ← wordsOf n
  let e := F64.expo ws[0]!
  let s := F64.neg ws[0]!
  pure (if e ≠ 0 && ws.all (fun w => F64.expo w == e && F64.neg w == s) then some (s, e - 1) else none)

/-- A fact for the bits of a node that is known as a double. -/
def bitsOfNode (n : Nat) : M Nat := do
  let some k := (← get).grid[n]? | throw s!"node {n} has no fact"
  if let some (s, e) ← binade n then
    if let some j ← regrid n k e then
      if ← (if s then bound j (-pow2 53) (-pow2 52) else bound j (pow2 52) (pow2 53)) then
        emit (.fbits n e)
        return ← pushS ((← wordsOf n).map fun w => (w.toNat : Int))
      else if !(← relaxed) then
        let f ← fact j
        say s!"node {n}: binade not shown, range {hexI f.r.lo}..{hexI f.r.hi}"
  havocWord n

def repInt (n : Nat) : M Nat := do
  match ← rep0 n with
  | some i => pure i
  | none => bitsOfNode n

def constGrid (v : W) : Nat := if F64.val v = 0 then 1900 else tz (F64.val v).natAbs

/-- The source of a selected double under an assignment. -/
def sourceOf (q : Poly) : M (Option (Atom × Bool)) := do
  let q := centre (pow2 64) q
  if let some c := q.isConst then return some (.c (BitVec.ofInt 64 c), false)
  let c := coef q 0
  let r := q.sub (.const c)
  if c % pow2 63 ≠ 0 then return none
  if let .cons 1 a .nil := r then
    if isLinMono a then
      if let .word m := (← get).kind[a]! then
        if (← get).grid.contains m then return some (.n m, c % pow2 64 ≠ 0)
  pure none

partial def assignments : List Nat → M (List (List (Nat × Int)))
  | [] => pure [[]]
  | a :: r => do
    let g ← arng a
    let rest ← assignments r
    pure ((List.range (g.hi - g.lo + 1).toNat).flatMap fun (t : Nat) => rest.map fun s => (a, g.lo + t) :: s)

/-- Grid and fact of the view of a word as a double. -/
def viewF (a : Atom) : M (Nat × Nat) := do
  match a with
  | .c v => let k := constGrid v; pure (k, ← fLin (F64.val v / pow2 k) [])
  | .n n =>
    if let some (k, i) := (← get).st.wide.get n then return (k, i)
    if let some k := (← get).grid[n]? then
      let some i ← rep0 (vnode k n) | throw "viewF"
      return (k, i)
    let some i ← rep0 n | throw s!"node {n} has no fact"
    let f ← fact i
    let vs ← (pvars f.p).filterM fun v => do let r ← arng v; pure (r.hi - r.lo == 1)
    let mut srcs := #[]
    if vs.length ≤ 4 then
      for asg in ← assignments vs do
        if let some s ← sourceOf (psubst asg f.p) then srcs := srcs.push (asg, s)
    if srcs.size = 2 ^ vs.length && srcs.any (·.2.1 matches .n _) then
      let g ← get
      let k := srcs.foldl (fun k s => min k (match s.2.1 with | .c v => constGrid v | .n m => g.grid[m]!)) 2040
      let mut ps := #[]
      for (asg, s, fl) in srcs do
        let p ← match s with
          | .c v => pure (Poly.const (F64.val v / pow2 k))
          | .n m => do
            let some j ← regrid m g.grid[m]! k | throw s!"node {n}: no common grid"
            pure (← fact j).p
        ps := ps.push (asg, if fl then p.scale (-1) else p)
      let r ← interp vs [] fun asg => do
        let some x := ps.find? (fun x => x.1.all fun e => asg.contains e) | throw "case"
        pure (psubst asg x.2)
      emit (.fcases n k vs r (srcs.toList.map (·.2)))
      let j ← pushS (← evalP r)
      setGrid n k
      return (k, j)
    let some (s, k) ← binade n | throw s!"node {n} is used as a double, in no fixed binade"
    let j ← if s then do
        let x ← canon (← fLin (pow2 63 + k * pow2 52) [(-1, i)]) (-pow2 63) 64
        let _ ← bound x (-pow2 53) (-pow2 52); pure x
      else do
        let x ← canon (← fLin (-(k * pow2 52)) [(1, i)]) (-pow2 63) 64
        let _ ← bound x (pow2 52) (pow2 53); pure x
    let x ← fact j
    try emit (.fint n k j) catch _ => throw s!"node {n} as a double: range {hexI x.r.lo}..{hexI x.r.hi} is in no binade"
    setGrid n k
    pure (k, j)

/-- The best range that elimination finds. -/
def tighten (i : Nat) : M Unit := do
  let f ← fact i
  let b ← elim f.p 1 0 [] none false 300
  if b.lo > f.r.lo then let (k, l) ← b.clo.real; emit (.refine i k l)
  if b.hi < (← fact i).r.hi then let (k, l) ← b.chi.real; emit (.refine i k l)

/-- Makes the view `v` an atom unless it is linear in limbs. -/
def limbifyAt (v : Nat) : M Unit := do
  let some i ← rep0 v | return
  let f ← fact i
  let g ← get
  let ok := fun (a : Nat) => g.flimb.contains a || (g.kind[a]! matches .word _)
  if (terms f.p).all (fun t => t.2 = 0 || (isLinMono t.2 && ok t.2)) then return
  if let [a] := pvars f.p then
    if (quadVars f.p).isEmpty then
      tighten g.afact[a]!; tightenIfAtom g.afact[a]!; emit (.refine i 1 [])
      modify fun g => { g with flimb := g.flimb.insert a }; return
  let d : Int := content f.p
  let prim := f.p.divBy d
  let (a, sg) ← match g.byPoly[prim]?, g.byPoly[prim.scale (-1)]? with
    | some a, _ => pure (a, (1 : Int))
    | _, some a => pure (a, -1)
    | _, _ => do
      tighten i
      let (a, _, _) ← atomise (← fDiv i d) v true
      modify fun g => { g with byPoly := g.byPoly.insert prim a, origin := g.origin.insert v a, flimb := g.flimb.insert a }
      pure (a, 1)
  let some (_, z, _) ← defOf a | throw "limbify"
  emit (.renode v (← fLin 0 [(sg * d, (← get).afact[a]!)]) [(.const (-(sg * d)), z)])

def limbify (n : Nat) : M Unit := do
  if ((← get).st.rep.get (vnode ((← get).grid.getD n 0) n)).isNone then let _ ← viewF (.n n)
  limbifyAt (vnode (← get).grid[n]! n)

def limbIf (n : Nat) : M Unit := do if (← get).flin.contains n then limbify n

/-- Nodes with several uses from which a factor is reached through sums and products by constants. -/
def linearUses (f : Fn) (live factors : HashSet Nat) : HashSet Nat := Id.run do
  let b := (f.body.foldl (fun (acc : Nat × Array (Nat × Stmt)) s => (acc.1 + s.width, acc.2.push (acc.1, s))) (f.nIn, #[])).2
  let mut reach := factors
  let mut uses : HashMap Nat Nat := {}
  for (n, s) in b.reverse do
    if !reach.contains n || !live.contains n then continue
    if let .op (.fma ..) x y z := s then
      if (x matches .c _) || (y matches .c _) then
        for a in [x, y, z] do
          if let .n k := a then reach := reach.insert k; uses := uses.insert k (uses.getD k 0 + 1)
  for (n, s) in b do if s matches .op (.freduce _) .. then uses := uses.erase n
  pure (reach.filter fun k => factors.contains k || uses.getD k 0 ≥ 2)

/-- The atom that stands for index `i` of a side, with its fact made available. -/
def sideAtom (l : List Atom) (i : Nat) : M Atom := do
  let a := l.getD (i % vbase) (.c 0)
  if i < vbase then return a
  if let .n n := a then
    let (k, _) ← viewF a
    let some _ ← regrid n k (i / vbase - 1) | throw s!"node {n} is not on the grid {i / vbase - 1} (but {k})"
  let some b := vAtom i a | throw "sideAtom"
  pure b

/-- Grids of the operands, unit and fact of the exact value. -/
def exactValue (np nc : Bool) (a b c : Atom) : M (Nat × Nat × Nat × Nat × Nat) := do
  let (ka, x) ← viewF a
  let (kb, y) ← viewF b
  let (kc, z) ← viewF c
  let pr ← match (← fact x).p.isConst, (← fact y).p.isConst with
    | some u, _ => fLin 0 [(u, y)]
    | _, some u => fLin 0 [(u, x)]
    | _, _ => do
      let key := if x ≤ y then (x, y) else (y, x)
      match (← get).prods[key]? with
      | some i => pure i
      | none => let i ← fMul x y; modify (fun g => { g with prods := g.prods.insert key i }); pure i
  let m := min (ka + kb) (kc + 1074)
  let s ← fLin 0 [((if np then -1 else 1) * pow2 (ka + kb - m), pr), ((if nc then -1 else 1) * pow2 (kc + 1074 - m), z)]
  pure (ka, kb, kc, m, s)

def bitsAbove (r : Rng) : Nat := (max r.lo.natAbs r.hi.natAbs).log2 + 1 - 53

def doFmaOk (np nc : Bool) (a b c : Atom) : M Unit := do
  let (ka, kb, kc, m, s) ← exactValue np nc a b c
  emit (.fok ka kb kc (m - 1074) (bitsAbove (← fact s).r + 8) s)
  let _ ← pushS (Array.replicate (← ns) 1)

def doFma (n : Nat) (np nc : Bool) (a b c : Atom) : M Unit := do
  let (ka, kb, kc, m, s) ← exactValue np nc a b c
  let p := (← fact s).p
  let t := if p == .nil then 0 else tz (content p)
  let t := min t (3114 - m)
  let v ← smp s
  if v.all (fun u => u.natAbs ≤ 2 ^ (53 + t)) && 1074 ≤ m + t then
    let l ← fDiv s (pow2 t)
    if ← bound l (-pow2 53) (pow2 53) then
      emit (.fexact ka kb kc (m + t - 1074) m l); setGrid n (m + t - 1074); return
    let f ← fact l
    throw s!"node {n}: exactness not shown, range {hexI f.r.lo}..{hexI f.r.hi}"
  let lo := v.foldl (fun r u => min r u.natAbs.log2) 100000
  let hi := v.foldl (fun r u => max r u.natAbs.log2) 0
  let neg := v[0]! < 0
  for (l, h) in [(lo, hi), (lo, hi + 1), (lo - 1, hi)] do
    if 52 ≤ l && h - l ≤ 2 && v.all (fun u => (u < 0) == neg) && 1074 ≤ m + l - 52 then
      if ← (if neg then bound s (1 - pow2 (h + 1)) (-pow2 l) else bound s (pow2 l) (pow2 (h + 1) - 1)) then
        let kr := m + l - 52 - 1074
        if (← get).opts.sameRounding && h == l && t + 53 ≤ l then
          let j := l - 53 - t
          let i0 ← fDiv s (pow2 t)
          let key := ((← fact i0).p, j)
          let v0 ← smp i0
          let (i, fh, fp, fa, fb, r) ← match (← get).nearest.lookup key with
            | some x => pure x
            | none => do
              let cut (x : Nat) : M (Nat × Nat) := do
                let u ← smp x
                emit (.split x (j + 2))
                let q ← pushS (u.map (· / pow2 (j + 2)))
                let lo ← pushS (u.map (· % pow2 (j + 2)))
                let _ ← pushAtom (.quot lo) (← smp q) q
                pure (q, lo)
              let (fh, fa) ← cut (← fLin (pow2 j) [(1, i0)])
              let (fp, fb) ← cut (← fLin (2 * pow2 j - 1) [(1, fa)])
              let y ← fLin 0 [(2, fh), (1, fp)]
              emit (.atomise y)
              let r ← pushS (← smp y)
              let z ← pushS (Array.replicate (← ns) 0)
              let _ ← pushAtom (.quot (z + 1)) (← smp y) r
              modify fun g => { g with nearest := (key, (i0, fh, fp, fa, fb, r)) :: g.nearest }
              pure (i0, fh, fp, fa, fb, r)
          let i ← if (← fact i).r.within (← fact i0).r.lo (← fact i0).r.hi then pure i else pure i0
          emit (.fnear ka kb kc kr m t i fh fp fa fb r)
          let _ ← pushS (Array.zipWith (fun u q => u - 2 * pow2 j * q) v0 (← smp r))
          setGrid n kr
          return
        emit (.fround ka kb kc kr (h - l) m s)
        let r := (← wordsOf n).map fun w => F64.val w / pow2 kr
        let i ← pushS r
        let e ← pushS (Array.zipWith (fun u q => u - pow2 (l - 52) * q) v r)
        let _ ← pushAtom (.quot e) r i
        setGrid n kr
        return
  if 1074 ≤ m then
    let _ ← bound s (-pow2 (hi + 2)) (pow2 (hi + 2))
    say s!"node {n}: rounded in no fixed binade"
    emit (.fwide ka kb kc (m - 1074) (bitsAbove (← fact s).r) s)
    let r := (← wordsOf n).map fun w => F64.val w / pow2 (m - 1074)
    let i ← pushS r
    let e ← pushS (Array.zipWith (· - ·) v r)
    let _ ← pushAtom (.quot e) r i
    setGrid n (m - 1074)
    return
  let f ← fact s
  throw s!"node {n}: binade of a rounded result not shown, range {hexI f.r.lo}..{hexI f.r.hi}, samples 2^{lo}..2^{hi + 1}"

def doReduce (n m : Nat) (a : Atom) : M Unit := do
  let (k0, x0) ← viewF a
  let k := min k0 (1074 - m)
  let x ← match a with
    | .n u => do
      let some x ← regrid u k0 k | throw "reduce"
      pure x
    | _ => pure x0
  let j := 1074 - m - k
  emit (.freduce k)
  let v ← smp x
  let q := v.map (rneI · j)
  let i ← pushS q
  let e ← pushS (Array.zipWith (fun u r => u - pow2 j * r) v q)
  let _ ← pushAtom (.quot e) q i
  setGrid n k

def doReduceOk (m : Nat) (a : Atom) : M Unit := do
  let (k0, _) ← viewF a
  let k := min k0 (1074 - m)
  if let .n u := a then let _ ← regrid u k0 k
  emit (.fok k 0 0 0 0 0)
  let _ ← pushS (Array.replicate (← ns) 1)

end NistP.Arith.Hint
