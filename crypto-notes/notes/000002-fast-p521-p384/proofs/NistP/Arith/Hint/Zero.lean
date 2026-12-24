import NistP.Arith.Hint.Bounds
/-!
# Search for certificates: showing that a polynomial vanishes; relations and divisors of a side
-/
namespace NistP.Arith.Hint
open Isa Std

def dedup (l : List Nat) : List Nat :=
  (l.foldl (fun (a : HashSet Nat × Array Nat) x => if a.1.contains x then a else (a.1.insert x, a.2.push x)) ({}, #[])).2.toList

def exprVars : NistP.Expr → List Nat
  | .var i => [i]
  | .const _ => []
  | .add a b | .sub a b | .mul a b => exprVars a ++ exprVars b
  | .neg a | .smul _ a | .sq a => exprVars a

def newFact : M Nat := do
  let i := (← get).fs.size
  pushS (← evalP (← fact i).p)

def lead (p : Poly) : Option (Int × Nat) := (terms p).find? (·.2 ≠ 0)

/-- `s` such that the leading monomial of `g` cancels in `f - s g`. -/
def scaleOf (m : Int) (f g : Poly) : Option Int :=
  (lead g).bind fun (c, n) => let d := coef f n; if d = 0 then none else ratio m d c

def showPoly (p : Poly) : M String := do
  let mut s := s!" ({psize p} terms)"
  for (c, n) in (terms p).take 4 do
    s := s ++ s!" {(hexI c).take 24}*{monoVars n}"
    for v in monoVars n do
      let r ← arng v
      let k := match (← get).kind[v]! with | .quot _ => "q" | .copy _ n _ => s!"copy n{n}" | .word n => s!"word n{n}"
      s := s ++ s!"<{k} {hexI r.lo}..{hexI r.hi}>"
  pure s

/-- Looks for a small combination of the atoms that is zero. -/
def findZero (atoms : List Nat) : M (Option (Poly × Nat)) := do
  for (q, z) in (← get).zeros do
    if let some (_, n) := lead q then if atoms.contains n then return some (q, z)
  if (← get).opts.relaxed then return none
  -- two atoms that differ by a constant
  let mut seen : HashMap (List Int) Nat := {}
  for a in atoms do
    let s := (← get).as[a]!
    let key := (s.map (· - s[0]!)).toList
    match seen[key]? with
    | none => seen := seen.insert key a
    | some b =>
      let e1 := (Poly.var a).sub (.var b)
      let e2 := e1.sub (.const (← evalP e1)[0]!)
      let i ← polyFact e2
      if ← refine i 0 0 true then
        modify fun g => { g with zeros := (e2, i) :: g.zeros }
        return some (e2, i)
  if atoms.length > 40 then return none
  let mut basis : Array (Nat × Array Int × Poly) := #[]
  for a in atoms.toArray.qsort (· < ·) do
    if basis.size + 3 > (← ns) then break
    let s := (← get).as[a]!
    let mut v := s.map (· - s[0]!)
    let mut e := Poly.var a
    for (piv, w, f) in basis do
      if v[piv]! ≠ 0 then
        let c := v[piv]!
        let k := w[piv]!
        v := Array.zipWith (fun x y => k * x - c * y) v w
        e := (e.scale k).addMul (-c) f
    match v.findIdx? (· ≠ 0) with
    | some piv => basis := basis.push (piv, v, e)
    | none =>
      let e1 := e.divBy (content e)
      if psize e1 ≤ 6 && (terms e1).all (·.1.natAbs < 2 ^ 130) then
        let e2 := e1.sub (.const (← evalP e1)[0]!)
        let i ← polyFact e2
        if ← refine i 0 0 true then
          modify fun g => { g with zeros := (e2, i) :: g.zeros }
          return some (e2, i)
  pure none

def killResidue (m : Int) (e : Poly) (z : Cof) : M (Poly × Cof) := do
  let mut e := e
  let mut z := z
  for _ in [0:200] do
    if e.isConst.isSome then break
    let some (q, y) ← findZero (linVars e) | break
    let some s := scaleOf m e q | break
    e := centre m (e.addMul (-s) q); z := (.const (-s), y) :: z
  pure (e, z)

/-- Expands copies in linear position and results of calls; multiples are used only if `useM`. -/
partial def expandAll (m : Int) (useM : Bool) (e : Poly) (z mz : Cof) : M (Poly × Cof × Cof) := do
  let (e, z) ← expandLin m e (fun _ => true) z
  if useM then
    let g ← get
    for v in linVars e do
      if let some k := g.mults[v]? then
        let some p := g.st.mults.get k | throw "multiple"
        if let some s := ratio m (coef e v) (coef (centre m p) v) then
          return ← expandAll m useM (centre m (e.addMul (-s) p)) z ((.const (-s), k) :: mz)
  pure (e, z, mz)

def reduceBits (m : Int) (e : Poly) (z : Cof) : M (Poly × Cof) := do
  if (← get).bits.isEmpty then return (e, z)
  let mut e := e
  let mut z := z
  for v in quadVars e do
    if let some y := (← get).bits[v]? then
      let c := coef e (Mono.mul v v)
      if c ≠ 0 then e := centre m (e.addMul (-c) (← fact y).p); z := (.const (-c), y) :: z
  for (a, b, y) in (← get).excl do
    let c := coef e (Mono.mul a b)
    if c ≠ 0 then e := centre m (e.addMul (-c) (← fact y).p); z := (.const (-c), y) :: z
  pure (e, z)

def applyRels (m : Int) (e : Poly) (z : Cof) : M (Poly × Cof) := do
  if (← get).opts.lateRel then relations (quadVars e)
  let mut e := e
  let mut z := z
  for _ in [0:3] do
    let mut any := false
    for v in quadVars e do
      if let some (_, y) := (← get).rel[v]? then
        let cof := (split1 v e).2
        if cof != .nil then
          e := centre m (e.add ((← fact y).p.mul cof)); z := (cof, y) :: z; any := true
    if !any then break
  reduceBits m e z

/-- Adds zeros and multiples to `d` until it vanishes modulo `m`, as far as that can be done. -/
def reduceZero (m : Int) (useM : Bool) (d : Poly) (depth : Nat := 400) : M (Poly × Cof × Cof) := do
  let mut (e, z, mz) ← expandAll m useM (centre m d) [] []
  for _ in [0:depth] do
    if e.isConst.isSome || psize e > 3000 then break
    (e, z) ← applyRels m e z
    let mut best := 0
    for v in quadVars e do
      if v > best then
        if let some (q, _, _) ← defOf v then if (quadVars q).isEmpty then best := v
    if best ≠ 0 then
      let some (_, y, _) ← defOf best | throw "reduceZero"
      let cof := (split1 best e).2
      e := centre m (e.add ((← fact y).p.mul cof)); z := (cof, y) :: z
    else if useM then
      -- a linear multiple, used in a product
      let g ← get
      for v in quadVars e do
        if best = 0 then
          if let some k := g.mults[v]? then
            let some p := g.st.mults.get k | throw "multiple"
            if (quadVars p).isEmpty then
              if let some s := ratio m (-1) (coef (centre m p) v) then
                let cof := centre m ((split1 v e).2.scale s)
                e := centre m (e.add (p.mul cof)); mz := (cof, k) :: mz; best := v
    (e, z, mz) ← expandAll m useM e z mz
    if best = 0 then break
  if depth = 0 then (e, z) ← applyRels m e z
  if (quadVars e).isEmpty then (e, z) ← killResidue m e z
  pure (e, z, mz)

def toZero (m : Int) (d : Poly) : M (Option (Cof × Cof)) := do
  let (e, z, mz) ← reduceZero m true d
  if e == .nil then pure (some (z, mz)) else
    if !(← get).opts.relaxed then say s!"not zero:{← showPoly e}"
    pure none

def negCof (z : Cof) : Cof := z.map fun (c, i) => (c.scale (-1), i)

/-- A fact for `q` from a fact for `q + sum of z`. -/
def backFact (i : Nat) (z : Cof) : M Nat := do
  if z.isEmpty then return i
  emit (.reexp i (negCof z)); pushS (← smp i)

/-- Hints for the relations and divisors that a side promises. -/
def sideHints (d : Side) (at' : Nat → Atom) : M (List Nat × Bool) := do
  let mut hs := #[]
  let mut ok := true
  let m : Int := (← get).cx.spec.m
  for (e, r) in d.rels do
    let some q := (← get).st.relOf d.words (fun i => some (at' i)) e | throw "relation: a word is out of range"
    let (rest, z, _) ← if r.lo = r.hi then reduceZero 0 false (q.sub (.const r.lo)) else pure (q.sub (.const r.lo), [], [])
    let i ← polyFact (rest.add (.const r.lo))
    let i ← if rest == .nil then pure i else fLin 0 [(1, i), (0, i)]
    if !(← refine i r.lo r.hi true) then ok := false; say s!"relation not shown:{← showPoly rest}"
    hs := hs.push (← backFact i z)
  for (e, k) in d.dvds do
    let some q := (← get).st.relOf d.words (fun i => some (at' i)) e | throw "divisor: a word is out of range"
    if q.allDvd k then hs := hs ++ #[0, 0]; continue
    let useM := m ≠ 0 && m % k = 0
    let (rest, z, mz) ← reduceZero k useM q
    if rest != .nil then ok := false; say s!"not divisible by {(hexI k).take 20}:{← showPoly rest}"; hs := hs ++ #[0, 0]; continue
    if mz.isEmpty then hs := hs ++ #[(← backFact (← fLin 0 []) z) + 1, 0]
    else
      hs := hs ++ #[0, (← get).st.nM + 1]
      emit (.multComb (negCof z) (negCof mz))
  pure (hs.toList, ok)

def repN (n : Nat) : M Nat := do
  match (← get).st.rep.get n with
  | some i => pure i
  | none => throw s!"node {n} has no fact"

/-- Solves the zero `z`, a relation between words, for a word with coefficient 1 or -1. -/
def solveFor (z : Nat) (ws : List (Nat × Int)) (node : Nat → Nat) : M (Option Nat) := do
  let some (i, c) := ws.find? (fun t => t.2 = 1 || t.2 = -1) | return none
  let r ← repN (node i)
  emit (.reexp r [(.const (-c), z)])
  let j ← pushS (← smp r)
  emit (.renode (node i) j [(.const (-c), z)])
  pure (some j)

/-- The words that occur in the expression in linear position only, with their coefficients, in order. -/
def linearWords (e : NistP.Expr) : List (Nat × Int) :=
  match exprPoly 0 (fun i => some (.var (i + 1))) e with
  | none => []
  | some q => let qs := quadVars q
    (dedup (exprVars e)).filterMap fun i => let c := coef q (i + 1); if c ≠ 0 && !qs.contains (i + 1) then some (i, c) else none

/-- Makes use of what a side grants: the inputs of the function, or the results of the last call. -/
def assume (d : Side) (node : Nat → Nat) (input : Bool) : M Unit := do
  let m : Int := (← get).cx.spec.m
  let at' := fun i => some (Atom.n (node i))
  let fixed : HashSet Nat := HashSet.ofList (d.sums.filterMap (fun e =>
      if e.2.lo = e.2.hi then (e.1.find? fun t => t.2 = 1 || t.2 = -1).map (·.1) else none))
  let useDvd := fun (k : Nat) (e : NistP.Expr × Int) => do
    let some q := (← get).st.relOf d.words at' e.1 | throw "divisor"
    if q.allDvd e.2 then return
    let i ← match e.1 with | .var w => repN (node w) | _ => polyFact q
    emit (if input then .inDvd k i else .appDvd k i)
    let v := (← smp i).map (· / e.2)
    let f ← pushS v
    let z ← pushS (v.map fun _ => 0)
    match e.1 with
    | .var w =>
      let a ← pushAtom (.word (node w)) v f
      modify fun g => { g with origin := g.origin.insert (node w) a }
      emit (.renode (node w) (← fLin 0 [(e.2, f)]) [(.const (-1), z)])
    | _ =>
      let _ ← pushAtom (.word 0) v f
      let _ ← solveFor z (linearWords e.1) node
  let ds := (List.range d.dvds.length).zip d.dvds
  let isMult := fun (k : Int) => m ≠ 0 && k % m = 0
  for (k, e) in ds do
    if let .var w := e.1 then if !isMult e.2 && !fixed.contains w then useDvd k e
  for (k, e) in (List.range d.sums.length).zip d.sums do
    emit (if input then .inSum k else .appSum k)
    let s ← newFact
    let q := (← fact s).p
    if e.2.lo = e.2.hi then
      if q.isConst.isNone then
        let z ← fLin (-e.2.lo) [(1, s)]
        if (← solveFor z e.1 node).isNone then modify fun g => { g with extras := s :: g.extras, zeros := (q.sub (.const e.2.lo), z) :: g.zeros }
    else noteSum s
  for (k, e) in (List.range d.rels.length).zip d.rels do
    emit (if input then .inRel k else .appRel k)
    let s ← newFact
    if e.2.lo = e.2.hi then
      let z ← fLin (-e.2.lo) [(1, s)]
      let ws := linearWords e.1
      match ← solveFor z ws node with
      | some j =>
        -- the heavier words are bounded through the solved one, like the quotient of a split
        modify fun g => { g with extras := j :: g.extras }
        let jp := (← fact j).p
        let mut best := (0, 0)
        for a in linVars jp do
          if (coef jp a).natAbs > best.1 && !(quadVars jp).contains a then best := ((coef jp a).natAbs, a)
        if best.1 ≥ 2 ^ 20 then
          if let .word _ := (← get).kind[best.2]! then modify fun g => { g with kind := g.kind.set! best.2 (.quot j) }
      | none => modify fun g => { g with extras := s :: g.extras }
    else noteSum s
  for (k, e) in ds do
    if isMult e.2 then
      let t := (← get).st.nM
      emit (if input then .inMult k else .appMult k)
      let some q := (← get).st.mults.get t | throw "multiple"
      let q := centre m q
      -- eliminates the first word
      let mut a := 0
      for w in exprVars e.1 do
        if a = 0 then
          if let .cons _ x _ := (← fact (← repN (node w))).p then
            if isLinMono x && coef q x ≠ 0 && !(← get).mults.contains x then a := x
      if a ≠ 0 then modify fun g => { g with mults := g.mults.insert a t }
    else if !(e.1 matches .var _) then useDvd k e

end NistP.Arith.Hint
