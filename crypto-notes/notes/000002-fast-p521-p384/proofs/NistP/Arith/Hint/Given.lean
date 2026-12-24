import NistP.Arith.Hint.Field
import NistP.Arith.SlpEquiv
/-!
# Search for certificates when the program is given (not trusted)

Every line that is not linear is brought to a linear form by elimination with the definitions of the atoms that
stand for sums of products.  This does not ask that the factors in the code be whole elements.
-/
namespace NistP.Arith.Hint
open Isa Std

abbrev CofMap := HashMap Nat Poly

def CofMap.add (m : Int) (a : CofMap) (c : Poly) (b : CofMap) : CofMap :=
  b.fold (fun a k p => a.insert k (centre m ((a.getD k .nil).add (p.mul c)))) a

def CofMap.cof (a : CofMap) (s : Int) : Cof := a.toList.filterMap fun (k, p) => if p == .nil then none else some (p.scale s, k)

structure ZRow where
  p : Poly
  z : CofMap
  mz : CofMap
  deriving Inhabited

def isQuad (p : Poly) : Bool := (terms p).any (monoBase ≤ ·.2)

/-- Adds zeros until no atom with a rule is left; a rule is a linear zero with coefficient -1 at its atom. -/
partial def expandRules (m : Int) (rules : HashMap Nat ZRow) (r : ZRow) : ZRow :=
  let best := (terms r.p).foldl (fun b t => (monoVars t.2).foldl (fun b v => if v > b && rules.contains v then v else b) b) 0
  if best = 0 then r else
  let q := rules[best]!
  let cof := (split1 best r.p).2
  expandRules m rules ⟨centre m (r.p.add (q.p.mul cof)), r.z.add m cof q.z, r.mz.add m cof q.mz⟩

partial def reduceRows (m : Int) (rows : HashMap Nat ZRow) (r : ZRow) : ZRow :=
  match (terms r.p).find? fun t => rows.contains t.2 with
  | none => r
  | some (c, n) =>
    let q := rows[n]!
    reduceRows m rows ⟨centre m (r.p.addMul (-c) q.p), r.z.add m (.const (-c)) q.z, r.mz.add m (.const (-c)) q.mz⟩

def ZRow.scale (m : Int) (r : ZRow) (c : Int) : ZRow :=
  ⟨centre m (r.p.scale c), CofMap.add m {} (.const c) r.z, CofMap.add m {} (.const c) r.mz⟩

def tables (m : Int) (mults : List Nat) : M (HashMap Nat ZRow × HashMap Nat ZRow) := do
  let mut rules : HashMap Nat ZRow := {}
  let mut rows : HashMap Nat ZRow := {}
  let addLinear := fun (rules : HashMap Nat ZRow) (r : ZRow) =>
    match lead r.p with
    | some (c, v) => match ratio m (-1) c with
      | some s => rules.insert v (r.scale m s)
      | none => rules
    | none => rules
  for k in mults do
    let some p := (← get).st.mults.get k | continue
    rules := addLinear rules (expandRules m rules ⟨centre m p, {}, ({} : CofMap).insert k (.const 1)⟩)
  let n := (← get).as.size
  for a in [1:n] do
    if let some (d, z, _) ← defOf a then
      if !isQuad d then rules := rules.insert a ⟨(← fact z).p, ({} : CofMap).insert z (.const 1), {}⟩
  for a in [1:n] do
    if let some (d, z, _) ← defOf a then
      if isQuad d then
        let r := reduceRows m rows (expandRules m rules ⟨centre m (← fact z).p, ({} : CofMap).insert z (.const 1), {}⟩)
        let r := expandRules m rules r
        if isQuad r.p then
          if let some (c, t) := lead r.p then
            if let some s := ratio m 1 c then rows := rows.insert t (r.scale m s)
        else
          say s!"a relation at atom {a}"
          rules := addLinear rules r
  pure (rules, rows)

def normal (m : Int) (t : HashMap Nat ZRow × HashMap Nat ZRow) (p : Poly) : ZRow :=
  expandRules m t.1 (reduceRows m t.2 (expandRules m t.1 ⟨centre m p, {}, {}⟩))

def closeOpen (m : Int) (t : HashMap Nat ZRow × HashMap Nat ZRow) (q : Poly) : M ((HashMap Nat ZRow × HashMap Nat ZRow) × ZRow) := do
  let mut t := t
  let mut r := normal m t q
  for _ in [0:6] do
    if !isQuad r.p then break
    let v := (quadVars r.p).foldl max 0
    let l := (split1 v r.p).2
    let mut s := ""
    for x in terms l do s := s ++ (← showPoly (term x.1 x.2))
    say s!"a missing zero:{s}"
    let (rest, z) ← killResidue m l []
    if rest != .nil then break
    let some (c, a) := lead l | break
    let some k := ratio m (-1) c | break
    let zs : CofMap := z.foldl (fun (h : CofMap) e => h.add m e.1 (({} : CofMap).insert e.2 (.const (-1)))) {}
    t := (t.1.insert a (ZRow.scale m ⟨l, zs, {}⟩ k), t.2)
    r := normal m t q
  pure (t, r)

def passGiven (spec : Spec) (f : Fn) (p : Pre) : M (Spec × Final × Bool) := do
  let m : Int := spec.m
  for i in List.range f.nIn do
    if p.live.contains i || (sideIdx spec.inp).contains i then wordAtom p i (spec.inp.words.get i).lo (.input i)
  assume { spec.inp with dvds := [] } id true
  let mut mults := []
  for k in List.range spec.inp.dvds.length do
    mults := mults ++ [(← get).st.nM]; emit (.inMult k)
  for j in List.range spec.inp.elems.length do emit (.feIn j)
  for i in List.range f.nIn do if p.live.contains i then settle p i
  let _ ← forward p f
  if (← get).opts.verbose then
    for (n, _) in numbered f.nIn f.body do
      if let some i := (← get).st.rep.get n then
        let x ← fact i
        trace fun _ => pure s!"node {n} {x.r.lo} {x.r.hi} {psize x.p}"
  let at' := fun i => f.outs.getD i (.c 0)
  let mut words := spec.out.words
  let mut ok := true
  for i in sideIdx spec.out do
    if let .n k := at' i then
      match spec.out.words.lookup i with
      | some r =>
        if !(← refine (← rep (.n k)) r.lo r.hi) then
          let x ← fact (← rep (.n k))
          ok := false; say s!"output {i} in {hexI x.r.lo}..{hexI x.r.hi}, wanted {hexI r.lo}..{hexI r.hi}"
      | none =>
        let x ← fact (← rep (.n k))
        if x.r.hi - x.r.lo < pow2 64 then words := words ++ [(i, x.r)]
        else rebind k (← canon (← rep (.n k)) 0 64)
  let spec := { spec with out := { spec.out with words } }
  modify fun g => { g with cx := { g.cx with spec } }
  let sums ← spec.out.sums.mapM fun e => sumFact words at' e.1 e.2
  if (← get).opts.relaxed then return (spec, ⟨[], []⟩, false)
  let mut t ← tables m mults
  let mut j := spec.inp.elems.length
  for _ in spec.prog.lines do
    emit .line
    let some q := (← get).st.fe.get j | throw "line"
    let mut r := normal m t q
    if (spec.prog.lines.flatMap mulVars).contains j then (t, r) ← closeOpen m t q
    if isQuad r.p && (spec.prog.lines.flatMap mulVars).contains j then throw s!"line {j} stays open ({psize r.p} terms):"
    if r.p != q then emit (.cut j r.p [] (r.z.cof (-1)) (r.mz.cof (-1)))
    j := j + 1
  let mut dv := []
  for e in spec.out.dvds do
    let some q := (← get).st.relOf words (fun i => some (at' i)) e.1 | throw "divisibility"
    let r := normal m t q
    if r.p != .nil then ok := false; say s!"not divisible:{← showPoly r.p}"
    let l ← (r.z.cof (-1)).mapM fun (c, k) => do
      match c.isConst with
      | some x => pure (x, k)
      | none => pure (1, ← fMul k (← polyFact c))
    let z ← fLin 0 ((0, ← fLin 0 []) :: (0, ← fLin 0 []) :: l)
    dv := dv ++ [z + 1, 0]
  let mut hs := []
  for (e, v) in spec.out.elems.zip spec.prog.outs do
    let some o := (← get).st.feOf words (fun i => some (at' i)) e | throw "output element"
    let some q := (← get).st.fe.get v | throw "result"
    let (t', r) ← closeOpen m t (o.sub q)
    t := t'
    let (rest, z) ← killResidue m r.p []
    if rest != .nil then ok := false; say s!"result {v} differs:{← showPoly rest}"
    hs := hs ++ [(r.z.cof 1 ++ z, r.mz.cof 1)]
  pure (spec, ⟨sums ++ dv, hs⟩, ok)

def searchGiven (spec : Spec) (calls : List (Nat × Spec)) (fn : Nat → List W → List W) (f : Fn)
    (opts : Opts := {}) : Except String Result := do
  let xs ← sampleInputs spec.inp f.nIn opts.samples
  let p := { prepass f spec.out calls true with vals := (xs.map (nodeArray fn f)).map lookup }
  match (passGiven spec f p).run { cx := ⟨spec, f.nIn, calls⟩, st := initSt spec f, opts } with
  | .ok (s, fin, ok) g =>
    pure ⟨s, g.cmds.toList, fin, g.log.push s!"{g.cmds.size} commands, {g.st.nA} atoms, {g.nRef} bounds searched, {g.nFail} not found", ok, g.grown⟩
  | .error e g => throw (e ++ "\n" ++ "\n".intercalate g.log.toList)

def shiftExpr (ρ : Nat → Nat) : NistP.Expr → NistP.Expr
  | .var i => .var (ρ i)
  | .const c => .const c
  | .add a b => .add (shiftExpr ρ a) (shiftExpr ρ b)
  | .sub a b => .sub (shiftExpr ρ a) (shiftExpr ρ b)
  | .mul a b => .mul (shiftExpr ρ a) (shiftExpr ρ b)
  | .neg a => .neg (shiftExpr ρ a)
  | .sq a => .sq (shiftExpr ρ a)
  | .smul c a => .smul c (shiftExpr ρ a)

/-- A chain as one program. -/
def flattenChain (c : Chain) : Slp := Id.run do
  let mut lines : Array NistP.Expr := #[]
  let mut place : Array Nat := Array.range c.nIn
  for (s, a) in c.apps do
    let mut loc : Array Nat := #[]
    for e in a do
      match e with
      | .var i => loc := loc.push place[i]!
      | _ => lines := lines.push (shiftExpr (place[·]!) e); loc := loc.push (c.nIn + lines.size - 1)
    for e in s.lines do
      lines := lines.push (shiftExpr (loc[·]!) e); loc := loc.push (c.nIn + lines.size - 1)
    for o in s.outs do place := place.push loc[o]!
  let mut outs := []
  for e in c.outs do
    match e with
    | .var i => outs := outs ++ [place[i]!]
    | _ => lines := lines.push (shiftExpr (place[·]!) e); outs := outs ++ [c.nIn + lines.size - 1]
  pure ⟨c.nIn, lines.toList, outs⟩

end NistP.Arith.Hint
