import NistP.Arith.Hint.Forward
/-!
# Search for certificates: the program modulo `m`, and the entry points

The output elements are expanded down to products of linear forms in operand atoms; every such form
becomes a variable of the inferred program, whose definition is found in the same way.
-/
namespace NistP.Arith.Hint
open Isa Std

structure Var where
  form : Poly
  expr : Expr
  z : Cof
  mz : Cof
  cut : Bool := true
  deriving Inhabited

structure FS where
  m : Int
  ins : List Poly
  weights : HashSet Int
  vars : Array Var := #[]
  residue : Bool := false
  byLead : HashMap Nat (List Nat) := {}
  comp : HashMap Nat Nat := {}      -- atom ↦ the result (of a long product, a carry pass or a call) of which it is a part
  callForm : HashMap Nat (Poly × Nat) := {}
  vrel : HashMap Nat (Poly × Nat) := {}   -- atom ↦ a linear multiple of the modulus with coefficient 1 at it
  echelon : HashMap Nat (Poly × Poly) := {}
  looked : HashSet Nat := {}
  risk : Nat := 0
  deriving Inhabited

abbrev FM := StateT FS M

def addE : Option Expr → Expr → Option Expr
  | none, e => some e
  | some a, e => some (.add a e)
def smulE (c : Int) (e : Expr) : Expr := if c = 1 then e else .smul c e

/-- The derivative with respect to an atom of the quadratic part. -/
def row (m : Int) (e : Poly) (a : Nat) : Poly :=
  let r := (split1 a (pfilter (fun _ n => monoBase ≤ n) e)).2
  centre m (r.addMul (coef r a) (.var a))

def normalise (fs : FS) (f : Poly) : Int × Poly := Id.run do
  if fs.m = 0 then let d : Int := content f; return (d, f.divBy d)
  let some (c, _) := lead f | return (1, f)
  let mut best : Nat × Int × Poly := (0, 1, f)
  for w in fs.weights do
    if let some s := ratio fs.m (c % fs.m) w then
      if let some t := ratio fs.m 1 s then
        let g := centre fs.m (f.scale t)
        let sc := 1 + ((terms g).filter fun x => fs.weights.contains (x.1 % fs.m)).length
        if sc > best.1 then best := (sc, s, g)
  pure (best.2.1, best.2.2)

/-- Splits the quadratic part into products of two linear forms (times a number). -/
def factorise (fs : FS) (e0 : Poly) : M (Option (List (Int × Poly × Poly))) := do
  let m := fs.m
  let mut e := pfilter (fun _ n => monoBase ≤ n) e0
  let mut res := []
  let bits := (← get).bits
  for _ in [0:40] do
    let all := quadVars e
    if all.isEmpty then return some res
    let at' := if all.all bits.contains then all else all.filter (!bits.contains ·)
    let nsq := at'.filter fun a => coef e (Mono.mul a a) = 0
    match nsq with
    | a0 :: _ =>
      let a0 := nsq.foldl max a0
      let (_, ra) := normalise fs (row m e a0)
      let mut b := Poly.nil
      for x in all do
        if coef e (Mono.mul x x) = 0 then
          let r := row m e x
          if psize r = psize ra then
            if let some s := scaleOf m r ra then
              if centre m (r.addMul (-s) ra) == .nil then b := b.addMul s (.var x)
      -- the other factor read off the first, if all its atoms agree on it
      let c0 := (linVars ra).foldl max 0
      if coef e (Mono.mul c0 c0) = 0 then
        if let some i := ratio m 1 (coef ra c0) then
          let rb := centre m ((row m e c0).scale i)
          if psize rb > psize b && (linVars ra).all (fun x => centre m ((row m e x).addMul (-(coef ra x)) rb) == .nil) then b := rb
      if b == .nil then return none
      e := centre m (e.sub (ra.mul b))
      res := (1, ra, b) :: res
    | [] =>
      let a := at'.foldl max 0
      let (_, ra) := normalise fs (row m e a)
      let w := coef ra a
      let some c := ratio m (coef e (Mono.mul a a)) (w * w) | return none
      e := centre m (e.addMul (-c) (ra.mul ra))
      res := (c, ra, ra) :: res
    e := pfilter (fun _ n => monoBase ≤ n) (← reduceBits m e []).1
  pure none

def subIns (fs : FS) (e : Poly) : Poly × List (Int × Nat) := Id.run do
  let mut e := e
  let mut l := []
  for (j, g) in (List.range fs.ins.length).zip fs.ins do
    if let some s := scaleOf fs.m e g then e := centre fs.m (e.addMul (-s) g); l := (s, j) :: l
  pure (e, l.reverse)

/-- Low pieces that share a quotient belong to one result; so do the words of an element that a call returns. -/
def components (p : Pre) (ms : Mults) : M (HashMap Nat Nat × HashMap Nat (Poly × Nat)) := do
  let n := (← get).as.size
  let mut par : Array Nat := Array.range n
  let find := fun (par : Array Nat) (x : Nat) => Id.run do
    let mut x := x
    while par[x]! ≠ x do x := par[x]!
    pure x
  let mut has : HashSet Nat := {}
  let mut ofMono : HashMap Nat Nat := {}
  for (k, c) in p.product do
    if let some i := (← get).st.rep.get k then
      for (_, t) in terms (← fact i).p do
        if monoBase ≤ t || (t ≠ 0 && (← get).kind[t]! matches .quot _) then ofMono := ofMono.insert t c
  let mut first : HashMap Nat Nat := {}
  for a in [1:n] do
    if let some (d, _, false) ← defOf a then
      has := has.insert a
      for (_, t) in terms d do
        if let some c := ofMono[t]? then
          match first[c]? with
          | none => first := first.insert c a
          | some b =>
            let x := find par a
            let y := find par b
            if x ≠ y then par := par.set! (max x y) (min x y)
      for v in linVars d do
        if (← get).kind[v]! matches .quot _ then
          let x := find par a
          let y := find par v
          if x ≠ y then par := par.set! (max x y) (min x y)
          has := has.insert v
  let mut comp : HashMap Nat Nat := {}
  for a in has do comp := comp.insert a (find par a)
  let mut forms : HashMap Nat (Poly × Nat) := {}
  for (q, k) in ms do
    if psize q > 1 && (linVars q).all (!comp.contains ·) then
      forms := forms.insert (n + k) (q, k)
      for v in linVars q do comp := comp.insert v (n + k)
  pure (comp, forms)

/-- Expands the atoms of one result. -/
partial def openComp (fs : FS) (c : Nat) (e : Poly) (z mz : Cof) : M (Poly × Cof × Cof) := do
  if let some (q, k) := fs.callForm[c]? then
    let some s := scaleOf fs.m e q | return (e, z, mz)
    let some p := (← get).st.mults.get k | throw "multiple"
    return (centre fs.m (e.addMul (-s) p), z, (.const (-s), k) :: mz)
  let mut best := 0
  for v in linVars e do
    if v > best && fs.comp[v]? == some c && ((← get).kind[v]! matches .copy ..) then best := v
  if best = 0 then return (e, z, mz)
  let some (_, y, _) ← defOf best | throw "openComp"
  let x := coef e best
  openComp fs c (centre fs.m (e.addMul x (← fact y).p)) ((.const x, y) :: z) mz

def isWide (v : Nat) : M Bool := do let r ← arng v; pure (r.hi - r.lo > 4096)

def partOf (fs : FS) (c : Nat) (e : Poly) : Poly := pfilter (fun _ n => fs.comp[n]? == some c) e
def compsOf (fs : FS) (e : Poly) : List Nat := dedup ((linVars e).filterMap (fs.comp[·]?))

/-- The part is a whole result: nothing wide of it is left when it is expanded. -/
def wholePart (fs : FS) (c : Nat) (part : Poly) : M Bool := do
  let (r, _, _) ← openComp fs c part [] []
  (linVars r).allM fun v => do let g ← arng v; pure (fs.comp[v]? != some c || g.hi - g.lo ≤ 2)

/-- The form is a whole element. -/
def proper (fs : FS) (f : Poly) : M Bool := do
  let mut e := (← expandLin fs.m f id).1
  let mut tried : HashSet Nat := {}
  for _ in [0:40] do
    let cs := (compsOf fs e).filter (!tried.contains ·)
    if cs.isEmpty then break
    let c := cs.foldl max 0
    let part := partOf fs c e
    if ← wholePart fs c part then e := e.sub part
    else
      tried := tried.insert c
      e := (← expandLin fs.m (← openComp fs c e [] []).1 id).1
  let quad := !(quadVars e).isEmpty
  let g ← get
  if (linVars e).any g.mults.contains then e := (← expandAll fs.m true e [] []).1
  e := (subIns fs (pfilter (fun _ n => isLinMono n) e)).1
  for v in linVars e do
    if (← isWide v) && (!quad || (← get).kind[v]! matches .quot _) then return false
  pure true

/-- As `wholePart`, and the products in it are products of whole elements. -/
def wholeResult (fs : FS) (c : Nat) (part : Poly) : M Bool := do
  if !(← wholePart fs c part) then return false
  if fs.callForm.contains c then return true
  let (r, _, _) ← openComp fs c part [] []
  if (quadVars r).isEmpty then return ← proper fs r
  let some ps ← factorise fs (← applyRels fs.m r []).1 | return false
  ps.allM fun (_, a, b) => do pure ((← proper fs a) && (a == b || (← proper fs b)))

def applyV (fs : FS) (e0 : Poly) (mz0 : Cof) : Poly × Cof := Id.run do
  let mut e := e0
  let mut mz := mz0
  if fs.vrel.isEmpty then return (e, mz)
  for _ in [0:200] do
    let some a := (quadVars e).find? fs.vrel.contains | break
    let (d, k) := fs.vrel[a]!
    let cof := (split1 a e).2.scale (-1)
    e := centre fs.m (e.add (d.mul cof)); mz := (cof, k) :: mz
  pure (e, mz)

/-- Where factors are not whole elements: linear relations modulo `m` between the atoms that are multiplied,
found from their definitions (those between the factors in these first), eliminate the newest atom of each. -/
partial def modRelations (drop keep : Bool) (depth : Nat) (atoms : List Nat) : FM Unit := do
  let m := (← get).m
  let mut ds := #[]
  for a in atoms.toArray.qsort (· < ·) do
    if (← get).vrel.contains a || (keep && (← get).looked.contains a) then continue
    ds := ds.push (a, (← applyRels m (← expandAll m true (.var a) [] []).1 []).1)
  if depth > 0 then modRelations false keep (depth - 1) (dedup (ds.toList.flatMap (quadVars ·.2)))
  let ech := (← get).echelon
  let mut basis := if keep then ech else {}
  for (a, v0) in ds do
    if keep then
      if (← get).looked.contains a then continue
      modify fun fs => { fs with looked := fs.looked.insert a }
    let st := (← getThe G).st
    let mut v := (applyV (← get) v0 []).1
    if drop then v := pfilter (fun _ n => !isLinMono n || n = a || (st.atoms.get n).all fun r => r.lo + 4 < r.hi) v
    let mut c := Poly.var a
    let mut indep := false
    while true do
      match v with
      | .cons x n _ =>
        if n = 0 then break
        match basis[n]? with
        | some (w, f) => v := centre m (v.addMul (-x) w); c := centre m (c.addMul (-x) f)
        | none =>
          indep := true
          if let some i := ratio m 1 x then basis := basis.insert n (centre m (v.scale i), centre m (c.scale i))
          break
      | .nil => break
    if !indep then
      let (e, z, mz) ← expandAll m true c [] []
      let (e, z) ← applyRels m e z
      let (e, mz) := applyV (← get) e mz
      let (e, z, mz) ← expandAll m true e z mz
      let (e, z) ← killResidue m e z
      if let some k1 := e.isConst then
        let d := centre m (c.sub (.const k1))
        let k := (← getThe G).st.nM
        emit (.multComb (negCof z) (negCof mz))
        trace fun _ => do pure s!"relation modulo m:{← showPoly d}"
        modify fun fs => { fs with vrel := fs.vrel.insert a (d, k) }
  if keep then modify fun fs => { fs with echelon := basis }

/-- Vectors of eight factors that are multiplied by one common factor, and the common factors. -/
def vectors (f : Fn) : Array (List Nat) × HashSet Nat := Id.run do
  let mut ps : Array (Nat × Nat × Bool) := #[]
  for s in f.body do
    match s with
    | .op .mul52lo (.n a) (.n b) _ => ps := ps.push (a, b, true)
    | .op .mul52hi (.n a) (.n b) _ => ps := ps.push (a, b, false)
    | _ => pure ()
  let mut vs : Array (List Nat) := #[]
  let mut right : HashSet Nat := {}
  for i in List.range ps.size do
    if i + 8 ≤ ps.size then
      let w := (ps.extract i (i + 8)).toList
      for c in [ps[i]!.1, ps[i]!.2.1] do
        if w.all (fun x => (x.1 == c || x.2.1 == c) && x.2.2 == ps[i]!.2.2) then
          let v := w.map fun x => if x.1 == c then x.2.1 else x.1
          if v.eraseDups.length = 8 then
            right := right.insert c
            if !vs.contains v then vs := vs.push v
  pure (vs, right)

/-- Congruences between such vectors (an element and a multiple of it, or sums and shifts of limbs of other factors). -/
def findVecs (f : Fn) (radix : Nat) (outs : List Poly) : FM Unit := do
  let m := (← get).m
  if m = 0 then return
  let (vs, right) := vectors f
  let note := fun (a : Nat) (d : Poly) (z mz : Cof) => show FM Unit from do
    let some s := ratio m 1 (coef d a) | return
    if (← get).vrel.contains a then return
    let k := (← getThe G).st.nM
    let by' := fun (z : Cof) => z.map fun (c, i) => (centre m (c.scale (-s)), i)
    emit (.multComb (by' z) (by' mz))
    trace fun _ => do pure s!"vector relation for {a}:{← showPoly d}"
    modify fun fs => { fs with vrel := fs.vrel.insert a (centre m (d.scale s), k) }
  let mut forms : Array (Poly × Array Int × Bool) := #[]
  for q in outs do
    if psize q = 8 && (quadVars q).isEmpty then forms := forms.push (q, (← evalP q).map (· % m), true)
  for v in vs.qsort fun a b => a.foldl max 0 < b.foldl max 0 do
    let mut q := Poly.nil
    for (i, n) in (List.range 8).zip v do q := q.addMul (pow2 (radix * i)) (← fact (← repN n)).p
    q := centre m q
    if v.all (· < f.nIn) || forms.any (·.1 == q) then continue
    let val := (← evalP q).map (· % m)
    let r := v.any right.contains
    let mut e := q
    let mut z0 : Cof := []
    for a in linVars q do
      if let (some (_, y, true), some n) := (← defOf a, ← atomNode a) then
        if !right.contains n then
          let c := coef e a
          e := centre m (e.addMul c (← fact y).p); z0 := (.const c, y) :: z0
    let (e1, z1) ← expandLin m e (fun o => !o) z0
    let g0 ← getThe G
    if !z0.isEmpty && (quadVars e1).isEmpty && (linVars e1).all (fun a => !(g0.kind[a]! matches .quot _)) then
      if let some a := (linVars q).find? fun a => !(linVars e1).contains a then
        note a (centre m (q.sub e1)) z1 []
        continue
    for (g, gv, gr) in forms do
      let own := fun (x y : Poly) => (linVars x).find? fun a => !(linVars y).contains a
      let (some a, some b) := (own q g, own g q) | continue
      if let some s := ratio m val[0]! gv[0]! then
        if (Array.zipWith (fun x y => (x - s * y) % m == 0) val gv).all id then
          let d := centre m (q.addMul (-s) g)
          if let some (z, mz) ← toZero m d then
            note (if r && !gr then b else a) d z mz
            break
    forms := forms.push (q, val, r)

mutual
/-- The variable and factor with `f = s * var`. -/
partial def varOf (f : Poly) (own : Option Nat := none) : FM (Nat × Int) := do
  let fs ← get
  let try1 := fun (g : Poly) => (scaleOf fs.m f g).bind fun s => if centre fs.m (f.addMul (-s) g) == .nil then some s else none
  for (j, g) in (List.range fs.ins.length).zip fs.ins do
    if let some s := try1 g then return (j, s)
  let ld := ((lead f).map (·.2)).getD 0
  for j in fs.byLead.getD ld [] do
    if let some s := try1 fs.vars[j]!.form then return (fs.ins.length + j, s)
  let (s, g) := normalise fs f
  trace fun _ => do pure s!"var {fs.vars.size} of{← showPoly g}"
  let (e, z, mz) ← exprOf g own
  modify fun fs => { fs with vars := fs.vars.push ⟨g, e, z, mz, true⟩, byLead := fs.byLead.insert ld (fs.vars.size :: fs.byLead.getD ld []) }
  pure (fs.ins.length + (← get).vars.size - 1, s)

/-- Takes whole results out of the linear part as variables; expands the rest. -/
partial def takeParts (e0 : Poly) (z0 mz0 : Cof) (out0 : Option Expr) : FM (Poly × Cof × Cof × Option Expr) := do
  let m := (← get).m
  let mut (e, z) ← expandLin m e0 id z0
  let mut mz := mz0
  let mut out := out0
  let mut tried : HashSet Nat := {}
  while true do
    let fs ← get
    let g ← getThe G
    -- the result with the newest atom that can be expanded
    let mut best := 0
    for v in linVars e do
      if v > best then if let some c := fs.comp[v]? then
        if !tried.contains c && (g.kind[v]! matches .copy .. || fs.callForm.contains c) then best := v
    if best = 0 then break
    let c := fs.comp[best]!
    let part := partOf fs c e
    if psize part > 1 && (← wholeResult fs c part) then
      let (x, s) ← varOf part (some c)
      e := e.sub part; out := addE out (smulE s (.var x))
    else
      if fs.callForm.contains c then tried := tried.insert c
      (e, z, mz) ← openComp fs c e z mz
      (e, z) ← expandLin m e id z
  (e, z, mz) ← expandAll m true e z mz
  pure (e, z, mz, out)

partial def exprOf (f : Poly) (own : Option Nat := none) : FM (Expr × Cof × Cof) := do
  let m := (← get).m
  let (e0, z0, mz0) ← match own with
    | some c => openComp (← get) c f [] []
    | none => pure (f, [], [])
  let mut (e, z, mz, out) ← takeParts e0 z0 mz0 none
  let num := fun (c : Int) => (centre m (.const c)).isConst.getD 0
  for _ in [0:50] do
    (e, mz) := applyV (← get) e mz
    (e, z) ← applyRels m e z
    if !(quadVars e).isEmpty then
      if (terms e).any (fun t => (monoVars t.2).length > 2) then throw s!"degree above two:{← showPoly e}"
      let mut ps? ← factorise (← get) e
      let mut late := 0
      for _ in [0:12] do
        let fs ← get
        let good ← match ps? with
          | some ps => ps.allM fun (_, a, b) => do pure ((← proper fs a) && (← proper fs b))
          | none => pure false
        if good then break
        if late < 3 then
          late := late + 1
          if m = 0 then relations (quadVars e); (e, z) ← applyRels m e z
          else
            modRelations (late = 3) (late = 2) (if late = 2 then 30 else 0) (quadVars e)
            (e, mz) := applyV (← get) e mz
        else if (ps?.getD []).length ≤ 4 && ps?.isSome && (← get).risk < 6 then
          modify fun fs => { fs with risk := fs.risk + 1 }
          break
        else
          for v in linVars e do
            if let .quot l := (← getThe G).kind[v]! then trace fun _ => do pure s!"left {v} {hexI (coef e v)}:{← showPoly (← fact l).p}"
          throw s!"cannot factor into whole elements:{← showPoly e}; linear part{← showPoly (subIns fs (pfilter (fun _ n => n < monoBase) e)).1}; factors{String.join (← ((ps?.getD []).take 6).mapM fun (_, a, b) => do pure s!"\n  {← proper fs a}{← showPoly a}\n  * {← proper fs b}{← showPoly b}")}"
        ps? ← factorise fs e
      let some ps := ps? | throw s!"cannot factor:{← showPoly e}"
      for (c, a, b) in ps do
        e := centre m (e.addMul (-c) (a.mul b))
        let (x, s) ← varOf a
        let (y, t) ← varOf b
        out := addE out (smulE (num (c * s * t)) (if x = y then .sq (.var x) else .mul (.var (min x y)) (.var (max x y))))
      (e, z) ← reduceBits m e z
    let (e', z', mz', out') ← takeParts e z mz out
    let fin := e' == e
    (e, z, mz, out) := (e', z', mz', out')
    if fin then break
  if !(← getThe G).opts.zero.isEmpty then
    for v in linVars e do
      if let some (_, y) := (← getThe G).rel[v]? then
        let c := Poly.const (coef e v)
        e := centre m (e.add ((← fact y).p.mul c)); z := (c, y) :: z
  let (e', l) := subIns (← get) e
  e := e'
  for (s, j) in l do out := addE out (smulE s (.var j))
  (e, z) ← killResidue m e z
  match e.isConst with
  | some 0 => pure ()
  | some c => out := addE out (.const c)
  | none =>
    modify fun fs => { fs with residue := true }
    if (← getThe G).log.size < 40 then say s!"residue:{← showPoly e}"
  pure (out.getD (.const 0), z, mz)
end

def mulVars : Expr → List Nat
  | .mul a b => allVars a ++ allVars b
  | .sq a => allVars a
  | .add a b | .sub a b => mulVars a ++ mulVars b
  | .neg a | .smul _ a => mulVars a
  | _ => []
where allVars : Expr → List Nat
  | .var i => [i]
  | .const _ => []
  | .add a b | .sub a b | .mul a b => allVars a ++ allVars b
  | .neg a | .smul _ a | .sq a => allVars a

/-! ## Sample inputs -/

def rnd (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 128
def draw (s : Nat) (r : Rng) (edge : Bool) : Nat × Int :=
  let s := rnd (rnd s)
  let x : Nat := s / 2 ^ 40
  let u := r.lo + (x : Int) % (r.hi - r.lo + 1)
  (s, if edge then match (s / 2 ^ 30) % 4 with | 0 => r.lo | 1 => u | _ => r.hi else u)

/-- Sets the words `ws` (with positive weights) to digits of `t`. -/
def setDigits (d : Side) (x : Array Int) (ws : List (Nat × Int)) (t : Int) : Array Int := Id.run do
  let mut x := x
  let mut t := ws.foldl (fun a w => a - w.2 * (wordRng d.words w.1).lo) t
  for (i, c) in ws.toArray.qsort (fun a b => a.2 > b.2) do
    let r := wordRng d.words i
    let q := max 0 (min (t / c) (r.hi - r.lo))
    x := x.set! i (r.lo + q); t := t - c * q
  pure x

def feExpr (e : Fe) : NistP.Expr := e.foldl (fun a t => .add a (.smul t.2 (.var t.1))) (.const 0)

/-- Makes the expression equal to `v` (modulo `k`) by changing its first word, or the words of the same sign as the first. -/
def solveSample (d : Side) (x : Array Int) (e : NistP.Expr) (v k : Int) : Array Int := Id.run do
  let ws := linearWords e
  let (i, c) :: _ := ws | return x
  let val := fun (x : Array Int) => relVal (x[·]!) e
  let rest := val (x.set! i 0)
  if k = 0 && (v - rest) % c = 0 then
    let y := (v - rest) / c
    let r := wordRng d.words i
    if r.lo ≤ y && y ≤ r.hi then return x.set! i y
  let grp := (ws.filter fun w => w.2.sign = c.sign).map fun w => (w.1, w.2 * c.sign)
  let x0 := grp.foldl (fun x w => x.set! w.1 0) x
  let t := (v - val x0) * c.sign
  let base := grp.foldl (fun a w => a + w.2 * (wordRng d.words w.1).lo) 0
  setDigits d x grp (if k = 0 then t else base + (t - base) % k)

/-- Inputs within the ranges.  An equation fixes its first word (or the words of its sign). -/
def plainExpr : NistP.Expr → NistP.Expr
  | .var i => .var (i % vbase)
  | .const c => .const c
  | .add a b => .add (plainExpr a) (plainExpr b)
  | .sub a b => .sub (plainExpr a) (plainExpr b)
  | .mul a b => .mul (plainExpr a) (plainExpr b)
  | .neg a => .neg (plainExpr a)
  | .smul c a => .smul c (plainExpr a)
  | .sq a => .sq (plainExpr a)

def sampleInputs (d0 : Side) (nIn n : Nat) : Except String (Array (List W)) := do
  let views := (sideIdx d0).filter (· ≥ vbase)
  let idx := fun i => (views.find? (· % vbase == i)).getD i
  let d : Side := { words := d0.words.map fun (i, r) => (i % vbase, r), sums := d0.sums.map fun (e, r) => (e.map fun (i, c) => (i % vbase, c), r),
                    elems := d0.elems.map (·.map fun (i, c) => (i % vbase, c)), rels := d0.rels.map fun (e, r) => (plainExpr e, r),
                    dvds := d0.dvds.map fun (e, k) => (plainExpr e, k) }
  let mut res := #[]
  let mut s := 12345
  let mut tries := 0
  let rng := (Array.range nIn).map fun i => wordRng d0.words (idx i)
  let mut why := ""
  while res.size < n do
    tries := tries + 1
    if tries > 3000 then throw s!"no sample inputs found within the assumed sums: {why}"
    let edge := 2 * res.size ≥ n && tries < 300
    let mut x : Array Int := #[]
    for i in List.range nIn do
      let (s', v) := draw s rng[i]! edge
      s := s'; x := x.push v
    for (e, k) in d.dvds do
      if let .var i := e then
        let y := x[i]! - x[i]! % k
        x := x.set! i (if y < rng[i]!.lo then y + k else y)
    for (e, r) in d.sums do
      if r.lo < r.hi && tries % 2 = 0 then
        -- shrink the heaviest word until the sum fits
        for (i, c) in (e.toArray.qsort (fun a b => a.2.natAbs > b.2.natAbs)).extract 0 1 do
          let v := e.foldl (fun a t => a + t.2 * x[t.1]!) 0
          if v > r.hi || v < r.lo then
            x := x.set! i (if tries % 4 = 0 then x[i]! + (r.lo + (r.hi - r.lo) * (x[i]! % 64) / 64 - v) / c else x[i]! / 4)
    for _ in [0:12] do
      for (e, r) in d.sums do
        if r.lo < r.hi && e.all (·.2.natAbs ≤ 64) then
          let v := e.foldl (fun a t => a + t.2 * x[t.1]!) 0
          for (i, c) in e do
            if (v < r.lo && c < 0) || (v > r.hi && c > 0) then
              x := x.set! i (rng[i]!.lo + (x[i]! - rng[i]!.lo) / 2)
    for _ in [0:3] do
      for (e, r) in d.sums do
        if r.lo = r.hi && e.foldl (fun a t => a + t.2 * x[t.1]!) 0 ≠ r.lo then x := solveSample d x (feExpr e) r.lo 0
      for (e, k) in d.dvds do
        if !(e matches .var _) && relVal (x[·]!) e % k ≠ 0 then x := solveSample d x e 0 k
      for (e, r) in d.rels do
        let v := relVal (x[·]!) e
        if r.lo = r.hi then
          if v ≠ r.lo then x := solveSample d x e r.lo 0
        else if v < r.lo || r.hi < v then
          if let (i, c) :: _ := linearWords e then
            x := x.set! i ((r.lo + (r.hi - r.lo) * (1 + x[i]! % 62) / 64 - (v - c * x[i]!)) / c)
    let y := x
    match (List.range nIn).find? (fun i => y[i]! < rng[i]!.lo || rng[i]!.hi < y[i]!),
      d.sums.findIdx? (fun (e, r) => let v := e.foldl (fun a t => a + t.2 * y[t.1]!) 0; v < r.lo || r.hi < v),
      d.rels.findIdx? (fun (e, r) => let v := relVal (y[·]!) e; v < r.lo || r.hi < v),
      d.dvds.findIdx? (fun (e, k) => relVal (y[·]!) e % k ≠ 0) with
    | none, none, none, none => res := res.push (x.toList.zipIdx.map fun (v, i) =>
        if idx i < vbase then BitVec.ofInt 64 v else F64.round false (v * pow2 (idx i / vbase - 1)) 0)
    | a, b, c, e => why := s!"word {a}, sum {b}, relation {c}, divisor {e}"
  pure res

structure Result where
  spec : Spec
  cert : List Cmd
  final : Final
  log : Array String
  complete : Bool
  grown : Array (Nat × Spec × List Cmd × Final) := #[]
  deriving Inhabited

/-- One pass.  If `infer`, the program of the specification and the ranges of output words that
it does not name are inferred. -/
def pass (spec : Spec) (infer : Bool) (f : Fn) (p : Pre) : M (Spec × Final × Bool) := do
  let m : Int := spec.m
  modify fun g => { g with vals := p.vals, flin := linearUses f p.live p.foperand }
  let inIdx := HashSet.ofList (sideIdx spec.inp)
  modify fun g => { g with vals := p.vals }
  for i in sideIdx spec.inp do
    if i ≥ vbase then wordAtom p i (spec.inp.words.get i).lo (.input i); setGrid (i % vbase) (i / vbase - 1)
  for i in List.range f.nIn do
    if (← get).grid.contains i then continue
    if p.live.contains i || inIdx.contains i then wordAtom p i (spec.inp.words.get i).lo (.input i)
  assume spec.inp id true
  indexElems spec.inp.elems id
  trace fun _ => pure "forward: inputs done"
  let inPolys ← spec.inp.elems.mapM fun e => do
    let some q := (← get).st.feOf spec.inp.words (inAt f.nIn) e | throw "input element"
    pure q
  for j in List.range spec.inp.elems.length do emit (.feIn j)
  for i in List.range f.nIn do if p.live.contains i && !(← get).grid.contains i then settle p i
  let ms ← forward p f
  trace fun _ => pure "forward done"
  for i in sideIdx spec.out do let _ ← sideAtom f.outs i
  let at' := fun i => (listAt f.outs i).getD (.c 0)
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
        if i ≥ vbase then tighten (← rep (.n k))
        emit (.refine (← rep (.n k)) 1 [])
        let x ← fact (← rep (.n k))
        if !(← get).opts.keepSpec && x.r.hi - x.r.lo < pow2 64 then words := words ++ [(i, x.r)]
        else rebind k (← canon (← rep (.n k)) 0 64)
  let sums ← spec.out.sums.mapM fun e => do
    let s ← sumFact words at' e.1 e.2
    pure s
  for (e, s) in spec.out.sums.zip sums do
    let x ← fact s
    if !x.r.within e.2.lo e.2.hi then ok := false; say s!"output sum in {hexI x.r.lo}..{hexI x.r.hi}"
  let (more, ok') ← sideHints { spec.out with words } at'
  ok := ok && ok'
  let sums := sums ++ more
  let mut outs := []
  for e in spec.out.elems do
    match (← get).st.feOf words (fun i => some (at' i)) e with
    | some q => outs := outs ++ [centre m q]
    | none => if (← get).opts.relaxed then outs := outs ++ [.nil] else throw "output element"
  let ws := (spec.inp.elems ++ spec.out.elems).foldl (fun (s : HashSet Int) e => e.foldl (fun s t => s.insert (if m = 0 then t.2 else t.2 % m)) s) {}
  let (comp, callForm) ← components p ms
  -- assumed congruences between input elements are used in all products
  let mut vrel : HashMap Nat (Poly × Nat) := {}
  for (a, k) in (← get).mults do
    if let (.word n, some q) := ((← get).kind[a]!, (← get).st.mults.get k) then
      if n < f.nIn && coef q a = 1 && (quadVars q).isEmpty then vrel := vrel.insert a (centre m q, k)
  let fs0 : FS := { m, comp, callForm, vrel, ins := inPolys.map (centre m), weights := ws }
  let nI := spec.inp.elems.length
  let radix := ((spec.inp.elems.headD []).getD 1 (0, 1)).2.toNat.log2
  let (res, fs) ← (do
    if (← getThe G).opts.vectors && !(← getThe G).opts.relaxed then findVecs f radix outs
    outs.mapM fun o => do
      if !infer && ((mulVars' spec).isEmpty || !(← getThe G).callLog.isEmpty) && !(← getThe G).opts.relaxed then pure (Expr.const 0, [], []) else
      try exprOf o catch e => if infer && !(← getThe G).opts.relaxed then throw e else pure (Expr.const 0, [], [])).run fs0
  if (← get).opts.relaxed then return (spec, ⟨[], []⟩, false)
  if infer then
    let lines := fs.vars.toList.map (·.expr) ++ res.map (·.1)
    let prog : Slp := ⟨nI, lines, (List.range res.length).map (nI + fs.vars.size + ·)⟩
    let spec := { spec with prog, out := { spec.out with words } }
    modify fun g => { g with cx := { g.cx with spec }, st := { g.st with lines, nV := nI } }
    if fs.residue then return (spec, ⟨sums, []⟩, false)
    for (j, v) in (List.range fs.vars.size).zip fs.vars.toList do
      emit .line; emit (.cut (nI + j) v.form [] v.z v.mz)
    for _ in res do emit .line
    pure (spec, ⟨sums, res.map (·.2)⟩, ok)
  else
    let spec := { spec with out := { spec.out with words } }
    modify fun g => { g with cx := { g.cx with spec } }
    let cutVars := mulVars' spec
    let formVals ← fs.vars.mapM fun v => evalP v.form
    let ok0 := ok
    let act : FM (Final × Bool) := do
      let mut j := nI
      -- the lines follow the calls: the arguments of each, then its results
      for (as, rs) in (← getThe G).callLog do
        for g in as do
          emit .line
          let some q := (← getThe G).st.fe.get j | throw "line"
          let (e, z, mz) ← reduceZero m false (g.sub q)
          if e != .nil then throw s!"argument, line {j}:{← showPoly e}"
          emit (.cut j g [] z mz); j := j + 1
        for (g, k) in rs do
          emit .line; emit (.cut j g [] [] [(.const (-1), k)]); j := j + 1
      for _ in spec.prog.lines.drop (j - nI) do
        emit .line
        if cutVars.contains j then
          let some q := (← getThe G).st.fe.get j | throw "line"
          let qv ← evalP q
          for (v, fv) in fs.vars.zip formVals do
            if let some s := ratio m qv[0]! fv[0]! then
              if (Array.zipWith (fun x y => (x - s * y) % m == 0) qv fv).all id then
                let g := centre m (v.form.scale s)
                if let some (z, mz) ← toZero m (g.sub q) then emit (.cut j g [] z mz); break
        j := j + 1
      let mut hs := []
      let mut ok2 := ok0
      for (o, v) in outs.zip spec.prog.outs do
        let some q := (← getThe G).st.fe.get v | throw "result"
        let (e, z, mz) ← reduceZero m false (o.sub q)
        match ← (if e == .nil then pure (some (z, mz)) else toZero m (o.sub q)) with
        | some h => hs := hs ++ [h]
        | none => ok2 := false
      pure (⟨sums, hs⟩, ok2)
    let ((fin, ok3), _) ← act.run fs
    pure (spec, fin, ok3)
where mulVars' (s : Spec) : List Nat := (s.prog.lines.flatMap mulVars).filter (· ≥ s.inp.elems.length)

def nodeArray (fn : Nat → List W → List W) (f : Fn) (x : List W) : Array W :=
  f.body.foldl (Stmt.exec fn) (x.toArray ++ Array.replicate (f.nIn - x.length) 0 |>.extract 0 f.nIn)
@[noinline] def lookup (v : Array W) (i : Nat) : W := v.getD i 0

/-- Finds a certificate for `f`.  `fn` runs the called functions on sample inputs. -/
def search (spec : Spec) (infer : Bool) (calls : List (Nat × Spec)) (fn : Nat → List W → List W) (f : Fn)
    (opts : Opts := {}) : Except String Result := do
  let xs ← sampleInputs spec.inp f.nIn opts.samples
  let calls' := if opts.grow.isNone then calls else calls.map fun e =>
    (e.1, { e.2 with inp := { e.2.inp with words := e.2.inp.words.filter (·.1 ≥ vbase) } })
  let xs := opts.zero.foldl (init := xs) fun xs d =>      -- masks that are given as inputs
    match (numbered f.nIn f.body).find? (·.1 == d) with
    | some (_, .op .add (.n y) (.n m) _) => xs.map fun x => x.set m (-(nodeArray fn f x)[y]!)
    | _ => xs
  let xs := xs.filter fun x => let v := nodeArray fn f x; opts.zero.all fun d => v[d]! == 0
  let opts := { opts with samples := xs.size }
  let p := { prepass f spec.out calls' (zero := opts.zero) with vals := (xs.map (nodeArray fn f)).map lookup }
  let start := fun (o : Opts) (r : HashMap Nat (List (Int × Nat) × Int)) =>
    ({ cx := ⟨spec, f.nIn, calls⟩, st := { initSt spec f with guess := opts.zero.map (·, ⟨-1, 0⟩) }, opts := o, relNodes := r } : G)
  let rel := fun (o : Opts) => if p.foperand.isEmpty then {} else
    match (pass spec infer f p).run (start { o with relaxed := true, lateRel := true } {}) with
    | .ok _ g => g.relNodes
    | .error _ g => g.relNodes
  let once := fun (o : Opts) => match (pass spec infer f (if o.vectors then multiples o.signed f p else p)).run (start o (rel o)) with
    | .ok (s, fin, ok) g =>
      Except.ok (⟨s, g.cmds.toList, fin, g.log.push s!"{g.cmds.size} commands, {g.st.nA} atoms, {g.nRef} bounds searched, {g.nFail} not found, {g.nSteps} steps, {g.nLP} programs ({g.lpUsed}), {g.rel.size} relations", ok, g.grown⟩ : Result)
    | .error e g => Except.error (e ++ "\n" ++ "\n".intercalate (g.log.toList.take 20))
  match once opts with
  | .error e => if spec.inp.dvds.isEmpty then .error e else once { opts with vectors := true, plain := true }
  | r => r

/-- For use inside `native_decide`: search, then check. -/
def searchAndCheck (spec : Spec) (calls : List (Nat × Spec)) (fn : Nat → List W → List W) (f : Fn) (opts : Opts := {}) : List Cmd × Final :=
  match search spec false calls fn f { opts with keepSpec := true } with
  | .ok r => (r.cert, r.final)
  | .error _ => ([], ⟨[], []⟩)

end NistP.Arith.Hint
