import NistP.Arith.Hint.Base
/-!
# Search for certificates: ranges
-/
namespace NistP.Arith.Hint
open Isa Std

/-! ## Bounds by elimination -/

def addLong (i : Nat) : M Unit := do
  let a := (pvars (← fact i).p).foldl max 0
  modify fun g => { g with extraBy := g.extraBy.insert a (i :: g.extraBy.getD a []) }

/-- Notes a bounded sum of words. -/
def noteSum (i : Nat) : M Unit := do
  let p := (← fact i).p
  let top := (terms p).foldl (fun (b : Int × Nat) t => if t.1.natAbs > b.1.natAbs && isLinMono t.2 then t else b) (0, 0)
  modify fun g => { g with extras := i :: g.extras, given := g.given.insert p i }
  addLong i
  let qs := quadVars p
  if !qs.isEmpty then
    if let some a := (linVars p).find? (!qs.contains ·) then modify fun g => { g with sumDef := g.sumDef.insert a i }
  else if top.2 ≠ 0 && top.1.natAbs > 64 then modify fun g => { g with sumDef := g.sumDef.insert top.2 i }

def defFact (g : G) (v : Nat) (copies : Bool) : Option Nat :=
  match g.kind[v]! with
  | .quot l => some (g.lowZ.getD l l)
  | .copy z _ _ => if copies then some z else none
  | .word _ => g.sumDef[v]?

inductive Item where
  | fact (i : Nat)
  | relMul (z : Nat) (cof : Poly)
  | prod (a b : Poly)               -- a product of two forms that are not negative
  deriving Inhabited

/-- A combination: multiplier, and items with coefficients relative to the multiplier at their time. -/
structure Combo where
  k : Int := 1
  items : List (Int × Int × Item) := []
  deriving Inhabited

def Combo.real (c : Combo) : M (Int × Lin) := do
  let mut l := []
  for (x, k, it) in c.items do
    let i ← match it with
      | .fact i => pure i
      | .relMul z cof => do fMul z (← polyFact cof)
      | .prod a b => do
        let x ← polyFact a
        let y ← polyFact b
        if psize a > 2 then emit (.refine x 1 [])
        if psize b > 2 then emit (.refine y 1 [])
        fMul x y
    l := (x * (c.k / k), i) :: l
  pure (c.k, l)

structure Best where
  lo : Int
  hi : Int
  clo : Combo := {}
  chi : Combo := {}
  deriving Inhabited

/-- Bounds of `p` under `asg`; split atoms are eliminated newest first until the wanted range is reached. -/
partial def elim (p0 : Poly) (lo hi : Int) (asg : List (Nat × Int)) (first : Option (Int × Nat)) (copies : Bool := false) (fuel : Nat := 2000) (exact : Bool := false) (byAge : Bool := false) : M Best := do
  let mut p := p0
  let mut cb : Combo := {}
  let mut e : Rng := .pt 0
  if let some (c, i) := first then
    let f ← fact i
    p := p.addMul c f.p; e := f.r.scale c; cb := { cb with items := [(c, 1, .fact i)] }
  p := psubst asg p
  let r := (← prange p).sub e
  let mut b : Best := { lo := r.lo, hi := r.hi, clo := cb, chi := cb }
  let mut below := monoBase
  let mut tied := false
  let mut n := 0
  while !(lo ≤ b.lo && b.hi ≤ hi) && n < fuel do
    n := n + 1
    let g ← get
    let mut q := 0
    for v in linVars p do
      if v > q && v < below then
        if let some l := defFact g v copies then
          if !exact || coef p v % (max 1 (coef (← fact l).p v).natAbs : Nat) = 0 then q := v
    let rs := (quadVars p).filter fun v => v > q && g.rel.contains v
    if let v :: _ := rs then
      let (_, z) := g.rel[v]!
      let (_, cof) := split1 v p
      p := p.add ((psubst asg (← fact z).p).mul cof)
      cb := { cb with items := (1, cb.k, .relMul z cof) :: cb.items }
      if rs.length > 1 || (quadVars p).contains v then continue
    else
      if q = 0 then
        if byAge && !tied then
          tied := true
          let old := g.rel
          let qs := quadVars p
          relations (qs.filter (!g.relB.contains ·))
          modify fun g => { g with relB := g.rel.fold (fun m k v => if old.contains k then m else m.insert k v) g.relB, rel := old }
          for _ in [0:2] do
            for v in qs do
              if let some (_, z) := (← get).relB[v]? then
                let cof := (split1 v p).2
                if cof != .nil then
                  p := p.add ((psubst asg (← fact z).p).mul cof)
                  cb := { cb with items := (1, cb.k, .relMul z cof) :: cb.items }
          let r := ((← prange p).sub e).exactDiv cb.k
          if r.lo > b.lo then b := { b with lo := r.lo, clo := cb }
          if r.hi < b.hi then b := { b with hi := r.hi, chi := cb }
          continue
        let v := if copies || byAge then ((quadVars p).filter fun v => g.kind[v]! matches .copy ..).foldl max 0 else 0
        let .copy z _ _ := g.kind[v]! | break
        let (_, cof) := split1 v p
        p := p.add ((psubst asg (← fact z).p).mul cof)
        cb := { cb with items := (1, cb.k, .relMul z cof) :: cb.items }
        below := monoBase
        let r := ((← prange p).sub e).exactDiv cb.k
        if r.lo > b.lo then b := { b with lo := r.lo, clo := cb }
        if r.hi < b.hi then b := { b with hi := r.hi, chi := cb }
        if psize p > 1000 then break
        continue
      below := q
      let some l := defFact g q copies | break
      let f ← fact l
      let fp := psubst asg f.p
      let u := coef p q
      let w := coef fp q
      if w = 0 then continue
      let d : Int := Int.gcd u w
      let m1 : Int := w.natAbs / d
      let m2 := -(u * m1 / w)
      p := (p.scale m1).addMul m2 fp
      e := (e.scale m1).add (f.r.scale m2)
      cb := { k := cb.k * m1, items := (m2, cb.k * m1, .fact l) :: cb.items }
    let r := ((← prange p).sub e).exactDiv cb.k
    if r.lo > b.lo then b := { b with lo := r.lo, clo := cb }
    if r.hi < b.hi then b := { b with hi := r.hi, chi := cb }
  modify fun g => { g with nSteps := g.nSteps + n }
  if byAge then trace fun _ => pure s!"by age: {n} steps, {psize p} terms, {b.lo / pow2 58} .. {b.hi / pow2 58}"
  pure b

/-! ## Bounds by linear programming -/

abbrev Row := Array (Nat × Rat)   -- sorted by column

def Row.addMul (a : Row) (k : Rat) (b : Row) : Row := Id.run do
  let mut r : Row := Array.mkEmpty (a.size + b.size)
  let mut i := 0
  let mut j := 0
  while i < a.size || j < b.size do
    if j ≥ b.size || (i < a.size && a[i]!.1 < b[j]!.1) then r := r.push a[i]!; i := i + 1
    else if i ≥ a.size || b[j]!.1 < a[i]!.1 then r := r.push (b[j]!.1, k * b[j]!.2); j := j + 1
    else
      let x := a[i]!.2 + k * b[j]!.2
      if x ≠ 0 then r := r.push (a[i]!.1, x)
      i := i + 1; j := j + 1
  pure r

def Row.get (a : Row) (c : Nat) : Rat := match a.binSearch (c, 0) (fun x y => x.1 < y.1) with
  | some x => x.2
  | none => 0

/-- An upper bound of `p` under `asg` by the dual simplex method over the facts that define the newest
`size` atoms on which it depends.  Columns: monomials, then `big + fact` for the values of facts. -/
def lpMax (p0 : Poly) (target : Int) (asg : List (Nat × Int)) (size : Nat) : M (Option Combo) := do
  let key := (p0, target, (asg.toArray.qsort fun x y => x.1 < y.1).toList, size)
  if (← get).lpFail.contains key then return none
  modify fun g => { g with nLP := g.nLP + 1, lpFail := g.lpFail.insert key }
  let g ← get
  if g.lpUsed > g.opts.lpWork + 2000 * g.st.cur then return none
  let big := 2 ^ 100
  let toRow := fun (p : Poly) => ((terms p).map fun (c, m) => (m, (c : Rat))).toArray.reverse
  let p := psubst asg p0
  -- the facts: defining facts of atoms, newest first, then further facts over the same atoms
  let mut front : List Nat := linVars p
  let mut inside : HashSet Nat := (pvars p).foldl (·.insert ·) {}
  let mut defs : Array (Nat × Nat × Poly) := #[]
  let mut more : Array (Nat × Poly) := #[]
  for (c, _) in asg do
    if let some l := defFact g c true then
      let q := psubst asg (← fact l).p
      more := more.push (l, q)
      for v in linVars q do if !inside.contains v then inside := inside.insert v; front := v :: front
  let mut pool := g.extras.take 60
  for _ in [0:3] do
    while defs.size < size && !front.isEmpty do
      let a := front.foldl max 0
      front := front.filter (· ≠ a)
      let l? := match g.kind[a]! with | .quot l => some l | .copy z _ _ => some z | _ => none
      if let some l := l? then
        let q := psubst asg (← fact l).p
        if coef q a ≠ 0 then
          defs := defs.push (a, l, q)
          for v in pvars q do
            if !inside.contains v then
              inside := inside.insert v
              if coef q v ≠ 0 then front := v :: front
    let mut rest := []
    for v in inside do
      for l in g.extraBy.getD v [] do if !pool.contains l && !more.any (·.1 == l) then pool := l :: pool
    for l in pool do
      let q := psubst asg (← fact l).p
      let vs := pvars q
      if !vs.isEmpty && inside.contains (vs.foldl max 0) && !defs.any (·.2.1 == l) && more.size < 24 then
        more := more.push (l, q)
        for v in vs do if !inside.contains v then inside := inside.insert v; front := v :: front
      else rest := l :: rest
    pool := rest
  let bound := fun (c : Nat) => (if c ≥ big then (g.st.facts.get (c - big)).map (·.r) else Mono.range g.st.atoms c c).getD default
  -- rows of the basic columns, oldest atom first
  let mut rows : Array (Nat × Row) := #[]
  let mut pos : HashMap Nat Nat := {}
  let reduce := fun (rows : Array (Nat × Row)) (pos : HashMap Nat Nat) (r : Row) => Id.run do
    let mut out : Row := r.filter fun x => !pos.contains x.1
    for (c, k) in r do if let some t := pos[c]? then out := out.addMul k rows[t]!.2
    pure out
  for (a, l, q) in (defs.qsort fun x y => x.1 < y.1) do
    let r := reduce rows pos (toRow q)
    let w := r.get a
    if w = 0 then continue
    -- s = w a + rest
    let r := (Row.addMul #[(big + l, 1 / w)] (-1 / w) (r.filter (·.1 ≠ a)))
    pos := pos.insert a rows.size; rows := rows.push (a, r)
  for (l, q) in more do
    let r := reduce rows pos (toRow q)
    pos := pos.insert (big + l) rows.size; rows := rows.push (big + l, r)
  let mut obj := reduce rows pos (toRow p)
  let mut atHi : HashMap Nat Bool := obj.foldl (fun h x => h.insert x.1 (x.2 > 0)) {}
  let mut bnd : HashMap Nat Rng := {}
  for (c, r) in rows.push (0, obj) do
    bnd := bnd.insertIfNew c (bound c)
    for (j, _) in r do if !bnd.contains j then bnd := bnd.insert j (bound j)
  let value := fun (r : Row) => r.foldl (fun (s : Rat) (c, k) =>
    s + k * (if atHi.getD c false then bnd[c]!.hi else bnd[c]!.lo : Int)) 0
  let mut vals := rows.map fun x => value x.2
  let mut ov := value obj
  let mut work := rows.foldl (· + ·.2.size) 0
  let result := fun (obj : Row) =>
    let ms := obj.filter (·.1 ≥ big)
    let k : Nat := ms.foldl (fun a x => Nat.lcm a x.2.den) 1
    ({ k := k, items := ms.toList.map fun (c, x) => (-(x * k).num, k, .fact (c - big)) } : Combo)
  let mut res := none
  let long := if size < 400 then 1 else g.opts.lpLong
  for _ in [0:300 * long] do
    if ov.floor ≤ target then res := some (result obj); break
    if work > 400000 * long then break
    let mut best : Option (Nat × Bool × Rat) := none
    for t in [0:rows.size] do
      let b := bnd[rows[t]!.1]!
      let v := vals[t]!
      if v > (b.hi : Int) || v < (b.lo : Int) then
        let up := decide (v > (b.hi : Int))
        let x := (if up then v - (b.hi : Int) else (b.lo : Int) - v) / (b.hi - b.lo + 1 : Int)
        if best.all (·.2.2 < x) then best := some (t, up, x)
    let some (t, up, _) := best | break
    let (c, r) := rows[t]!
    -- entering column: can move the row in the needed direction, at the least loss
    let mut ent : Option (Nat × Rat × Rat) := none
    for (j, k) in r do
      let b := bnd[j]!
      if b.lo = b.hi then continue
      if (k > 0) == (atHi.getD j false == up) then
        let o := obj.get j
        let ratio := (if o < 0 then -o else o) / (if k < 0 then -k else k)
        if ent.all (ratio < ·.2.2) then ent := some (j, k, ratio)
    match ent with
    | none =>
      -- the case is impossible: the row alone bounds everything
      let sg : Rat := if up then 1 else -1
      let gap := if up then vals[t]! - (bnd[c]!.hi : Int) else (bnd[c]!.lo : Int) - vals[t]!
      let huge : Rat := (((ov - (target : Int)) / gap).floor + 1 : Int)
      res := some (result (obj.addMul (-sg * huge) (Row.addMul r (-1) #[(c, 1)])))
      break
    | some (j, k, _) =>
      let d := (((if up then bnd[c]!.hi else bnd[c]!.lo : Int) : Rat) - vals[t]!) / k
      let xj : Rat := ((if atHi.getD j false then bnd[j]!.hi else bnd[j]!.lo : Int) : Rat)
      let nr := Row.addMul #[(c, 1 / k)] (-1 / k) (r.filter (·.1 ≠ j))
      for u in [0:rows.size] do
        if u = t then rows := rows.set! u (j, nr); vals := vals.set! u (xj + d)
        else
          let x := rows[u]!
          let y := x.2.get j
          if y ≠ 0 then
            work := work + x.2.size + nr.size
            rows := rows.set! u (x.1, Row.addMul (x.2.filter (·.1 ≠ j)) y nr); vals := vals.set! u (vals[u]! + y * d)
      let y := obj.get j
      if y ≠ 0 then obj := Row.addMul (obj.filter (·.1 ≠ j)) y nr; ov := ov + y * d
      atHi := atHi.insert c up
  modify fun g => { g with lpUsed := g.lpUsed + work }
  trace fun _ => pure s!"lp {asg} size {size} rows {rows.size} more {more.size} work {work} found {res.isSome} gap 2^{(ov.floor - target).natAbs.log2}"
  pure res

def brief (p : Poly) (k : Int) : M String := do
  let mut s := ""
  for (c, m) in terms p do s := s ++ s!" {Float.ofInt (c * 1000 * pow2 64 / k) / 1000}*{monoVars m}"
  for v in pvars p do
    let r ← arng v
    let t := match (← get).kind[v]! with | .quot _ => "q" | .copy _ n o => s!"c{n}{o}" | .word n => s!"w{n}"
    s := s ++ s!" <{v} {t} {Float.ofInt r.lo / Float.ofInt (pow2 58)}..{Float.ofInt r.hi / Float.ofInt (pow2 58)}>"
  pure s

/-- Eliminates the pieces of the column sums. -/
def columns (p0 : Poly) (cb0 : Combo) (e0 : Int) (floor : Nat := monoBase) : M (Poly × Combo × Int) := do
  let mut p := p0
  let mut cb := cb0
  let mut e := e0          -- lower end of the sum of the items
  let mut below := monoBase
  for _ in [0:600] do
    let g ← get
    let qv := quadVars p
    if let some v := qv.find? g.rel.contains then
      let z := g.rel[v]!.2
      let cof := (split1 v p).2
      p := p.add ((← fact z).p.mul cof); cb := { cb with items := (1, cb.k, .relMul z cof) :: cb.items }
      continue
    let old := qv.foldl min (if floor = monoBase then floor else floor - 1)
    let q := ((linVars p).filter fun v => v < below && (old = monoBase || v > old) && !qv.contains v && g.kind[v]! matches .quot _).foldl max 0
    let .quot l := g.kind[q]! | break
    below := q
    let f ← fact l
    let u := coef p q
    let w := coef f.p q
    if w = 0 then continue
    let m1 : Int := w.natAbs / Int.gcd u w
    let m2 := -(u * m1 / w)
    p := (p.scale m1).addMul m2 f.p
    e := e * m1 + (f.r.scale m2).lo
    cb := { k := cb.k * m1, items := (m2, cb.k * m1, .fact l) :: cb.items }
  pure (p, cb, e)

/-- Expands, by one level, the factors that have terms in common; low pieces become atoms. -/
def openFactors (p0 : Poly) (cb0 : Combo) (keep : Bool) (only : Nat → Bool) : M (Poly × Combo) := do
  let mut p := p0
  let mut cb := cb0
  let mut shared : HashMap Nat Nat := {}
  let qs := quadVars p
  let g0 ← get
  let isQ := fun (x : Nat) => x < monoBase && (g0.kind[x]! matches .quot _)
  let carried ← qs.filterM fun v => do
    pure (((← defOf v).map fun d => (terms d.1).any fun t => isQ t.2 && t.1.natAbs ≥ 2 ^ 32).getD false)
  for v in qs do
    if !(keep && carried.contains v) then
      if let some (d, _, true) ← defOf v then for x in linVars d do shared := shared.insert x (shared.getD x 0 + 1)
  for v in (if keep then [] else carried) ++ qs.filter (!carried.contains ·) do
    if let some (d, z, true) ← defOf v then
      if psize d ≤ 12 && (quadVars d).isEmpty && (linVars d).any (fun x => (shared[x]! > 1 || qs.contains x) && only x) then
        for _ in [0:2] do
          let cof := pfilter (fun c m => !(isQ m && c < 0)) (split1 v p).2
          if cof != .nil then
            p := p.add ((← fact z).p.mul cof); cb := { cb with items := (1, cb.k, .relMul z cof) :: cb.items }
  let mut below := monoBase
  for _ in [0:200] do
    let g ← get
    let q := ((quadVars p).filter fun v => v < below && g.kind[v]! matches .quot _).foldl max 0
    let .quot l := g.kind[q]! | break
    below := q
    let f ← fact l
    let w := coef f.p q
    let cof := (split1 q p).2
    if w = 0 || !cof.allDvd w || psize f.p > 8 then continue
    let z ← match g.lowAtom[l]? with
      | some z => pure z
      | none => do
        let (_, _, z) ← atomise l 0 false
        modify fun g => { g with lowAtom := g.lowAtom.insert l z }
        pure z
    for _ in [0:2] do
      let c := ((split1 q p).2.divBy w).scale (-1)
      if c != .nil && (split1 q p).2.allDvd w then
        p := p.add ((← fact z).p.mul c); cb := { cb with items := (1, cb.k, .relMul z c) :: cb.items }
  pure (p, cb)

/-- Writes factors that contain other factors as sums of these and of an atom for the rest. -/
def remainders (p0 : Poly) (cb0 : Combo) : M (Poly × Combo) := do
  let mut p := p0
  let mut cb := cb0
  let mut ds := #[]
  for v in quadVars p do ds := ds.push (v, (← expandLin 0 (.var v) id).1)
  ds := ds.qsort fun x y => psize x.2 > psize y.2
  for (v, d) in ds do
    if !(← get).relB.contains v then
      let mut r := d
      let mut q := Poly.nil
      for (x, e) in ds do
        if psize e < psize d && psize e > 1 then
          for c in [(1 : Int), 2] do
            let r' := r.addMul (-c) e
            if psize r' + 2 ≤ psize r && coef q x = 0 then r := r'; q := q.addMul c (.var x)
      if q == .nil || !(quadVars r).isEmpty then continue
      if r.isConst.isNone then
        let k : Int := content r
        let prim := r.divBy k
        let a ← match (← get).byPoly[prim]? with
          | some a => pure a
          | none => do
            let i ← polyFact prim
            let mut t := prim
            let mut l : Lin := []
            let mut kk : Int := 1
            for x in linVars prim do
              if let .quot y := (← get).kind[x]! then
                let w := coef (← fact y).p x
                let m1 : Int := w.natAbs / Int.gcd w (coef t x)
                if w ≠ 0 && coef t x ≠ 0 && m1 ≤ 4096 then
                  let c := -(coef t x * m1 / w)
                  let (t', zs) ← expandLin 0 ((t.scale m1).addMul c (← fact y).p) id
                  t := t'; kk := kk * m1
                  l := (c, y) :: zs.map (fun (c, z) => (c.isConst.getD 0, z)) ++ l.map fun (c, z) => (c * m1, z)
            let t1 := t
            trace fun _ => pure s!"rest left {terms t1}"
            emit (.refine i kk l)
            let (a, _, _) ← atomise i 0 true
            modify fun g => { g with byPoly := g.byPoly.insert prim a }
            pure a
        trace fun _ => do pure s!"rest atom {a} {(← arng a).lo} {(← arng a).hi}"
        if (← arng a).lo < 0 then continue
        q := q.addMul k (.var a)
      else q := q.add r
      let some z ← zeroByDefs (q.sub (.var v)) | continue
      if (← fact z).p == q.sub (.var v) then modify fun g => { g with relB := g.relB.insert v (q, z) }
  for _ in [0:2] do
    for (v, _) in ds do
      if let some (_, z) := (← get).relB[v]? then
        let cof := (split1 v p).2
        if cof != .nil then
          p := p.add ((← fact z).p.mul cof); cb := { cb with items := (1, cb.k, .relMul z cof) :: cb.items }
  pure (p, cb)

/-- An upper bound of a sum of products whose factors have terms in common. -/
def quadMax (p0 : Poly) (target : Int) (keep : Bool) (rest : Bool := false) : M (Option Combo) := do
  let mut (p, cb, e) ← columns p0 {} 0
  let pa := p
  let ka := cb.k
  trace fun _ => do
    let mut t := s!"quadA {← brief pa ka}"
    for v in quadVars pa do if let some (d, _, _) ← defOf v then t := t ++ s!" | {v} := {terms d}"
    pure t
  (p, cb) ← if rest then remainders p cb else openFactors p cb keep (fun _ => true)
  let ends := (← get).opts.ends
  if p == pa && !rest && !ends then return none
  let seen := quadVars p
  if !rest then (p, cb, e) ← columns p cb e
  else
    -- open columns of earlier products
    let g ← get
    let wide ← (linVars p).filterM fun v => do pure ((g.kind[v]! matches .quot _) && (← arng v).hi ≥ pow2 32)
    if !wide.isEmpty then
      (p, cb, e) ← columns p cb e (wide.foldl min monoBase)
      (p, cb) ← remainders p cb
  -- factors that have come in late may be known under another name
  let mut late : List Nat := []
  for v in quadVars p do
    if !seen.contains v then if let some (d, _, true) ← defOf v then late := linVars d ++ late
  if p == pa && !ends || (quadVars p).isEmpty then return none
  if !late.isEmpty && !rest then (p, cb) ← openFactors p cb keep late.contains
  if (terms p).any (fun t => (monoVars t.2).length > 2) then return none
  let (p1, k1) := (p, cb.k)
  trace fun _ => do pure s!"quadC {← brief p1 k1}"
  -- atoms on which the sum depends monotonically go to their ends
  let mut again := true
  while again do
    again := false
    for x in quadVars p do
      if coef p (Mono.mul x x) ≠ 0 then continue
      let f := (split1 x p).2
      if f == .nil || (terms f).all (·.1 > 0) then continue
      let r ← prange f
      let g ← arng x
      if r.lo ≥ 0 then
        let a := (Poly.const g.hi).sub (.var x)
        p := p.add (a.mul f); cb := { cb with items := (1, cb.k, .prod a f) :: cb.items }; again := true
      else if r.hi ≤ 0 then
        let a := (Poly.var x).sub (.const g.lo)
        p := p.sub (a.mul f); cb := { cb with items := (1, cb.k, .prod a (f.scale (-1))) :: cb.items }; again := true
  -- positive products are bounded by linear forms
  p := p.scale 2; e := 2 * e; cb := { cb with k := 2 * cb.k }
  for (c, m) in terms p do
    if c > 0 then
      if let [x, y] := monoVars m then
        let rx ← arng x
        let ry ← arng y
        let a := ((Poly.var x).sub (.const rx.lo), (Poly.const ry.hi).sub (.var y))
        let b := ((Poly.var y).sub (.const ry.lo), (Poly.const rx.hi).sub (.var x))
        p := (p.addMul (c / 2) (a.1.mul a.2)).addMul (c / 2) (b.1.mul b.2)
        cb := { cb with items := (c / 2, cb.k, .prod a.1 a.2) :: (c / 2, cb.k, .prod b.1 b.2) :: cb.items }
  let want := cb.k * target + (cb.k - 1) + e
  for exact in [true, false] do
    let b ← elim p (-(pow2 5000)) want [] none (exact := exact) (fuel := 400)
    trace fun _ => pure s!"quadMax {psize p} terms: {b.hi / cb.k} for {target}"
    if b.hi ≤ want then
      return some { k := cb.k * b.chi.k, items := b.chi.items.map (fun (x, k, it) => (x, k * cb.k, it)) ++ cb.items }
  let some c ← lpMax p want [] 30 | return none
  pure (some { k := cb.k * c.k, items := c.items.map (fun (x, k, it) => (x, k * cb.k, it)) ++ cb.items })

def Combo.neg (c : Combo) : Combo := { c with items := c.items.map fun (x, k, i) => (-x, k, i) }

/-- Multipliers with which the fact cancels much of `p`. -/
def matching (p q : Poly) (c : Nat) : List Int := Id.run do
  let mut cnt : List (Int × Nat) := []
  for (w, m) in terms q do
    if m ≠ c && m ≠ 0 then
      let u := coef p m
      if u ≠ 0 && u % w = 0 then
        let k := -(u / w)
        cnt := if cnt.any (·.1 == k) then cnt.map fun x => if x.1 == k then (k, x.2 + 1) else x else (k, 1) :: cnt
  let w := coef q c
  let u := coef p c
  let k := -(w.sign * ((2 * u + w.natAbs) / (2 * w.natAbs)))
  let l := ((cnt.toArray.qsort fun x y => x.2 > y.2).extract 0 2).toList.map (·.1)
  pure ((l ++ [k]).eraseDups.filter (· ≠ 0))

/-- Combinations that give the wanted bounds under `asg`; the higher the level, the more is tried. -/
def boundUnder (p : Poly) (lo hi : Option Int) (asg : List (Nat × Int)) (level : Nat) : M (Option (List Combo)) := do
  let far := pow2 5000
  let mut clo : Option Combo := none
  let mut chi : Option Combo := none
  let mut firsts : List (Option (Int × Nat)) := [none]
  for (c, _) in asg do
    if let some l := defFact (← get) c true then firsts := firsts ++ (matching p (← fact l).p c).map fun k => some (k, l)
    if let .quot l := (← get).kind[c]! then
      if (← get).opts.lowAtomise = 0 then firsts := firsts ++ (List.range 8).map fun j => some (pow2 (48 * j), l)
  for copies in (if level = 0 then [false] else [false, true]) do
    for f in firsts do
      let l := if clo.isSome then none else lo
      let h := if chi.isSome then none else hi
      if l.isNone && h.isNone then break
      let x ← elim p (l.getD (-far)) (h.getD far) asg f copies
      if let some v := l then if v ≤ x.lo then clo := some x.clo
      if let some v := h then if x.hi ≤ v then chi := some x.chi
  for size in (match level with | 0 => [] | 1 => [30] | 2 => [30, 100] | _ => [30, 400]) do
    if let (some h, none) := (hi, chi) then chi ← lpMax p h asg size
    if let (some l, none) := (lo, clo) then clo := (← lpMax (p.scale (-1)) (-l) asg size).map Combo.neg
  if (lo.isSome && clo.isNone) || (hi.isSome && chi.isNone) then return none
  pure (some (clo.toList ++ chi.toList))

/-- Hints for all cases below `asg`; the atoms are split only as far as needed. -/
partial def tree (p : Poly) (lo hi : Option Int) (level : Nat) (skip : Nat) (asg : List (Nat × Int)) (rest : List Nat) :
    M (Option (Array (List Combo))) := do
  let mut n := 1
  for a in rest do let r ← arng a; n := n * (r.hi - r.lo + 1).toNat
  if skip = 0 then
    if let some h ← boundUnder p lo hi asg level then return some (Array.replicate n h)
  let a :: more := rest | return none
  let r ← arng a
  let mut out := #[]
  for t in List.range (r.hi - r.lo + 1).toNat do
    let some h ← tree p lo hi level (skip - 1) ((a, r.lo + t) :: asg) more | return none
    out := out ++ h
  pure (some out)

def byCases (i : Nat) (lo hi : Option Int) (cs : List Nat) (level : Nat) : M Bool := do
  let some hints ← tree (← fact i).p lo hi level (min 1 cs.length) [] cs | return false
  let hs ← hints.toList.mapM (·.mapM Combo.real)
  if cs.isEmpty then for (k, l) in hs.head! do emit (.refine i k l)
  else emit (.refineCases i cs hs); modify fun g => { g with chains := (i, cs) :: g.chains }
  pure ((← fact i).r.within (lo.getD (← fact i).r.lo) (hi.getD (← fact i).r.hi))

/-- For top words of carry chains on which `p` depends: bounds the number that the whole chain stands for by the modulus. -/
partial def chainLemmas (p0 : Poly) (depth : Nat := 0) : M Unit := do
  let m : Int := (← get).cx.spec.m
  if m < pow2 128 || depth > 40 then return
  for (i, cs) in (← get).chains do
    let p := (← fact i).p
    if !(← fact i).r.within 0 (pow2 64 - 1) then continue
    let masks ← (linVars p).filterM fun v => do
      let c := (coef p v).natAbs
      pure ((← twoValued v) && (c &&& (c - 1) ≠ 0 || (← get).kind[v]! matches .copy ..))
    let c := if cs.length = 1 then cs.head! else masks.foldl max 0
    if c ≠ 0 then modify fun g => { g with chainBy := g.chainBy.insert c i }
  modify fun g => { g with chains := [] }
  if (← get).chainBy.isEmpty then return
  let mut front := pvars p0
  let mut found := []
  for _ in [0:40] do
    let a := front.foldl max 0
    if a = 0 then break
    front := front.filter (· ≠ a)
    if let some i := (← get).chainBy[a]? then found := (a, i) :: found
    if let some l := defFact (← get) a true then
      for v in pvars (← fact l).p do if v < a && !front.contains v then front := v :: front
  for (c0, i) in found do
    if !(← get).chainBy.contains c0 then continue
    modify fun g => { g with chainBy := g.chainBy.erase c0 }
    let mut p := (← fact i).p
    let mut l : Lin := [(1, i)]
    let mut ok := true
    for _ in [0:(m.toNat.log2) / 64] do
      let g ← get
      let q := ((linVars p).filter fun v => v ≠ c0 && (coef p v).natAbs = 1 && (g.kind[v]! matches .quot _)).foldl max 0
      let .quot y := g.kind[q]! | ok := false; break
      let f ← fact y
      if coef f.p q ≠ -(pow2 64) then ok := false; break
      let c := coef p q
      p := (p.scale (pow2 64)).addMul c f.p
      l := (c, y) :: l.map fun (k, j) => (k * pow2 64, j)
    if !ok then continue
    chainLemmas p (depth + 1)
    let r ← fLin 0 l
    let hi := (← smp r).foldl max 0
    for t in [m - 1, m, 2 * m - 2] do
      if hi ≤ t && t < (← fact r).r.hi then
        if ← byCases r none (some t) [c0] 1 then
          modify fun g => { g with chains := [] }
          addLong r; break

/-- Atoms that tell whether the words that were last shifted together (the high part in a reduction) are all zero. -/
def zeroTests : M (List Nat) := do
  let g ← get
  let mut groups : Array (List Nat) := #[]
  let mut cur : List Nat := []
  let mut last := g.st.cur
  for (n, i) in g.cutLog.take 40 do
    let f ← fact i
    if f.r.lo ≠ 0 || f.r.hi ≥ pow2 64 || f.r.hi = 0 then continue
    if f.r.hi ≥ 256 && (← smallAtoms [f.p]).isSome then continue
    if last > n + 14 && !cur.isEmpty then groups := groups.push cur; cur := []
    if groups.size = 2 || g.st.cur > n + 300 then break
    cur := i :: cur; last := n
  if !cur.isEmpty && groups.size < 2 then groups := groups.push cur
  groups.toList.mapM fun l => do
    if let some a := (← get).aux[l]? then return a
    let s ← fLin (pow2 70 - 1) (l.map ((1 : Int), ·))
    emit (.split s 70)
    let v ← smp s
    let h ← pushS (v.map (· / pow2 70))
    let r ← pushS (v.map (· % pow2 70))
    let a ← pushAtom (.quot r) (v.map (· / pow2 70)) h
    modify fun g => { g with aux := g.aux.insert l a }
    pure a

def tightenIfAtom (i : Nat) : M Unit := do
  modify fun g => { g with extras := i :: g.extras }
  if let .cons 1 a .nil := (← fact i).p then
    if isLinMono a then
      emit (.tighten a i)
      let j := (← get).afact[a]!
      if j ≠ i then emit (.refine j 1 [])

/-- Better ranges for the atoms of a short polynomial, each on its own. -/
partial def tightenParts (p : Poly) (depth : Nat) : M Unit := do
  if psize p > 12 then return
  for a in linVars p do
    let i := (← get).afact[a]!
    match (← get).kind[a]! with
    | .quot _ =>
      let v := (← get).as[a]!
      let r ← arng a
      if r.hi - r.lo > 3 && r.hi - r.lo < pow2 24 then
        for byAge in [false, true] do
          let b ← elim (.var a) (v.foldl min r.hi) (v.foldl max r.lo) [] none (byAge := byAge) (fuel := 80)
          if b.lo > (← fact i).r.lo then let (k, l) ← b.clo.real; emit (.refine i k l)
          if b.hi < (← fact i).r.hi then let (k, l) ← b.chi.real; emit (.refine i k l)
        emit (.tighten a i)
    | .copy z _ _ =>
      if depth > 0 then
        tightenParts ((← fact z).p.add (.var a)) (depth - 1)
        let b ← elim (.var a) 1 0 [] none (copies := true) (exact := true) (fuel := 6)
        if b.lo > (← fact i).r.lo then let (k, l) ← b.clo.real; emit (.refine i k l)
        if b.hi < (← fact i).r.hi then let (k, l) ← b.chi.real; emit (.refine i k l)
        emit (.tighten a i)
    | _ => pure ()

/-- The terms of `p` in bits that exclude each other, as one fact whose range respects that. -/
def exclPart (p : Poly) : M (Option Nat) := do
  let mut p := p
  let mut l : Lin := []
  for (a, b, z) in (← get).excl do
    let g ← get
    let cs := (pvars p).filter fun c => g.bits.contains c && match g.rel[c]? with
      | some (q, _) => (pvars q).all fun v => v == a || v == b
      | none => false
    let vs := cs ++ [a, b]
    let q := pfilter (fun _ m => (monoVars m).any vs.contains) p
    if psize q < 2 then continue
    p := p.sub q
    let f ← polyFact q
    let hint : Lin := (pow2 80, z) :: cs.zipIdx.map fun (c, j) => (pow2 (90 + 10 * j), g.rel[c]!.2)
    emit (.refineCases f vs (List.replicate (2 ^ vs.length) [(1, hint)]))
    l := (1, f) :: l
  if l.isEmpty then pure none else some <$> fLin 0 l

/-- Tries to show that `F_i` lies in `[lo, hi]`. -/
def refine (i : Nat) (lo hi : Int) (force : Bool := false) (deep : Bool := true) : M Bool := do
  let f ← fact i
  if f.r.within lo hi then return true
  if let some s := (← get).given[f.p]? then
    emit (.refine i 1 [(-1, s)])
    if (← fact i).r.within lo hi then return true
  if !(← smp i).all (fun x => lo ≤ x && x ≤ hi) then return false
  if (← get).opts.relaxed && !force then return false
  modify fun g => { g with nRef := g.nRef + 1 }
  let deep := deep && (force || (← smallAtoms [f.p]).isNone)
  let lo' := if lo ≤ f.r.lo then -(pow2 5000) else lo
  let hi' := if f.r.hi ≤ hi then pow2 5000 else hi
  let b ← elim f.p lo' hi' [] none
  if b.lo > f.r.lo then let (k, l) ← b.clo.real; emit (.refine i k l)
  if b.hi < (← fact i).r.hi then let (k, l) ← b.chi.real; emit (.refine i k l)
  let f ← fact i
  if f.r.within lo hi then tightenIfAtom i; return true
  if psize f.p ≤ 12 then
    tightenParts f.p 2
    let b ← elim f.p lo' hi' [] none (exact := true) (fuel := 12)
    if b.lo > (← fact i).r.lo then let (k, l) ← b.clo.real; emit (.refine i k l)
    if b.hi < (← fact i).r.hi then let (k, l) ← b.chi.real; emit (.refine i k l)
    if (← fact i).r.within lo hi then tightenIfAtom i; return true
  let x := (← exclPart f.p).map ((-1 : Int), ·)
  if (← get).nFail ≥ (← get).opts.patience + 8 then return false
  let tried := (f.p, lo + hi, [], 0)
  let again := (← get).lpFail.contains tried
  modify fun g => { g with lpFail := g.lpFail.insert tried }
  if hi < f.r.hi && lo ≤ f.r.lo && !again && (← get).lpFail.contains (.nil, 0, [], 1) then
    if let some c ← quadMax f.p hi true then
      let (k, l) ← c.real; emit (.refine i k l)
      if (← fact i).r.within lo hi then tightenIfAtom i; return true
  for (exact, byAge) in (if again then [] else if x.isSome then [(true, false), (false, false)] else [(true, false), (false, true)]) do
    let f ← fact i
    let b ← elim f.p (if lo ≤ f.r.lo then -(pow2 5000) else lo) (if f.r.hi ≤ hi then pow2 5000 else hi) [] x (exact := exact) (byAge := byAge) (fuel := 400)
    if b.lo > (← fact i).r.lo then let (k, l) ← b.clo.real; emit (.refine i k l)
    if b.hi < (← fact i).r.hi then let (k, l) ← b.chi.real; emit (.refine i k l)
    if (← fact i).r.within lo hi then tightenIfAtom i; return true
  let f ← fact i
  trace fun _ => do pure s!"hard bound at node {(← get).st.cur}: {psize f.p} terms, 2^{(f.r.hi - hi).toNat.log2} above, 2^{(lo - f.r.lo).toNat.log2} below"
  let lo? := if lo ≤ f.r.lo then none else some lo
  let hi? := if f.r.hi ≤ hi then none else some hi
  if let (some h, true) := (hi?, deep) then
    for (keep, rest) in [(true, true), (true, false), (false, false)] do
      if let some c ← quadMax f.p h keep rest then
        let (k, l) ← c.real; emit (.refine i k l)
        modify fun g => { g with lpFail := g.lpFail.insert (.nil, 0, [], 1) }   -- from now on this is tried early
        break
  if let (some x, true) := (lo?, deep) then
    for (keep, rest) in [(true, true), (true, false), (false, false)] do
      if let some c ← quadMax (f.p.scale (-1)) (-x) keep rest then let (k, l) ← c.neg.real; emit (.refine i k l); break
  let f ← fact i
  if f.r.within lo hi then tightenIfAtom i; return true
  let lo? := if lo ≤ f.r.lo then none else some lo
  let hi? := if f.r.hi ≤ hi then none else some hi
  if (← get).nFail ≥ (← get).opts.patience then
    if deep then modify fun g => { g with nFail := g.nFail + 1 }
    return false
  let small := fun (v : Nat) => do let r ← arng v; pure (decide (r.hi - r.lo ≤ 3 && r.lo < r.hi))
  -- atoms that act in two ways (as a carry and as a mask) first
  let mixed := fun (v : Nat) => let c := (coef f.p v).natAbs; c &&& (c - 1) ≠ 0 || (quadVars f.p).contains v
  let all := ((← (pvars f.p).filterM small).toArray.qsort (· > ·)).extract 0 8
  let mut cand := (all.filter mixed ++ all.filter (!mixed ·)).extract 0 4
  -- small atoms in the definitions of the newest atoms
  let mut front := linVars f.p
  for _ in [0:12] do
    let a := front.foldl max 0
    if a = 0 || cand.size ≥ 6 then break
    front := front.filter (· ≠ a)
    if let some l := defFact (← get) a true then
      for v in pvars (← fact l).p do
        if v < a && !front.contains v then front := v :: front
        if !cand.contains v && (← small v) then cand := cand.push v
  for level in [0, 1, 2, 3] do
    if level > 0 then if ← byCases i lo? hi? [] level then tightenIfAtom i; return true
    for c in cand.extract 0 (if !deep then 2 else if level = 0 then 6 else 2) do
      if ← byCases i lo? hi? [c] level then tightenIfAtom i; return true
    if level = 0 || level = 2 then
      for x in [0:min 3 cand.size] do
        for y in [x+1:min 4 cand.size] do
          if deep then if ← byCases i lo? hi? [cand[x]!, cand[y]!] (level / 2) then tightenIfAtom i; return true
    if !deep then break
    if level = 0 then chainLemmas f.p
    if level = 1 then
      let zs ← zeroTests
      if !zs.isEmpty then
        for c in cand.extract 0 1 do
          if ← byCases i lo? hi? (c :: zs) 3 then tightenIfAtom i; return true
  trace fun _ => do pure s!"not found at {(← get).st.cur}: {lo} .. {hi}"
  if deep then modify fun g => { g with nFail := g.nFail + 1 }
  pure false

/-- A sum of bits that never reaches the ends of its range: shows that, and makes it one bit. -/
def narrow (n i : Nat) : M Unit := do
  let f ← fact i
  if f.r.hi - f.r.lo < 2 || f.r.hi - f.r.lo > 3 || (← get).opts.relaxed then return
  let some vs ← smallAtoms [f.p] | return
  let v ← smp i
  let lo := v.foldl min f.r.hi
  let lo := if v.all (· == lo) && lo = f.r.hi then lo - 1 else lo
  if !v.all (· ≤ lo + 1) then return
  let lo? := if lo ≤ f.r.lo then none else some lo
  let hi? := if f.r.hi ≤ lo + 1 then none else some (lo + 1)
  for level in [0, 1] do
    if level = 1 then chainLemmas f.p
    for c in vs do
      if ← byCases i lo? hi? [c] level then
        let (_, fa, z) ← atomise i n false
        emit (.renode n fa [(.const (-1), z)])
        return

def hexI (x : Int) : String := (if x < 0 then "-" else "") ++ "0x" ++ String.ofList (Nat.toDigits 16 x.natAbs)

/-- A fact congruent to `F_i` modulo `2^w` that lies in `[lo, lo + 2^w)`. -/
def canon (i : Nat) (lo : Int) (w : Nat) : M Nat := do
  let K := pow2 w
  let hi := lo + K - 1
  let f ← fact i
  if f.r.within lo hi then return i
  if let some vs ← smallAtoms [f.p] then
    let q ← mapConst vs f.p (fun x => lo + (x - lo) % K)
    if (q.sub f.p).allDvd K then return ← polyFact q
  if ← refine i lo hi false false then
    modify fun g => if g.chains.head?.any (·.1 == i) then g else { g with chains := (i, []) :: g.chains }
    return i
  let v ← smp i
  let ws := v.map fun x => (x - lo) / K
  let same := ws.all (· == ws[0]!)
  -- the multiple of 2^w to take away may be given by a two-valued atom of the polynomial
  let mut alts : Array Nat := #[]
  if same then alts := alts.push (← fLin (-(ws[0]!) * K) [(1, i)])
  for a in ((← (pvars f.p).filterM twoValued).toArray.qsort (· > ·)).extract 0 6 do
    let c := (coef f.p a).natAbs
    if c &&& (c - 1) ≠ 0 || (quadVars f.p).contains a then
      for sg in [(1 : Int), -1] do
        let x := (← get).as[a]!
        let d := ws[0]! - sg * x[0]!
        if alts.size < 4 && (Array.zipWith (fun x y => x - sg * y == d) ws x).all id then
          alts := alts.push (← fLin (-d * K) [(1, i), (-sg * K, (← get).afact[a]!)])
  let note := fun (j : Nat) => modify fun (g : G) => if g.chains.head?.any (·.1 == j) then g else { g with chains := (j, []) :: g.chains }
  for j in alts do if j ≠ i then if ← refine j lo hi false false then note j; return j
  for j in alts do if ← refine j lo hi then note j; return j
  if !same && !(← get).opts.relaxed then
    let c := centre K f.p
    if c != f.p && psize (f.p.sub c) ≤ 8 then
      let cv ← evalP c
      let t := (cv[0]! - lo) / K
      if cv.all (fun x => (x - lo) / K == t) then
        let j ← fLin (-t * K) [(1, i), (-1, ← polyFact (f.p.sub c))]
        if ← refine j lo hi then return j
    let g ← get
    let mut tries := 0
    for t in List.range (min 300 (g.as.size - 1)) do
      let a := g.as.size - 1 - t
      if let .quot _ := g.kind[a]! then
        for sg in [(1 : Int), -1] do
          let d := ws[0]! - sg * g.as[a]![0]!
          if tries < 3 && (Array.zipWith (fun x y => x - sg * y == d) ws g.as[a]!).all id then
            tries := tries + 1
            let j ← fLin (-d * K) [(1, i), (-sg * K, g.afact[a]!)]
            if ← refine j lo hi false false then return j
  if same && !(← get).opts.relaxed then
    let f ← fact i
    say s!"unproved bound at node {(← get).st.cur}: [{hexI f.r.lo}, {hexI f.r.hi}] within {hexI lo} + 2^{w}"
  if lo = 0 then sliceF i 0 w
  else
    let l ← sliceF (← fLin (-lo) [(1, i)]) 0 w
    fLin lo [(1, l)]

end NistP.Arith.Hint
