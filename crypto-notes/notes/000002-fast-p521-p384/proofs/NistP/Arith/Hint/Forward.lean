import NistP.Arith.Hint.Zero
import NistP.Arith.Hint.Float
/-!
# Search for certificates: the pass along the body of the function
-/
namespace NistP.Arith.Hint
open Isa Std

/-- What a first look at the function tells. -/
structure Pre where
  live : HashSet Nat := {}
  needU : HashSet Nat := {}                 -- the unsigned value is used
  needS : HashSet Nat := {}                 -- the signed value is used
  foperand : HashSet Nat := {}              -- the same for doubles
  operand : HashMap Nat Nat := {}           -- factor of a product of two unknowns; width (+1000 if signed)
  cuts : HashSet (Nat × Nat) := {}
  sib : HashSet (Nat × Atom × Atom × Atom) := {}   -- 0 carry, 1 borrow, 2 umulh, 3 smulh, 4 mul52hi
  shared : HashSet Nat := {}                -- sums that are parts of two factors of one product
  outLo : HashMap Nat Int := {}
  product : HashMap Nat Nat := {}           -- multiplication ↦ the long product it belongs to
  factors : HashMap Nat (List Nat) := {}    -- long product ↦ the nodes multiplied in it
  inProduct : HashMap Nat (List Nat) := {}  -- node ↦ long products
  vals : Array (Nat → W) := #[]
  deriving Inhabited

def atomKey : Atom → Nat
  | .c v => 2 * v.toNat + 1
  | .n i => 2 * i
def sort2 (a b : Atom) : Atom × Atom := if atomKey a ≤ atomKey b then (a, b) else (b, a)
def key (t : Nat) (a b c : Atom) : Nat × Atom × Atom × Atom :=
  if t = 1 then (t, a, b, c) else let s := sort2 a b; (t, s.1, s.2, c)

/-- A mask of contiguous ones: position and length. -/
def runMask (v : Nat) : Option (Nat × Nat) :=
  if v = 0 then none else
  let lo := tzAux 64 v
  let u := v >>> lo
  if u &&& (u + 1) = 0 then some (lo, (u + 1).log2) else none

/-- The statement as a concatenation of slices, if it is one. -/
def asCat : Stmt → Option (List Slice)
  | .cat l => some l
  | .op (.ext lo len) a _ _ => some [⟨a, lo, len⟩]
  | .op .shr a (.c v) _ => if v.toNat < 64 then some [⟨a, v.toNat, 64 - v.toNat⟩] else none
  | .op .shl a (.c v) _ => if v.toNat < 64 then some [⟨.c 0, 0, v.toNat⟩, ⟨a, 0, 64 - v.toNat⟩] else none
  | .op .and a (.c v) _ => (runMask v.toNat).map fun (lo, len) => [⟨.c 0, 0, lo⟩, ⟨a, lo, len⟩]
  | .op .and (.c v) a _ => (runMask v.toNat).map fun (lo, len) => [⟨.c 0, 0, lo⟩, ⟨a, lo, len⟩]
  | _ => none

/-- An arithmetic shift made of bytes: the upper bits of a word, then copies of its top byte. -/
def asByteSar : List Slice → Option (Nat × Nat)
  | ⟨.n k, lo, len⟩ :: r =>
    if lo + len = 64 && 0 < lo && lo < 56 && 8 * r.length = lo && r.all (· == ⟨.n k, 56, 8⟩) then some (k, lo) else none
  | _ => none

def numbered (nIn : Nat) (body : List Stmt) : Array (Nat × Stmt) :=
  (body.foldl (fun (acc : Nat × Array (Nat × Stmt)) s => (acc.1 + s.width, acc.2.push (acc.1, s))) (nIn, #[])).2

def ins (s : HashSet Nat) : Atom → HashSet Nat
  | .n i => s.insert i
  | _ => s

def sideIdx (d : Side) : List Nat :=
  dedup (d.words.map (·.1) ++ d.sums.flatMap (·.1.map (·.1)) ++ d.elems.flatMap (·.map (·.1)) ++
    d.rels.flatMap (exprVars ·.1) ++ d.dvds.flatMap (exprVars ·.1))

def isLinearExpr : Expr → Bool
  | .mul .. | .sq _ => false
  | .add a b | .sub a b => isLinearExpr a && isLinearExpr b
  | .neg a | .smul _ a => isLinearExpr a
  | _ => true

def prepass (f : Fn) (out : Side) (calls : List (Nat × Spec)) (plain : Bool := false) (zero : List Nat := []) : Pre := Id.run do
  let b := numbered f.nIn f.body
  let mut p : Pre := {}
  for d in zero do p := { p with live := p.live.insert d }
  for i in sideIdx out do
    if let .n k := f.outs.getD (i % vbase) (.c 0) then
      p := { p with live := p.live.insert k }
      if i ≥ vbase then continue
      if let some r := out.words.lookup i then p := { p with outLo := p.outLo.insert k r.lo }
  for t in List.range b.size do
    let (n, s) := b[b.size - 1 - t]!
    match s with
    | .app g args _ =>
      for (h, sp) in calls do
        if h = g then
          for i in sideIdx sp.inp do p := { p with live := ins p.live (args.getD (i % vbase) (.c 0)) }
    | .assert a => p := { p with live := ins p.live a, needU := ins p.needU a }
    | _ => if p.live.contains n then p := { p with live := s.atoms.foldl ins p.live }
  for (n, s) in b do
    if let .app g args _ := s then
      if let some sp := calls.lookup g then
        for i in sideIdx sp.inp do
          if i ≥ vbase then
            if !sp.prog.lines.all isLinearExpr then p := { p with foperand := ins p.foperand (args.getD (i % vbase) (.c 0)) }
          else if let .n k := args.getD i (.c 0) then
            if !p.outLo.contains k then p := { p with outLo := p.outLo.insert k (calls.foldl (fun m c => if c.1 = g then min m (c.2.inp.words.get i).lo else m) (sp.inp.words.get i).lo) }
            if !sp.prog.lines.all isLinearExpr then p := { p with operand := p.operand.insertIfNew k 64 }
    if !p.live.contains n then continue
    let opnd := fun (p : Pre) (a b : Atom) (w : Nat) =>
      match a, b with
      | .n i, .n j => { p with operand := (p.operand.insert i w).insert j w }
      | _, _ => p
    if let some l := asCat s then
      if let some (k, lo) := asByteSar l then
        p := { p with cuts := (p.cuts.insert (k, lo)).insert (k, 56) }
        continue
      let mut pos := 0
      for sl in l do
        if let .n k := sl.src then
          p := { p with cuts := p.cuts.insert (k, sl.lo) }
          if pos + sl.len < 64 then
            p := { p with cuts := p.cuts.insert (k, sl.lo + sl.len) }
            if sl.lo + sl.len = 64 && !plain then p := { p with needU := p.needU.insert k }
        pos := pos + sl.len
      continue
    if let .op o a b c := s then
      match o with
      | .carry w => if w = 64 then p := { p with needU := ins (ins p.needU a) b, sib := p.sib.insert (key 0 a b c) }
      | .borrow w => if w = 64 then p := { p with needU := ins (ins p.needU a) b, sib := p.sib.insert (key 1 a b c) }
      | .ltu => p := { p with needU := ins (ins p.needU a) b, sib := p.sib.insert (key 1 a b (.c 0)) }
      | .lts => p := { p with needS := ins (ins p.needS a) b }
      | .umulh => p := opnd { p with needU := ins (ins p.needU a) b, sib := p.sib.insert (key 2 a b (.c 0)) } a b 64
      | .smulh => p := opnd { p with needS := ins (ins p.needS a) b, sib := p.sib.insert (key 3 a b (.c 0)) } a b 1064
      | .mul => if let (.n i, .n j) := (a, b) then
          p := { p with operand := (p.operand.insertIfNew i 0).insertIfNew j 0 }
      | .fma .. => if let (.n i, .n j) := (a, b) then p := { p with foperand := (p.foperand.insert i).insert j }
      | .mul52lo | .mul52hi =>
        p := opnd p a b 52
        if o = .mul52hi then p := { p with sib := p.sib.insert (key 4 a b (.c 0)) }
        if let (.n k, .c v) := (a, b) then
          if plain && v.toNat = 2 ^ v.toNat.log2 && v.toNat.log2 < 52 then p := { p with cuts := p.cuts.insert (k, 52 - v.toNat.log2) }
      | .mul32u => p := opnd p a b 32
      | .mul32s => p := opnd p a b 1032
      | .sar => if let (.n k, .c v) := (a, b) then
          p := { p with needS := p.needS.insert k, cuts := p.cuts.insert (k, v.toNat) }
      | _ => pure ()
  -- multiplications whose results are summed or carried into one another form one long product
  let mut tag : HashMap Nat (Bool × Nat) := {}   -- (is a column sum, representative)
  let mut par : HashMap Nat Nat := {}
  let find := fun (par : HashMap Nat Nat) (x : Nat) => Id.run do
    let mut x := x
    for _ in [0:64] do match par[x]? with | some y => x := y | none => break
    pure x
  let mut muls := #[]
  for (n, s) in b do
    if !p.live.contains n then continue
    let ts := s.atoms.filterMap fun a => match a with | .n k => tag[k]? | _ => none
    let isMul : Bool := match s with
      | .op o (.n _) (.n _) _ => [Op.mul, .umulh, .smulh, .mul52lo, .mul52hi, .mul32u, .mul32s].contains o
      | _ => false
    if isMul then tag := tag.insert n (true, n); muls := muls.push (n, s); continue
    if let some l := asCat s then
      let src := l.filter (·.src matches .n _)
      let total : Nat := l.foldl (fun a s => a + s.len) 0
      if let t :: _ := ts then
        if src.length = 1 && src.head!.lo = 0 then
          if total ≥ 64 then tag := tag.insert n t
        else tag := tag.insert n (false, t.2)
      continue
    match s with
    | .op .sar .. => if let t :: _ := ts then tag := tag.insert n (false, t.2)
    | .op .. =>
      if let some t := ts.find? (·.1) then
        let r := find par t.2
        for u in ts do
          let q := find par u.2
          let r' := find par r
          if q ≠ r' then par := if q < r' then par.insert r' q else par.insert q r'
        tag := tag.insert n (true, find par r)
    | _ => pure ()
  -- open products are added to one another: a new long product begins where many new factors stand ready
  let mut all : HashMap Nat (List Nat) := {}
  for (n, s) in muls do
    for a in s.atoms.take 2 do
      if let .n k := a then all := all.insert (find par n) (k :: all.getD (find par n) [])
  all := all.fold (fun m r l => m.insert r (dedup l)) {}
  let mut cur : HashMap Nat Nat := {}
  let mut ready : HashSet (Nat × Nat) := {}
  for (n, s) in muls do
    let root := find par n
    if (s.atoms.take 2).any (fun a => match a with | .n k => !ready.contains (root, k) | _ => false) then
      let (now, later) := (all.getD root []).partition (· < n)
      all := all.insert root later
      if now.length ≥ 8 || !cur.contains root then cur := cur.insert root n
      ready := now.foldl (fun h k => h.insert (root, k)) ready
    let r := cur.getD root n
    p := { p with product := p.product.insert n r }
    for a in s.atoms.take 2 do
      if let .n k := a then
        if !(p.factors.getD r []).contains k then
          p := { p with factors := p.factors.insert r (k :: p.factors.getD r []), inProduct := p.inProduct.insert k (r :: p.inProduct.getD k []) }
  let parts : HashMap Nat (List Nat) := b.foldl (fun m (n, s) => match s with
    | .op .add x y _ | .op .sub x y _ => m.insert n ([x, y].filterMap fun a => match a with | .n k => some k | _ => none)
    | .cat [⟨.c 0, _, _⟩, ⟨.n k, 0, _⟩] => m.insert n [k]
    | _ => m) {}
  let below := fun (k : Nat) => Id.run do
    let mut l := [k]
    let mut r := []
    for _ in [0:5] do
      l := l.flatMap (parts.getD · [])
      r := l ++ r
      l := l.filter (!p.operand.contains ·)
    pure r
  for (n, s) in muls do
    if let .op _ (.n x) (.n y) _ := s then
      if x ≠ y then
        let u := below x
        let c := (below y).filter fun k => u.contains k && parts.contains k && !(p.inProduct.getD k []).contains (p.product.getD n 0)
        if !c.isEmpty then p := { p with shared := p.shared.insert (c.foldl max 0) }
  pure p

/-- If a small multiple of a word is a factor, so is the word. -/
def multiples (signed : Bool) (f : Fn) (p : Pre) : Pre :=
  (numbered f.nIn f.body).foldr (init := p) fun (n, s) p =>
    match p.operand[n]?, s with
    | some w, .op .add (.n i) (.n j) _ => if i = j then { p with operand := p.operand.insertIfNew i w } else p
    | some w, .op .mul52lo (.n i) (.c _) _ => { p with operand := p.operand.insertIfNew i w }
    | some w, .cat [⟨.c 0, _, z⟩, ⟨.n i, 0, k⟩] =>
      if signed && w = 64 && z + k < 64 then p else { p with operand := p.operand.insertIfNew i w }      -- not a part that was cut out
    | _, _ => p

def rep (a : Atom) : M Nat := do
  match a with
  | .c v => fLin v.toNat []
  | .n n => match (← get).st.rep.get n with
    | some i => pure i
    | none => bitsOfNode n

/-- A fact equal to the low `w` bits of the word. -/
def viewU (a : Atom) (w : Nat) : M Nat := do
  if let .c v := a then return ← fLin (v.toNat % 2 ^ w : Nat) []
  let i ← rep a
  if (← fact i).r.within 0 (pow2 w - 1) then return i
  if let some ps := (← get).pieces[i]? then
    if ps.any (·.1 == w) then return ← sliceF i 0 w
  if ← refine i 0 (pow2 w - 1) then return i
  sliceF i 0 w

def viewS (a : Atom) (w : Nat) : M Nat := do
  if let .c v := a then return ← fLin (W.sval v w) []
  let i ← rep a
  let h := pow2 (w - 1)
  if (← fact i).r.within (-h) (h - 1) then return i
  if let .n k := a then if w = 32 then if let some j := (← get).low32[k]? then
    if (← fact j).r.within (-h) (h - 1) then return j
  if ← refine i (-h) (h - 1) then return i
  let t := ((← fact i).r.lo + h) / (2 * h)
  if t ≠ 0 && (← fact i).r.hi - t * 2 * h < h then return ← fLin (-t * 2 * h) [(1, i)]
  -- a wrap that an unsigned view put in: the same integer without it may lie in the signed range
  let q := centre (pow2 w) (← fact i).p
  if (← get).opts.signed && w = 64 && q != (← fact i).p then
    let j ← polyFact q
    if (← fact j).r.within (-h) (h - 1) then return j
    if ← refine j (-h) (h - 1) then return j
  let l ← sliceF i 0 (w - 1)
  let t ← sliceF i (w - 1) w
  fLin 0 [(1, l), (-h, t)]

def view (a : Atom) (w : Nat) : M Nat := if w ≥ 1000 then viewS a (w - 1000) else viewU a w

/-- The small signed form of a word that depends on two-valued atoms only. -/
def signedRep (a : Atom) : M Nat := do
  if let .c v := a then return ← fLin v.toInt []
  let i ← rep a
  let f ← fact i
  if let some vs ← smallAtoms [f.p] then
    let q ← mapConst vs f.p (fun x => (x + pow2 63) % pow2 64 - pow2 63)
    if q != f.p && (q.sub f.p).allDvd (pow2 64) then return ← polyFact q
  pure i

abbrev Memo := HashMap (Nat × Atom × Atom × Atom) (Nat × Nat × Nat × Nat)

def inWord (v : Array Int) : Bool := v.all (fun x => 0 ≤ x && x < pow2 64) || v.all (fun x => -(pow2 63) ≤ x && x < pow2 63)

def wordAtom (p : Pre) (n : Nat) (lo : Int) (c : Cmd) : M Unit := do
  emit c
  let v := p.vals.map fun σ => dec lo (vext σ n)
  let f ← pushS v
  let _ ← pushAtom (.word n) v f
  modify fun g => { g with origin := g.origin.insert n (g.as.size - 1) }

/-- Registers relations known from an earlier pass as soon as their atoms exist. -/
def relOf (n : Nat) : M (Option Poly) := do
  let g ← get
  let some (l, c0) := g.relNodes[n]? | return none
  let mut q := Poly.const c0
  for (c, k) in l do
    let some a := g.origin[k]? | return none
    q := q.addMul c (.var a)
  pure (some q)

def tryPending : M Unit := do
  let ps := (← get).pending
  if ps.isEmpty then return
  let mut rest := []
  for n in ps do
    match ← relOf n with
    | some q => let _ ← setRel (← get).origin[n]! q
    | none => rest := n :: rest
  modify fun g => { g with pending := rest }

/-- Reduces a combination of atoms by the basis of a long product. -/
def reduceBy (c : Nat) (e0 : Poly) : M (Poly × Poly) := do
  let mut v := (← expandLin 0 e0 id).1
  let mut e := Poly.nil
  let mut k0 : Int := 1
  for (piv, w, f) in (← get).basis.getD c #[] do
    let x := coef v piv
    if x ≠ 0 then
      let k := coef w piv
      let g : Int := Int.gcd x k * k.sign
      v := (v.scale (k / g)).addMul (-(x / g)) w
      e := (e.scale (k / g)).addMul (-(x / g)) f
      k0 := k0 * (k / g)
      let d : Int := Nat.gcd (Nat.gcd (content v) (content e)) k0.natAbs
      if d > 1 then v := v.divBy d; e := e.divBy d; k0 := k0 / d
  -- k0 * e0 + e = v; variable 0 of the second result carries k0
  pure (v, e.add (.const k0))

def addBasis (c a : Nat) : M Unit := do
  if (← get).rel.contains a then return
  let (v, e) ← reduceBy c (.var a)
  let k0 := coef e 0
  let e := (e.sub (.const k0)).addMul k0 (.var a)
  match v, v.isConst with
  | .cons _ m _, none => modify fun g => { g with basis := g.basis.insert c ((g.basis.getD c #[]).push (m, v, e)) }
  | _, some c0 =>
    -- a relation: solve it for the atom with the longest definition
    let e := e.sub (.const c0)
    let mut best := (0, 0)
    for x in linVars e do
      let k := coef e x
      if (k = 1 || k = -1) && (← defOf x).isSome && !(← get).rel.contains x then
        let pos := (terms e).all fun t => t.2 = 0 || t.2 = x || t.1 * k < 0
        let n := psize (← expandLin 0 (.var x) id).1 + (if pos then 1000 else 0)
        if n > best.1 then best := (n, x)
    if best.1 > 1 then
      let x := best.2
      let z := e.scale (-(coef e x))   -- (combination) - x
      if ← setRel x (z.add (.var x)) then
        modify fun g => { g with basis := g.basis.insert c ((g.basis.getD c #[]).map fun (m, w, f) => (m, w, f.addMul (coef f x) z)) }
    else if psize e > 1 then trace fun _ => pure s!"unused relation {terms e}"
  | _, _ => pure ()

/-- Replaces the view of node `n` by a combination of atoms, new ones where needed. -/
def makeOperand (n w : Nat) (cs : List Nat) : M Unit := do
  if (← get).made.contains n then
    for c in cs do for a in linVars (← fact (← rep (.n n))).p do addBasis c a
    return
  modify fun g => { g with made := g.made.insert n }
  let i ← rep (.n n)
  let v ← if w = 0 then pure i else view (.n n) w
  let f ← fact v
  if f.p.isConst.isSome then return
  if let .cons _ a .nil := f.p then
    if isLinMono a then (for c in cs do addBasis c a); return
  if (← smallAtoms [f.p]).isSome then return
  let g0 ← get
  if g0.opts.keepInputs && (quadVars f.p).isEmpty &&
      (linVars f.p).all (fun a => match g0.kind[a]! with | .word k => k < g0.cx.nIn | _ => false) then return
  let lim := (← get).opts.limbs
  if !lim.isEmpty && !lim.contains n then
    let la := (← get).limbAtoms
    if (terms f.p).all fun t => t.2 = 0 || la.contains t.2 then return
  let mut cof : Cof := []
  let idx := (← get).index
  if !(← get).opts.plain && !lim.contains n && (terms f.p).all (fun t => t.2 = 0 || idx.contains t.2) then
    -- limb by limb
    let keys := ((linVars f.p).map (idx[·]!)).eraseDups
    for k in keys do
      let comp := pfilter (fun _ m => m ≠ 0 && idx[m]! = k) f.p
      if psize comp = 1 then (for c in cs do addBasis c (linVars comp).head!); continue
      let d : Int := content comp
      let prim := comp.divBy d
      let (a, sg) ← match (← get).byPoly[prim]?, (← get).byPoly[prim.scale (-1)]? with
        | some a, _ => pure (a, (1 : Int))
        | _, some a => pure (a, -1)
        | _, _ => do
          let x ← polyFact prim
          if keys.length = 1 then emit (.refine x d [(-1, v)])
          if let some s := (← get).given[prim]? then emit (.refine x 1 [(-1, s)])
          let xlo := (← fact x).r.lo
          let (a, _, _) ← atomise (← fLin (if keys.length = 1 && coef f.p 0 % d = 0 then coef f.p 0 / d else -xlo) [(1, x)]) n true
          modify fun g => { g with byPoly := g.byPoly.insert prim a, index := g.index.insert a k }
          pure (a, 1)
      let some (_, y, _) ← defOf a | throw "makeOperand"
      cof := (.const (-(sg * d)), y) :: cof
      for c in cs do addBasis c a
    if cof.isEmpty then return
  else
    let d : Int := content f.p
    let prim := f.p.divBy d
    let mut done := (← get).byPoly.contains prim
    if !done && !lim.contains n then
      for c in cs do
        let (r, e) ← reduceBy c prim
        if let some c0 := r.isConst then
          let k0 := coef e 0
          let q := (Poly.const c0).sub (e.sub (.const k0))
          let own := psize (← expandLin 0 prim id).1
          if k0 = 1 && (terms q).all (fun t => t.2 = 0 || t.1.natAbs ≤ 64) &&
              (← (linVars q).allM fun x => do pure (psize (← expandLin 0 (.var x) id).1 ≤ own)) then
            if let some y ← zeroByDefs (q.sub prim) then
              if q == prim then return
              cof := [(.const d, y)]; break
    if cof.isEmpty then
      let a ← match (← get).byPoly[prim]? with
        | some a => pure a
        | none => do
          let (a, _, _) ← atomise (← fDiv v d) n true
          modify fun g => { g with byPoly := g.byPoly.insert prim a, origin := g.origin.insert n a }
          pure a
      let some (_, y, _) ← defOf a | throw "makeOperand"
      cof := [(.const (-d), y)]
      for c in cs do addBasis c a
  emit (.reexp v cof)
  let nv ← pushS (← smp v)
  trace fun _ => do pure s!"factor {n}: {(terms f.p).take 12} as {terms (← fact nv).p}"
  if v = i then emit (.renode n nv cof)
  else
    emit (.reexp i cof)
    let j ← pushS (← smp i)
    emit (.renode n j cof)
    if w < 1000 then
      let _ ← sliceF i w inf
      let up := ((← get).pieces.getD i #[]).filter (w ≤ ·.1)
      modify fun g => { g with pieces := g.pieces.insert j (#[(0, w, nv)] ++ up) }

/-- At the first multiplication of a long product: its factors get their forms, the simplest first. -/
def startProduct (p : Pre) (n : Nat) : M Unit := do
  let some c := p.product[n]? | return
  if (← get).basis.contains c || (← get).opts.plain then return
  modify fun g => { g with basis := g.basis.insert c #[] }
  let mut l := #[]
  for k in p.factors.getD c [] do
    if k < n then
      let q := (← expandLin 0 (← fact (← rep (.n k))).p id).1
      l := l.push (psize q * 2 + (if (terms q).all (fun t => t.2 = 0 || t.1 > 0) then 0 else 1), k)
  trace fun _ => pure s!"product {c} at {n}: {l.size} of {(p.factors.getD c []).length} factors"
  for (_, k) in l.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)) do makeOperand k (p.operand.getD k 0) [c]

def rebind (n j : Nat) : M Unit := do
  if (← rep (.n n)) ≠ j then emit (.renode n j [])

/-- Chooses the fact that stands for a node from now on. -/
def topBits (p : Pre) (n : Nat) : M Unit := do
  if !(← get).opts.zero.isEmpty && p.cuts.contains (n, 52) && (← fact (← rep (.n n))).r.within 0 (pow2 53 - 1) then
    let m ← sliceF (← rep (.n n)) 52 inf
    if let .cons 1 b .nil := (← fact m).p then if !(← get).bits.contains b then
      emit (.boolSq m)
      let y ← pushS ((← smp m).map fun _ => 0)
      modify fun g => { g with bits := g.bits.insert b y }
  for k in [52, 47, 48] do
    if p.cuts.contains (n, k) && p.cuts.contains (n, k + 1) && p.cuts.contains (n, k + 2) then
      let i ← rep (.n n)
      if (← get).pieces.contains i then return
      if !(← refine i 0 (3 * pow2 k - 1) true) then return
      let h ← sliceF i (k + 1) inf
      let m ← sliceF i k (k + 1)
      let l ← sliceF i 0 k
      if let (.cons 1 a .nil, .cons 1 b .nil) := ((← fact h).p, (← fact m).p) then
        let z ← fMul h m
        emit (.refineCases z [a, b] [[(1, [])], [(1, [])], [(1, [])], [(1, [(1, l), (-1, i)])]])
        for (x, f) in [(a, h), (b, m)] do
          emit (.boolSq f)
          let y ← pushS ((← smp f).map fun _ => 0)
          modify fun g => { g with bits := g.bits.insert x y }
        if (← fact z).r.within 0 0 then modify fun g => { g with excl := (a, b, z) :: g.excl }

/-- After a test of two bits that exclude each other: the result becomes an atom. -/
def afterTest (n : Nat) : M Unit := do
  let i ← rep (.n n)
  let f ← fact i
  for (a, b, z) in (← get).excl do
    let c := coef f.p (Mono.mul a b)
    if c ≠ 0 && f.r.within 0 1 then
      emit (.reexp i [(.const (-c), z)])
      let j ← fLin 1 [(-1, ← pushS (← smp i))]
      let (x, fa, y) ← atomise j n true
      emit (.renode n (← fLin 1 [(-1, fa)]) [(.const (-c), z), (.const 1, y)])
      emit (.boolSq fa)
      let w ← pushS ((← smp fa).map fun _ => 0)
      modify fun g => { g with bits := g.bits.insert x w, origin := g.origin.insert n x }
      let _ ← setRel x (← fact j).p
      return

def settle (p : Pre) (n : Nat) : M Unit := do
  if p.cuts.contains (n, 0) then narrow n (← rep (.n n))
  if let some lo := p.outLo[n]? then rebind n (← canon (← rep (.n n)) lo 64)
  else if p.needU.contains n && p.needS.contains n && (p.cuts.contains (n, 63) || (← smp (← rep (.n n))).any (· < 0)) then
    rebind n (← canon (← rep (.n n)) (-(pow2 63)) 64)
    if p.cuts.contains (n, 63) then cutAt (← rep (.n n)) 63
  else if p.needU.contains n then
    let i ← rep (.n n)
    let mut done := false
    if (← smp i).any (· < 0) && (← smallAtoms [(← fact i).p]).isNone then
      -- a small signed number: its sign is the piece above the first cut that holds it
      for c in List.range 64 do
        if ← (pure (!done && c > 0 && p.cuts.contains (n, c)) <&&> refine i (-(pow2 c)) (pow2 c - 1)) then
          cutAt i c
          let j ← sliceF i 0 64
          let ps := ((← get).pieces.getD i #[]).filter (·.1 < 64)
          modify fun g => { g with pieces := g.pieces.insert j (ps.modify (ps.size - 1) fun x => (x.1, inf, x.2.2)) }
          rebind n j; done := true
    if !done then rebind n (← canon i 0 64)
  else if p.needS.contains n then rebind n (← canon (← rep (.n n)) (-(pow2 63)) 64)
  topBits p n
  if p.shared.contains n && !p.operand.contains n && (← get).opts.limbs.isEmpty then
    let i ← rep (.n n)
    if psize (← fact i).p > 1 && (← smallAtoms [(← fact i).p]).isNone then
      let (_, fa, z) ← atomise i n true
      emit (.renode n fa [(.const (-1), z)])
  if (← get).opts.limbs.contains n then
    makeOperand n (p.operand.getD n 52) []
    if let .cons _ a .nil := (← fact (← rep (.n n))).p then modify fun g => { g with limbAtoms := g.limbAtoms.insert a }
  else if let some w := p.operand[n]? then
    let cs := p.inProduct.getD n []
    let g ← get
    let started := cs.filter g.basis.contains
    if g.opts.plain then makeOperand n w [] else if cs.isEmpty || !started.isEmpty || p.shared.contains n then makeOperand n w started

/-- Makes a factor of a product of doubles an operand when it is first used. -/
def settleF (p : Pre) (a : Atom) : M Unit := do
  if let .n n := a then
    if p.foperand.contains n then limbify n

/-- Bounds a sum of halves of products: high halves are written by the products, and factors by their limbs. -/
def expandBound (i : Nat) : M Unit := do
  let g ← get
  let mut p := (← fact i).p
  let mut lin : Lin := []
  let mut K : Int := 1
  for _ in [0:200] do
    let q := (linVars p).foldl (fun b v => if v > b && g.kind[v]! matches .quot _ then v else b) 0
    let .quot l := g.kind[q]! | break
    let z := g.lowZ.getD l l
    let u := coef p q
    let w := coef (← fact z).p q
    let m1 : Int := w.natAbs / Int.gcd u w
    let m2 := -(u * m1 / w)
    p := (p.scale m1).addMul m2 (← fact z).p
    lin := (m2, z) :: lin.map fun (c, j) => (c * m1, j)
    K := K * m1
  for _ in [0:64] do
    let some v ← (quadVars p).findM? fun v => do pure (← defOf v).isSome | break
    let some (_, z, _) ← defOf v | break
    let cof := (split1 v p).2
    p := p.add ((← fact z).p.mul cof)
    lin := (1, ← fMul z (← polyFact cof)) :: lin
  emit (.refine i K lin)
  let r := (← fact i).r
  if r.lo / pow2 64 ≠ r.hi / pow2 64 then say s!"expanded {hexI r.lo} {hexI r.hi}: {(terms p).map fun t => (hexI t.1, monoVars t.2)}"

def doCat (p : Pre) (n : Nat) (st : Stmt) (l : List Slice) : M Unit := do
  if let some (k, lo) := asByteSar l then
    let i ← rep (.n k)
    if ← (pure (decide ((← fact i).r.lo < 0)) <&&> refine i (-(pow2 56)) (pow2 56 - 1)) then
      let t ← sliceF i 56 inf
      let first ← fLin 0 [(1, ← sliceF i lo 56), (-255 * pow2 (56 - lo), t)]
      let byte ← fLin 0 [(-255, t)]
      emit (.cat (⟨← sliceF i 0 lo, first⟩ :: List.replicate (lo / 8) ⟨← sliceF i 0 56, byte⟩) false)
      let _ ← newFact
      rebind n (← sliceF i lo inf)
      return
    rebind k (← canon i 0 64)
  -- the lowest bit of a word becomes an atom, and the word is written with it
  if let [⟨.n k, 0, 1⟩] := l.filter (fun s => s.src != .c 0) then
    let i ← rep (.n k)
    if !p.operand.contains k && (← smallAtoms [(← fact i).p]).isNone then
      let b ← sliceF i 0 1
      if psize (← fact b).p > 1 && (← smallAtoms [(← fact b).p]).isNone then
        let (_, fa, z) ← atomise b n false
        emit (.reexp i [(.const (-1), z)])
        let j ← pushS (← smp i)
        emit (.renode k j [(.const (-1), z)])
        let ps := ((← get).pieces.getD i #[]).map fun x => if x.1 = 0 then (0, 1, fa) else x
        modify fun g => { g with pieces := g.pieces.insert j ps }
  let mut pos := 0
  let mut ps := #[]
  let mut raw := false
  let mut lin := []
  for sl in l do
    match sl.src with
    | .c v => ps := ps.push ⟨0, 0⟩; lin := (pow2 pos, ← fLin ((v.toNat >>> sl.lo) % 2 ^ sl.len : Nat) []) :: lin
    | .n k =>
      let i ← rep sl.src
      if (← get).opts.lowAtomise = 0 && (← fact i).r.lo < 0 && !p.needS.contains k then let _ ← refine i 0 (pow2 48 - 1)
      if p.cuts.contains (k, 64) && !(← get).pieces.contains i then
        let r := (← fact i).r
        if r.lo / pow2 64 ≠ r.hi / pow2 64 then
          if (← get).opts.atomLo then
            emit (.refine i 1 [])
            let r := (← fact i).r
            if r.lo / pow2 64 ≠ r.hi / pow2 64 then expandBound i
      if (← get).opts.plain then for c in [1:65] do if p.cuts.contains (k, c) then cutAt i c
      let top := pos + sl.len ≥ 64 && !p.cuts.contains (k, sl.lo + sl.len) && ((← smallAtoms [(← fact i).p]).isNone || (st matches .op .shl .. && !p.needU.contains n))
      let lo ← sliceF i 0 sl.lo
      let m ← sliceF i sl.lo (if top then inf else sl.lo + sl.len)
      raw := raw || top
      ps := ps.push ⟨lo, m⟩; lin := (pow2 pos, m) :: lin
    pos := pos + sl.len
  match st with
  | .op .shl .. => emit (.alias (← fLin 0 lin) 0)
  | _ =>
    let mut v := Array.replicate (← ns) (0 : Int)
    for (c, i) in lin do v := Array.zipWith (fun x y => x + c * y) v (← smp i)
    emit (.cat ps.toList raw)
    let _ ← pushS v
    if let [⟨.n _, _, 29⟩, ⟨.c c, 0, 3⟩, ⟨.n _, _, 29⟩] := l then
      modify fun g => { g with packed := g.packed.insert n (ps[0]!.m, c.toNat % 8, ps[2]!.m) }
      return
    if let ⟨.n k, lo, len⟩ :: _ :: _ := l then
      if lo + len = 64 && l.all (·.src == .n k) then
        let j ← sliceF (← rep (.n k)) lo inf
        if ((← fact j).p.sub (← fact (← rep (.n n))).p).allDvd (pow2 64) then rebind n j
  let i ← rep (.n n)
  let f ← fact i
  let one := (l.filter fun s => s.src matches .n _).length = 1 && l.all fun s => s.src matches .n _ || s.src == .c 0
  if one && !raw && psize f.p > max 1 (← get).opts.lowAtomise && f.r.within 0 (pow2 62) && !p.operand.contains n then
    let d : Int := content f.p
    let (a, fa, z) ← atomise (← fDiv i d) n false
    modify fun g => { g with origin := g.origin.insert n a }
    if let [pc] := ps.toList then if d = 1 && (← fact pc.m).p == f.p then modify fun g => { g with lowZ := g.lowZ.insert pc.m z }
    emit (.renode n (← fLin 0 [(d, fa)]) [(.const (-d), z)])
  else if psize f.p ≤ 8 && l.length > 1 then emit (.refine i 1 [])

def doCases (st : Stmt) : M Bool := do
  let mut vs := []
  for a in st.atoms do
    if let .n _ := a then
      if let some u ← smallAtoms [(← fact (← rep a)).p] then vs := (vs ++ u).eraseDups
  if vs.length > 4 then return false
  let s := (← get).st
  try
    let r ← interp vs [] fun asg =>
      match s.stmtBase asg st with
      | some f => pure f.p
      | none => throw "no case"
    emit (.cases vs r)
  catch _ => return false
  let _ ← newFact
  pure true

/-- After a masked addition: the range is that of the base plus that of the masked term. -/
def afterMux (n : Nat) (c y : Atom) : M Unit := do
  let i ← rep (.n n)
  let a ← rep y
  let d := (← fact i).p.sub (← fact a).p
  if d == .nil || psize d > 12 then return
  let some vs ← smallAtoms [(← fact (← rep c)).p] | return
  let fd ← polyFact d
  let fd ← if psize d = 1 then fLin 0 [(1, fd), (0, fd)] else pure fd
  let mut vs := vs
  let mut hint : Lin := []
  if let [x] := vs then
    if let some (q, y) := (← get).rel[x]? then
      if (← get).bits.contains x then vs := x :: pvars q; hint := [(pow2 70, y)]
  emit (.refineCases fd vs (List.replicate 8 [(1, hint)]))
  emit (.refine i 1 [(-1, a), (-1, fd)])

def doDisj (a b : Atom) : M Bool := do
  match (← get).st.body.head? with
  | some (.op .or ..) | some (.op .xor ..) => pure ()
  | _ => return false
  for (x, y) in [(a, b), (b, a)] do
    let g ← fact (← rep y)
    let k := tzAux 64 (content g.p)
    if k > 0 then
      let i ← rep x
      if ← refine i 0 (pow2 k - 1) then
        let v := Array.zipWith (· + ·) (← smp i) (← smp (← rep y))
        emit (.disj k i); let _ ← pushS v; return true
  pure false

def havoc (p : Pre) (n : Nat) (st : Stmt) : M Unit := do
  if !(← get).opts.relaxed then say s!"node {n} taken as unknown: {(toString (repr st)).take 200}"
  emit (.skip 1)
  wordAtom p n 0 (.havoc n 0)

def product (memo : Memo) (t : Nat) (a b : Atom) (w cut : Nat) : M (Memo × Nat × Nat × Nat × Nat) := do
  let k := key t a b (.c 0)
  let sw := (sort2 a b).1 ≠ a
  if let some (x, y, l, h) := memo[k]? then return (memo, if sw then y else x, if sw then x else y, l, h)
  let x ← view a w
  let y ← if a = b then pure x else view b w
  for (u, v, nd) in [(x, y, a), (y, x, b)] do
    if let some c := (← fact v).p.isConst then
      let j := c.toNat.log2
      if cut > 0 && c == pow2 j && j < cut && (← fact u).p.isConst.isNone then
        let r ← rep nd
        let own ← if r ≠ u && w < 1000 then (do pure ((← sliceF r 0 w) == u)) else pure false
        let l ← fLin 0 [(c, ← sliceF (if own then r else u) 0 (cut - j))]
        let h ← if own then sliceF r (cut - j) w else sliceF u (cut - j) inf
        return (memo.insert k (if sw then y else x, if sw then x else y, l, h), x, y, l, h)
  let pr ← match (← fact x).p.isConst, (← fact y).p.isConst with
    | some c, _ => fLin 0 [(c, y)]
    | _, some c => fLin 0 [(c, x)]
    | _, _ => fMul x y
  let (l, h) ← if cut = 0 then pure (pr, pr) else do pure (← sliceF pr 0 cut, ← sliceF pr cut inf)
  pure (memo.insert k (if sw then y else x, if sw then x else y, l, h), x, y, l, h)

def chain (memo : Memo) (t w : Nat) (a b c : Atom) (signed : Bool := false) : M (Memo × Nat × Nat × Nat × Nat × Nat) := do
  let k := key t a b c
  let k := (k.1 + 10 * w + (if signed then 5 else 0), k.2)
  let z ← viewU c 1
  let x ← view a (if signed then 1000 + w else w)
  let y ← view b (if signed then 1000 + w else w)
  if let some (l, h, _, _) := memo[k]? then return (memo, x, y, z, l, h)
  let sg : Int := if t = 0 then 1 else -1
  let s ← fLin 0 [(1, x), (sg, y), (sg, z)]
  let l ← sliceF s 0 w
  let h ← fLin 0 [(sg, ← sliceF s w inf)]
  pure (memo.insert k (l, h, 0, 0), x, y, z, l, h)

def sumFact (rs : Ranges) (at' : Nat → Atom) (e : Fe) (r : Rng) : M Nat := do
  let mut l := []
  for (i, c) in e do
    match at' i with
    | .c v => l := (c, ← fLin (dec (rs.get i).lo v) []) :: l
    | a => l := (c, ← rep a) :: l
  let s ← fLin 0 l
  let s ← if l.length = 1 then fLin 0 ((0, s) :: l) else pure s
  if !(← refine s r.lo r.hi true) then
    let (q, cs) ← expandLin 0 (← fact s).p id
    let (q, cs) ← if q.isConst.isSome || !(← get).opts.signed then pure (q, cs) else expandLin 0 (← fact s).p fun _ => true
    if q.isConst.isSome then emit (.refine s 1 (cs.map fun (c, z) => (c.isConst.getD 0, z)))
  pure s

def indexElems (es : List Fe) (node : Nat → Nat) : M Unit := do
  for e in es do
    if e.length > 1 then
      for (t, x) in (List.range e.length).zip e do
        if let some a := (← get).origin[node x.1]? then
          modify fun g => { g with index := g.index.insertIfNew a (e.length * 1000 + t : Nat) }

/-- Multiples obtained from calls: form in the result atoms, and number of the multiple. -/
abbrev Mults := List (Poly × Nat)

def doApp (p : Pre) (n f : Nat) (args : List Atom) (k : Nat) : M Mults := do
  let at' := fun i => (listAt args i).getD (.c 0)
  let mut only := none
  if let (some grow, false, some sp) := ((← get).opts.grow, (← get).opts.relaxed, (← get).cx.calls.lookup f) then
    let mut ws : Ranges := []
    for (i, t) in sp.inp.words do
      if i ≥ vbase then
        if let .n v ← sideAtom args i then if p.foperand.contains (v % vbase) then limbifyAt v
      let r ← match at' i with
        | .c v => pure (Rng.pt (dec t.lo v))
        | a => do
          let j ← rep a
          let j' ← if i < vbase then canon j 0 64 else pure j
          tighten j'; pure (← fact j').r
      ws := ws ++ [(i, ⟨r.lo / pow2 36 * pow2 36, (r.hi / pow2 36 + 1) * pow2 36⟩)]
    let fits := fun (e : Nat × Spec) => e.1 == f && (e.2.inp.words.zip ws).all fun (a, b) =>
      a.2.lo ≤ b.2.lo && b.2.hi ≤ a.2.hi && b.2.lo - a.2.lo ≤ pow2 38 && a.2.hi - b.2.hi ≤ pow2 38
    only := (← get).cx.calls.findIdx? fits
    if only.isNone then
      let some r := grow f { sp.inp with words := ws } | throw s!"call of {f} at node {n}: not proved for {ws.map fun e => s!"{hexI e.2.lo}..{hexI e.2.hi}"}"
      only := some (← get).cx.calls.length
      modify fun g => { g with cx := { g.cx with calls := g.cx.calls ++ [(f, r.1)] }, grown := g.grown.push (f, r) }
  let calls := (← get).cx.calls
  let mut why := ""
  for (which, (h, sp)) in (List.range calls.length).zip calls do
    if h ≠ f || only.any (· ≠ which) then continue
    let mut ok := true
    for i in sideIdx sp.inp do
      if i ≥ vbase then
        if let .n v ← sideAtom args i then if p.foperand.contains (v % vbase) then limbifyAt v
    for (i, r) in sp.inp.words do
      if let .n _ := at' i then
        if !(← refine (← rep (at' i)) r.lo r.hi) then
          ok := false
          let x ← fact (← rep (at' i))
          why := why ++ s!" [spec {which}: argument {i} in {hexI x.r.lo}..{hexI x.r.hi}, wanted {hexI r.lo}..{hexI r.hi}]"
          break
    let relaxed := (← get).opts.relaxed
    if !ok && !relaxed then continue
    let sums ← sp.inp.sums.mapM fun e => sumFact sp.inp.words at' e.1 e.2
    let sums := sums ++ (← sideHints sp.inp at').1
    if relaxed && (step (← get).cx (← get).st (.app which sums)).isNone then
      modify fun g => { g with st := { g.st with body := g.st.body.tail, cur := g.st.cur + k, last := some ⟨n, k, sp, args⟩ } }
    else if (step (← get).cx (← get).st (.app which sums)).isNone then
      why := why ++ s!" [spec {which}: sums]"; continue
    else emit (.app which sums)
    let outIdx := HashSet.ofList (sideIdx sp.out)
    let views := (sideIdx sp.out).filter (· ≥ vbase)
    for j in views do
      wordAtom p (n + j) (sp.out.words.get j).lo (.appWord j); setGrid (n + j % vbase) (j / vbase - 1)
    for j in List.range k do
      if views.any (· % vbase == j) then continue
      if p.live.contains (n + j) || outIdx.contains j then
        wordAtom p (n + j) (sp.out.words.get j).lo (.appWord j)
    assume sp.out (n + ·) false
    indexElems sp.out.elems (n + ·)
    let mut ms := []
    let m := (← get).cx.spec.m
    if sp.m % m = 0 then
      for (t, e) in (List.range sp.out.elems.length).zip sp.out.elems do
        let some q := (← get).st.feOf sp.out.words (fun j => some (.n (n + j))) e | throw "call: element"
        ms := (centre m q, (← get).st.nM) :: ms
        if let some (_, a) := lead (centre m q) then modify fun g => { g with mults := g.mults.insert a g.st.nM }
        emit (.appElem t)
    if let some a := (← get).st.fesOf sp.inp.words (listAt args) sp.inp.elems then
      modify fun g => { g with callLog := g.callLog.push (a.map (centre m), ms.reverse) }
    for j in List.range k do if p.live.contains (n + j) && !(← get).grid.contains (n + j) then settle p (n + j)
    return ms
  let mut rs := ""
  if let some sp := calls.lookup f then
    for e in sp.inp.elems do
      for (i, _) in e do
        let x ← fact (← rep (at' i))
        rs := rs ++ s!" {hexI x.r.lo} {hexI x.r.hi}"
  throw s!"call of {f} at node {n}: no specification applies:{why}\nRANGES {f}{rs}"

/-- The words whose guesses are tested: for a test, the word and, for a carry, the column it is compared with. -/
def tests (f : Fn) (zero : List Nat) : HashMap Nat (Nat × Option Nat) := Id.run do
  let b : HashMap Nat Stmt := HashMap.ofList (numbered f.nIn f.body).toList
  let mut r := {}
  for d in zero do
    match b[d]? with
    | some (.cat [⟨.n t, _, _⟩]) => r := r.insert d (t, none)
    | some (.op .sub (.n x) (.n y) _) =>
      if let (some (.cat [⟨.n t, _, _⟩]), some (.cat [⟨.n c, _, _⟩])) := (b[x]?, b[y]?) then r := r.insert d (c, some t)
    | some (.op .sub (.c 0) (.n x) _) =>
      if let some (.op .add (.n y) (.n m) _) := b[x]? then if let some (.cat [⟨.n t, _, _⟩]) := b[y]? then r := r.insert d (t, some m)
    | some (.op .add ..) => r := r.insert d (0, some 1)
    | _ => pure ()
  pure r

/-- After the test d of the word t. -/
def afterZero (p : Pre) (k d t : Nat) (col : Option Nat) : M Unit := do
  emit (.assume k)
  let z ← rep (.n d)
  let i ← rep (.n t)
  match col with
  | none =>
    let a ← sliceF i 53 54
    emit (.refine a 1 [(-1, z)])
    tightenIfAtom a
    emit (.refine i 1 [(-1, ← sliceF i 0 53), (-(pow2 53), a), (-(pow2 54), ← sliceF i 54 inf)])
    modify fun g => { g with pieces := g.pieces.erase i }
  | some c =>
    if t < c then return     -- the first of the two differences
    let z2 := z
    let z ← rep (.n (d - 1))
    emit (.refine z 1 [(1, z2)])
    let j ← rep (.n c)
    if c < (← get).cx.nIn then      -- the mask c is minus bit 52 of the word
      let (_, fa, zl) ← atomise (← sliceF i 0 52) t false
      emit (.renode t (← fLin 0 [(1, fa), (-(pow2 52), j)]) [(.const (-1), zl), (.const (-(pow2 52)), z)])
      if let .cons 1 b .nil := (← fact (← sliceF i 52 inf)).p then
        let q := (← fact j).p.scale (-1)
        emit (.refine z2 1 [(1, z)])
        modify fun g => { g with rel := g.rel.insert b (q, z2) }
      return
    let cy ← fLin 0 [(1, i), (-1, j)]
    let _ ← refine cy (-(pow2 20)) (pow2 20) true
    let e ← fLin 0 [(2, ← sliceF i 53 inf), (-2, ← sliceF j 53 inf)]
    let l' ← sliceF i 0 52
    emit (.refine e (pow2 52) [(-1, ← sliceF j 0 52), (1, l'), (-1, cy), (pow2 52, z)])
    emit (.cong e 2 0)
    let q ← sliceF j 52 inf
    let u ← fLin 0 [(1, i), (-(pow2 52), q)]
    emit (.refine u 1 [(-1, l'), (-(pow2 52), z), (-(pow2 52), e)])
    modify fun g => { g with pieces := g.pieces.insert i #[(0, 52, u), (52, inf, q)] }
  settle p t

def forward (p : Pre) (f : Fn) : M Mults := do
  let zero := (← get).opts.zero
  let ts := tests f zero
  let late : HashMap Nat Bool := HashMap.ofList (ts.toList.filterMap fun e => if e.2.2.any (fun c => e.2.1 < c || c < f.nIn) then none else some (e.2.1, e.2.2.isNone))
  let settle := fun (p : Pre) (n : Nat) => do
    if let some top := late[n]? then
      if top then rebind n (← canon (← rep (.n n)) 0 64); let _ ← refine (← rep (.n n)) 0 (pow2 54 - 1) true
    else if let some (t, c) := ts[n]? then afterZero p (zero.idxOf n) n t c
    else settle p n
  let mut memo : Memo := {}
  let mut skip := 0
  let mut ms : Mults := []
  for (n, st) in numbered f.nIn f.body do
    if st.width = 1 && !(st matches .app ..) && !p.live.contains n then skip := skip + 1; continue
    if skip > 0 then emit (.skip skip); skip := 0
    if let some l := asCat st then doCat p n st l; settle p n; continue
    startProduct p n
    match st with
    | .app g args k => ms := (← doApp p n g args k) ++ ms; continue
    | .assert a => let _ ← refine (← rep a) 1 (pow2 64 - 1) true; emit .assert; continue
    | .op o a b c =>
      match o with
      | .add | .adc | .sub | .sbb =>
        let t := if o = .add || o = .adc then 0 else 1
        let c := if o = .add || o = .sub then .c 0 else c
        if p.sib.contains (key t a b c) then
          let (m, _, _, z, l, _) ← chain memo t 64 a b c
          memo := m; emit (.alias l z)
        else
          let z ← viewU c 1
          let sg : Int := if t = 0 then 1 else -1
          let comb := fun (x y : Nat) => do
            pure (Array.zipWith (fun u v => u + sg * v) (Array.zipWith (fun u v => u + sg * v) (← smp x) (← smp y)) (← smp z))
          let v ← comb (← rep a) (← rep b)
          let mut done := false
          if !v.all (fun x => 0 ≤ x && x < pow2 64) then
            let x ← signedRep a
            let y ← signedRep b
            if (x ≠ (← rep a) || y ≠ (← rep b)) && inWord (← comb x y) then
              emit (.alias (← fLin 0 [(1, x), (sg, y), (sg, z)]) z); done := true
          if !done then
            emit (.raw z)
            let i ← pushS v
            if psize (← fact i).p ≤ 8 then emit (.refine i 1 [])
            if o = .add && b = .c 0xe0000000 then
              if let .n k := a then if let some (l, 0, h) := (← get).packed[k]? then
                modify fun g => { g with packed := g.packed.insert n (l, 7, h) }
            if o = .add && b ≠ .c 0xe0000000 then
              for (x, y) in [(a, b), (b, a)] do
                if let .n k := y then if let some (l, c, h) := (← get).packed[k]? then
                  let _ ← refine (← rep x) 0 1
                  let _ ← refine (← rep x) 0 (pow2 29)
                  let s ← fLin 0 [(1, l), (1, ← rep x)]
                  let (q, r) ← splitFact s 29
                  if c = 0 then modify fun g => { g with pieces := g.pieces.insert i #[(0, 29, r), (29, 32, q), (32, inf, h)], low32 := g.low32.insert n s }
                  if c = 7 then
                    let m ← fLin 7 [(-7, q)]
                    let t ← fLin 0 [(1, h), (1, q)]
                    modify fun g => { g with pieces := g.pieces.insert i #[(0, 29, r), (29, 32, m), (32, inf, t)] }
            let lowOf := fun (x : Atom) => do
              match x with
              | .n k => pure ((← get).low32[k]?)
              | _ => pure none
            let la ← lowOf a
            let lb ← lowOf b
            if la.isSome || lb.isSome then
              let u ← fLin 0 [(1, la.getD (← rep a)), (sg, lb.getD (← rep b))]
              modify fun g => { g with low32 := g.low32.insert n u }
            if o = .add && b = .c 0xe0000000 then
              if let some #[(0, 29, r), (29, 32, q), (32, _, h)] := (← get).pieces[← rep a]? then
                let m ← fLin 7 [(-7, q)]
                let t ← fLin 0 [(1, h), (1, q)]
                modify fun g => { g with pieces := g.pieces.insert i #[(0, 29, r), (29, 32, m), (32, inf, t)] }
            if let some s := (← get).given[(← fact i).p]? then emit (.refine i 1 [(-1, s)])
      | .fma np nc => settleF p a; settleF p b; doFma n np nc a b c; limbIf n; continue
      | .fmaOk np nc => settleF p a; settleF p b; doFmaOk np nc a b c
      | .freduceOk m => doReduceOk m a
      | .freduce m => doReduce n m a; limbIf n; continue
      | .carry w => let (m, x, y, z, l, h) ← chain memo 0 w a b c; memo := m; emit (.carry x y z l h)
      | .borrow w => let (m, x, y, z, l, h) ← chain memo 1 w a b c; memo := m; emit (.carry x y z l h)
      | .ltu => let (m, x, y, z, l, h) ← chain memo 1 64 a b (.c 0); memo := m; emit (.carry x y z l h)
      | .lts => let (m, x, y, z, l, h) ← chain memo 1 64 a b (.c 0) true; memo := m; emit (.carry x y z l h)
      | .mul =>
        if p.sib.contains (key 2 a b (.c 0)) then
          let (m, _, _, l, _) ← product memo 2 a b 64 64; memo := m; emit (.alias l 0)
        else if p.sib.contains (key 3 a b (.c 0)) then
          let (m, _, _, l, _) ← product memo 3 a b 1064 64; memo := m; emit (.alias l 0)
        else
          let x ← signedRep a
          let y ← signedRep b
          emit (.alias (← fMul x y) 0)
      | .umulh => let (m, x, y, l, h) ← product memo 2 a b 64 64; memo := m; emit (.prodHi x y l h)
      | .smulh => let (m, x, y, l, h) ← product memo 3 a b 1064 64; memo := m; emit (.prodHi x y l h)
      | .mul52hi => let (m, x, y, l, h) ← product memo 4 a b 52 52; memo := m; emit (.prodHi x y l h)
      | .mul52lo =>
        let neg := match b with
          | .c v => a matches .n _ && v.toNat % 2 ^ 52 ≥ 2 ^ 51 + 1 && !p.sib.contains (key 4 a b (.c 0))
          | _ => false
        if neg then
          -- the constant stands for a negative number
          let x ← viewU a 52
          let y ← viewU b 52
          let c := (← fact y).p.isConst.getD 0 - pow2 52
          emit (.prodLo x y (← sliceF (← fLin 0 [(c, x)]) 0 52))
        else
          let (m, x, y, l, _) ← product memo 4 a b 52 52; memo := m; emit (.prodLo x y l)
          if (← get).opts.atomLo && !(quadVars (← fact l).p).isEmpty then
            let (_, fa, z) ← atomise l n false
            emit (.renode n fa [(.const (-1), z)])
            modify fun g => { g with lowZ := g.lowZ.insert l z }
      | .mul32u => let (m, x, y, l, _) ← product memo 5 a b 32 0; memo := m; emit (.prodLo x y l)
      | .mul32s => let (m, x, y, l, _) ← product memo 6 a b 1032 0; memo := m; emit (.prodLo x y l)
      | .sar =>
        if let .c v := b then
          let x ← viewS a 64
          let k := min v.toNat 63
          emit (.sar x (← sliceF x 0 k) (← sliceF x k inf))
          if (← get).opts.lowAtomise = 0 then
            let h ← sliceF x k inf
            if (← fact h).r.lo < 0 then let _ ← refine h 0 (← fact h).r.hi
        else havoc p n st
      | .sext w => if a matches .n _ then emit (.sext (← viewS a w)) else if !(← doCases st) then havoc p n st
      | _ =>
        if let (.xor, .n x, .n y) := (o, a, b) then
          let (t, m) := if x < f.nIn then (y, x) else (x, y)
          if !zero.isEmpty && m < f.nIn && (← fact (← rep (.n m))).r.within (-1) 0 then      -- digits complemented by a mask
            makeOperand t 52 []
            let lo := (← fact (← sliceF (← rep (.n t)) 0 52)).p
            let mp := (← fact (← rep (.n m))).p
            if ← doCases st then
              let l ← polyFact (lo.sub (mp.mul ((Poly.const (pow2 52 - 1)).sub (lo.scale 2))))
              emit (.refineCases l (pvars mp) [[(1, [])], [(1, [])]])
              let i ← rep (.n n)
              let h ← fDiv (← fLin 0 [(1, i), (-1, l)]) (pow2 52)
              modify fun g => { g with pieces := g.pieces.insert i #[(0, 52, l), (52, inf, h)] }
              settle p n; continue
        if let (.tern 120, .n m) := (o, b) then
          if !zero.isEmpty && m < f.nIn then
            if ← doCases st then
              emit (.refineCases (← rep (.n n)) (pvars (← fact (← rep b)).p) [[(1, [])], [(1, [])]])
              settle p n; continue
        if let (.xor, .n _, .c v) := (o, a, b) then
          if v.toNat &&& (v.toNat + 1) = 0 then let _ ← refine (← rep a) 0 v.toNat
        if ← (if o = .or then doDisj a b else pure false) then pure ()
        else if ← doCases st then (if o = .eqz then afterTest n else if o = .mux then afterMux n a c
          else do if (o matches .tern _) && !(quadVars (← fact (← rep (.n n))).p).isEmpty && (List.range 64).any (fun k => p.cuts.contains (n, k)) then makeOperand n 0 [])
        else if ← (if o = .or || o = .xor then doDisj a b else pure false) then pure ()
        else if ← (if o = .eqz then do refine (← rep a) 1 (pow2 64 - 1) else pure false) then emit .nonzero; let _ ← newFact
        else if o = .xor && ((← fact (← rep a)).p.allDvd (pow2 63) || (← fact (← rep b)).p.allDvd (pow2 63)) then
          emit .xorTop; let _ ← newFact
        else if isBoolOp o then wordAtom p n 0 .bool
        else if o = .and then
          let x ← viewU a 64
          let y ← viewU b 64
          wordAtom p n 0 (.andLe (if (← fact x).r.hi ≤ (← fact y).r.hi then x else y))
        else havoc p n st
    | _ => if !(← doCases st) then havoc p n st
    settle p n
  if skip > 0 then emit (.skip skip)
  pure ms

end NistP.Arith.Hint
