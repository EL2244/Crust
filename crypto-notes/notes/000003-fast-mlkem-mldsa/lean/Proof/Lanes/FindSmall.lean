import Proof.Lanes.Small
import Std.Data.HashMap
import Std.Data.HashSet
/-! # The search for lemmas and for range tests (not trusted) -/
namespace PQ.Lanes
open Isa Std

/-! ## Partitioning a box -/

partial def findCut (L : Lemma) (b : Box) (budget : Nat) : Option (Cut × Nat) :=
  if budget == 0 then none else
  if b.all fun x => x.1 == x.2 then (if L.point b then some (.point, 1) else none) else
  if L.piece b then some (.piece, 1) else
  -- small leaves first; then halves of the widest
  let open_ := b.zipIdx.filter fun x => x.1.1 < x.1.2
  let i := match open_.find? fun x => x.1.2 - x.1.1 == 1 with
    | some x => x.2
    | none => (open_.foldl (fun (m : (Int × Int) × Nat) x => if x.1.2 - x.1.1 > m.1.2 - m.1.1 then x else m) open_.head!).2
  let mid := (b.lo i + b.hi i) / 2
  match findCut L (b.set i (b.lo i, mid)) budget with
  | none => none
  | some (l, n) =>
    match findCut L (b.set i (mid + 1, b.hi i)) (budget - n) with
    | none => none
    | some (r, k) =>
      let whole (c : Cut) (lo hi : Int) := match c with | .point => lo == hi | .each j .point => j == i | _ => false
      if open_.length == 1 && whole l (b.lo i) mid && whole r (mid + 1) (b.hi i) then some (.each i .point, n + k)
      else some (.split i mid l r, n + k)

/-- Adjacent pieces along one leaf are merged where the check still passes. -/
partial def sweep (L : Lemma) (i : Nat) (b : Box) (budget : Nat) : Option (List (Int × Cut)) := Id.run do
  let mut at_ := b.lo i
  let mut out : Array (Int × Cut) := #[]
  let mut n := 0
  while at_ ≤ b.hi i do
    n := n + 1
    if n > budget then return none
    let ok (w : Int) := L.piece (b.set i (at_, at_ + w))
    if at_ + 1 ≤ b.hi i && ok 1 then
      let mut w : Int := 1
      while at_ + 2 * w ≤ b.hi i && ok (2 * w) do w := 2 * w
      let mut step := w / 2
      if at_ + 2 * w > b.hi i && ok (b.hi i - at_) then w := b.hi i - at_; step := 0
      while step > 0 do
        if at_ + w + step ≤ b.hi i && ok (w + step) then w := w + step
        step := step / 2
      if w ≥ 3 then out := out.push (at_ + w, .piece); at_ := at_ + w + 1; continue
    if !L.point (b.set i (at_, at_)) then return none
    match out.back? with
    | some (_, .each ..) => out := out.pop.push (at_, .each i .point)
    | _ => out := out.push (at_, .each i .point)
    at_ := at_ + 1
  return some out.toList

partial def balanced (i : Nat) (a : Array (Int × Cut)) : Cut :=
  if a.size == 1 then a[0]!.2 else
  let h := a.size / 2
  .split i a[h - 1]!.1 (balanced i (a.extract 0 h)) (balanced i (a.extract h a.size))

/-- Small leaves are split, and a single wide one is swept. -/
partial def cutFor (L : Lemma) (b : Box) (budget : Nat := 400000) : Option Cut :=
  let open_ := b.zipIdx.filter fun x => x.1.1 < x.1.2
  if L.piece b then some .piece else
  match open_ with
  | [] => if L.point b then some .point else none
  | [x] => (sweep L x.2 b budget).map fun l => balanced x.2 l.toArray
  | _ =>
    let x := open_.foldl (fun (m : (Int × Int) × Nat) x => if x.1.2 - x.1.1 < m.1.2 - m.1.1 then x else m) open_.head!
    if x.1.2 - x.1.1 > 300 then (findCut L b 3000).map (·.1) else do
      -- one end of the smallest leaf alone, or halves
      let mid := if x.1.1 == 0 then 0 else (x.1.1 + x.1.2) / 2
      let whole := b.set x.2 (mid + 1, x.1.2)
      let l ← cutFor L (b.set x.2 (x.1.1, mid)) budget
      let r ← if mid == 0 && mid + 1 < x.1.2 then
          let rest := open_.filter (·.2 != x.2)
          (match rest with
            | [y] => ((sweepWide L y.2 whole).map fun l => balanced y.2 l.toArray) <|>
                (do let m := (1 + x.1.2) / 2
                    pure (.split x.2 m (← halves x.2 (b.set x.2 (1, m))) (← halves x.2 (b.set x.2 (m + 1, x.1.2)))))
            | _ => halves x.2 whole)
        else cutFor L whole budget
      pure (.split x.2 mid l r)
where
  halves (i : Nat) (b : Box) : Option Cut :=
    if b.lo i == b.hi i then cutFor L b budget else
    if L.piece b then some .piece else do
      let m := (b.lo i + b.hi i) / 2
      pure (.split i m (← halves i (b.set i (b.lo i, m))) (← halves i (b.set i (m + 1, b.hi i))))
  /-- a sweep in which another leaf stays open -/
  sweepWide (L : Lemma) (i : Nat) (b : Box) : Option (List (Int × Cut)) := Id.run do
    let mut at_ := b.lo i
    let mut out : Array (Int × Cut) := #[]
    while at_ ≤ b.hi i do
      if out.size > 1000 then return none
      let ok (w : Int) := L.piece (b.set i (at_, at_ + w))
      if !ok 0 then return none
      let mut w : Int := 0
      let mut step : Int := 1
      while at_ + w + step ≤ b.hi i && ok (w + step) do w := w + step; step := 2 * step
      while step > 0 do
        if at_ + w + step ≤ b.hi i && ok (w + step) then w := w + step
        step := step / 2
      out := out.push (at_ + w, .piece); at_ := at_ + w + 1
    return some out.toList

/-! ## Templates -/

def Ts.list : Ts → List (Int × Nat × Int × Int)
  | .nil => []
  | .cons c k l h r => (c, k, l, h) :: r.list

def refOf (place : Nat → Path) (k : Nat) : Ref := ⟨place (k / 16384), k / 16384, k / 256 % 64, k / 2 % 128, k % 2 == 1⟩

structure Shape where
  leaves : Nat
  steps : List RStep
  deriving DecidableEq, Hashable

/-- A residue as a constant and the values of the rest at four points. -/
structure Print where
  c : Nat
  r : List Nat := [0, 0, 0, 0]
  deriving BEq, Hashable, Inhabited

def Print.mulAdd (q : Nat) (m : Int) (a b : Print) : Print :=
  let m := (m % q).toNat
  ⟨(m * a.c + b.c) % q, a.r.zipWith (fun x y => (m * x + y) % q) b.r⟩

def Print.fresh (q v : Nat) : Print :=
  let h (j : Nat) := ((hash (v, j)).toNat / 7 + (hash (j, v, 5)).toNat / 3) % (q - 1) + 1
  ⟨0, [h 1, h 2, h 3, h 4]⟩

def Print.mul (q : Nat) (a b : Print) : Print :=
  let f (x y : Nat) := ((x + a.c) * (y + b.c) + (q - a.c * b.c % q)) % q
  ⟨a.c * b.c % q, a.r.zipWith f b.r⟩

def invMod (a : Int) (q : Nat) : Int := Id.run do
  let mut (r, b, e) := ((1 : Nat), (a % q).toNat, q - 2)
  while e > 0 do
    if e % 2 == 1 then r := r * b % q
    b := b * b % q; e := e / 2
  return r

def Print.lead (a : Print) : Nat := (a.r.find? (· != 0)).getD 0
def Print.ray (q : Nat) (a : Print) : List Nat := let i := (invMod a.lead q).toNat; a.r.map (· * i % q)

structure Prints where
  vars : Array Print := #[]
  keys : HashMap Nat Print := {}
  lines : HashMap (List Nat) (List (Nat × Nat × List Nat)) := {}   -- by the ray of an argument: variable, function, arguments
  reds : HashSet Nat := {}
  least : HashSet Print := {}
  deriving Inhabited

def Prints.lin (p : Prints) (q : Nat) (a : Lin) : Print := a.terms.foldl (fun s t => Print.mulAdd q t.1 p.vars[t.2]! s) { c := (a.c % q).toNat }

def Prints.of (C : Claim) : Prints := Id.run do
  let mut p : Prints := { vars := (Array.range C.free).map (Print.fresh C.q) }
  for l in C.lines do
    let v := p.vars.size
    let x := match l with
      | .lin a .. => p.lin C.q a
      | .mul a b => .mul C.q p.vars[a]! p.vars[b]!
      | .red a => p.vars[a]!
      | _ => .fresh C.q v
    if let .red _ := l then p := { p with reds := p.reds.insert v, least := p.least.insert x }
    if let .fn g as := l then
      for a in as do
        let r := p.vars[a]!.ray C.q
        p := { p with lines := p.lines.insert r ((v, g, as) :: p.lines.getD r []) }
    p := { p with vars := p.vars.push x }
  for f in C.pre do
    match f with
    | .is f v => p := { p with keys := p.keys.insert (key f.word f.lo f.len f.signed) p.vars[v]! }
    | .cong f a => p := { p with keys := p.keys.insert (key f.word f.lo f.len f.signed) (p.lin C.q a) }
    | _ => pure ()
  return p

def Prints.val (p : Prints) (q : Nat) (v : Val) : Option Print := do
  let mut s : Print := { c := (v.c % q).toNat }
  for (c, k, _) in v.ts.list do
    if c % q != 0 then s := Print.mulAdd q c (← p.keys[k]?) s
  return if v.s == 0 then s else Print.mulAdd q (invMod (2 ^ v.s) q) s { c := 0 }

/-- Adds a finding. -/
def Prints.add (p : Prints) (q : Nat) (f : Found) : Prints :=
  let put (k : Nat) (x : Option Print) := match x with
    | some x => if p.keys.contains k then p else { p with keys := p.keys.insert k x }
    | none => p
  match f with
  | .val k v => put k (p.val q v)
  | .res k _ v => put k (p.val q v)
  | .mul k a b => put k (do pure (.mul q (← p.val q a) (← p.val q b)))
  | .fn k _ c d g args => put k do
    let xs ← args.mapM (p.val q ·.1)
    let (v, _) ← (p.lines.getD ((← xs.head?).ray q) []).find? fun l => l.2.1 == g && l.2.2.map (p.vars[·]!) == xs
    pure (Print.mulAdd q d p.vars[v]! { c := (c % q).toNat })
  | _ => p

structure Known where
  prints : Prints := {}
  lemmas : Array Lemma := #[]
  names : Array Nat := #[]                        -- the number of the small function
  byShape : HashMap Shape (List Nat) := {}
  failed : HashMap (Shape × List (Nat × List (Lin × Nat))) Box := {}
  forms : HashMap Nat (List (Ref × Val)) := {}    -- fields with a form of several terms, by the first key
  parts : HashMap Nat (List Nat) := {}            -- the anchors under a result
  grown : Bool := false
  deriving Inhabited

structure View where
  t : Slots
  place : Nat → Path
  nIn : Nat
  q : Nat
  meant : Nat → Bool

structure Tpl where
  vars : HashMap Nat (Bool × Nat) := {}           -- key ↦ leaf or step, number
  leaves : Array (Leaf × Int × Int) := #[]
  steps : Array (Nat × (Ref × Bool) × ((Nat → Nat) → RStep)) := #[]
  seen : List Nat := []

abbrev T := StateT Tpl Option

def twos (c : Int) : Nat := if c == 0 then 200 else Nat.log2 (c.natAbs ^^^ (c.natAbs - 1))

def How.hard : How → Bool
  | .none | .lin .. => false
  | _ => true

/-- The anchor is computed by a step that is not linear. -/
def hardKey (w : View) (k : Nat) : Bool :=
  match (w.place (k / 16384)).get (k / 16384) w.t with
  | .num _ _ _ _ d _ => d.hard
  | .bit .. => true
  | _ => false

mutual
partial def opd (w : View) (kn : Known) (group deep : Bool) (a : Val) : T ((Nat → Nat) → Opd) := do
  let mut ts := a.ts.list
  let mut c := a.c
  let mut out : List (Int × Nat) := []
  if group then
    for (_, k, _) in a.ts.list do
      for (r, v) in kn.forms.getD k [] do
        let f := v.ts.list
        let some (c0, _) := ts.find? (·.2.1 == k) | break
        let f0 := f.head!.1
        if f.all (fun x => ts.any fun y => y.2.1 == x.2.1 && y.1 * f0 == c0 * x.1) &&
            (c0 * 2 ^ v.s) % f0 == 0 && (c0 * v.c) % f0 == 0 then
          ts := ts.filter fun y => !f.any (·.2.1 == y.2.1)
          c := c - c0 * v.c / f0
          out := (c0 * 2 ^ v.s / f0, r.key) :: out
          unless (← get).vars.contains r.key do
            if ((← get).leaves.filter fun x => x.2.2 - x.2.1 > 16).size ≥ 3 then failure
            modify fun s => { s with vars := s.vars.insert r.key (true, s.leaves.size), leaves := s.leaves.push (.field r, v.lo, v.hi),
                                     seen := f.map (·.2.1) ++ s.seen }
  for (x, k, lo, hi) in ts.mergeSort (fun x y => x.1 ≤ y.1) do
    var w kn group deep k lo hi false
    out := (x, k) :: out
  let s := min a.s ((out.map (twos ·.1)).foldl min (twos c))
  return fun num => ⟨⟨c / 2 ^ s, (out.map fun x => (x.1 / 2 ^ s, num x.2)).mergeSort (fun x y => x.2 ≤ y.2)⟩, a.s - s⟩

partial def var (w : View) (kn : Known) (group deep : Bool) (k : Nat) (lo hi : Int) (root : Bool) : T Unit := do
  if (← get).vars.contains k then return
  let r := refOf w.place k
  let e := r.p.get r.id w.t
  let opens := match e with
    | .num _ _ _ _ (.lin v _) _ => kn.parts.contains k || v.ts.list.any fun x => hardKey w x.2.1 || kn.parts.contains x.2.1 || x.2.1 / 16384 < w.nIn
    | _ => kn.parts.contains k
  if !root && (r.id < w.nIn && w.meant k || w.meant k && !(deep && opens)) then
    if (← get).leaves.size ≥ 12 || hi - lo > 16 && ((← get).leaves.filter fun x => x.2.2 - x.2.1 > 16).size ≥ 3 then failure
    modify fun s => { s with vars := s.vars.insert k (true, s.leaves.size), leaves := s.leaves.push (.key k, lo, hi), seen := k :: s.seen }
    return
  if (← get).steps.size ≥ 40 || (← get).seen.contains k then failure
  modify fun s => { s with seen := k :: s.seen }
  let go := opd w kn group deep
  let x := e.slice r.lo r.len false
  let own := x.v.ts.list.any fun y => y.2.1 / 16384 == r.id && (y.2.1 / 256 % 64 == r.lo && y.2.1 / 2 % 128 ≥ min r.len x.top) && (y.2.1 == k || !w.meant y.2.1)
  let (byDef, st) : Bool × ((Nat → Nat) → RStep) ← do
    if !own && r.len ≤ x.k then
      let a ← go x.v; pure (false, fun (n : Nat → Nat) => (⟨.lin (a n), r.len, r.sg⟩ : RStep))
    else if !own && x.top ≤ x.k && x.top < r.len && 0 < x.top then
      let a ← go x.v; pure (false, fun n => ⟨.lin (a n), x.top, false⟩)
    else match e with
      | .bit _ imm ea eb ec =>
        let (x, y, z) := (ea.slice r.lo r.len false, eb.slice r.lo r.len false, ec.slice r.lo r.len false)
        let fix (s : Sl) := r.len ≤ s.k
        unless fix x && fix y && fix z do failure
        let a ← go x.v; let b ← go y.v; let c ← go z.v
        pure (false, fun n => ⟨.bit imm r.len (a n) (b n) (c n), r.len, r.sg⟩)
      | .num _ _ _ _ d _ =>
        if r.lo != 0 then
          let y := e.slice 0 (r.lo + r.len) false
          unless r.lo + r.len ≤ y.k do failure
          let a ← go y.v
          pure (false, fun n => ⟨.div (a n) (2 ^ r.lo), r.len, r.sg⟩)
        else
        let mk (f : (Nat → Nat) → ROp) : Bool × ((Nat → Nat) → RStep) := (true, fun n => ⟨f n, r.len, r.sg⟩)
        match d with
        | .lin v j => unless r.len ≤ j do failure
                      let a ← go v; pure (mk fun n => .lin (a n))
        | .lt u v => let a ← go u; let b ← go v; pure (mk fun n => .lt (a n) (b n))
        | .eqz u => let a ← go u; pure (mk fun n => .eqz (a n))
        | .mux c u v j => unless r.len ≤ j do failure
                          let c ← go c; let a ← go u; let b ← go v; pure (mk fun n => .ite (c n) (a n) (b n))
        | .mul u v j => unless r.len ≤ j do failure
                        let a ← go u; let b ← go v; pure (mk fun n => .mul (a n) (b n))
        | .pick u t => let a ← go u; pure (mk fun n => .pick (a n) t)
        | .shr u v => let a ← go u; let b ← go v; pure (mk fun n => .shr (a n) (b n))
        | .none => failure
      | _ => failure
  modify fun s => { s with vars := s.vars.insert k (false, s.steps.size), steps := s.steps.push (k, (r, byDef), st) }
end

structure Found' where
  shape : Shape
  box : Box
  leaves : List Leaf
  refs : List (Ref × Bool)
  parts : List Nat

def template (w : View) (kn : Known) (group deep : Bool) (k : Nat) : Option Found' := do
  let (_, s) ← (var w kn group deep k 0 0 true).run {}
  let n := s.leaves.size
  let num (k : Nat) := match s.vars[k]! with | (true, i) => i | (false, j) => n + j
  pure ⟨⟨n, s.steps.toList.map (·.2.2 num)⟩, s.leaves.toList.map (·.2), s.leaves.toList.map (·.1), s.steps.toList.map (·.2.1), s.seen⟩

def samples (b : Box) (n : Nat) : List (List Int) :=
  (List.range n).map fun j => b.zipIdx.map fun (x, i) =>
    let span := x.2 - x.1 + 1
    if j == 0 then x.1 else if j == 1 then x.2 else
    let h := ((j * 2654435761 + i * 40503 + 17) * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    x.1 + ((h * (h / 2 ^ 29 + 1) / 2 ^ 11 : Nat) : Int) % span

def envOf (x : List Int) : Nat → Int := fun i => x.getD i 0

def RStep.hard (s : RStep) : Bool := match s.op with | .lin _ => false | _ => true

def plainArg (i : Nat) : Lin × Nat := (⟨0, [(1, i)]⟩, 0)

/-- The range on which a flag of one leaf has the value that it has at `x`. -/
def rangeAround (res : Int → Int) (lo hi x : Int) : Int × Int := Id.run do
  let edge (stop : Int) : Int := Id.run do
    if res stop == res x then return stop
    let mut (a, b) := (x, stop)
    while (a - b).natAbs > 1 do
      let m := (a + b) / 2
      if res m == res x then a := m else b := m
    return a
  return (edge lo, edge hi)

def testsFor (sh : Shape) (b : Box) : List (Target × Nat × Nat) :=
  match b with
  | [(lo, hi)] =>
    let res (x : Int) := rrun sh.steps 1 (envOf [x]) 0
    let pts := ([0, (lo + hi) / 2] ++ (samples b 24).map (·.head!)).filter fun x => lo ≤ x && x ≤ hi
    -- the ends lie outside, if they agree
    let inner := if res lo == res hi then pts.filter (res · != res lo) else [0, lo, hi].filter fun x => lo ≤ x && x ≤ hi
    (inner.take 1).map fun x =>
      let r := rangeAround res lo hi x
      (if res x == 0 then .fn 0 1 (outside r.1 r.2) [plainArg 0] else .fn 1 (-1) (outside r.1 r.2) [plainArg 0], 0, 0)
  | _ => []

def testOf : Target → Option (Int × Int)
  | .fn _ _ [.lt _ ⟨lo, []⟩, .lt ⟨hi, []⟩ _, .lin a] [_] => if a == ⟨0, [(1, 1), (1, 2)]⟩ then some (lo, hi) else none
  | _ => none

abbrev Calls := List (Nat × List (Lin × Nat))

/-- The small functions of the claim whose arguments are leaves, up to a factor and a constant. -/
def callsFor (C : Claim) (p : Prints) (leaves : List (Option Print)) : Calls := Id.run do
  let q := C.q
  let centre (x : Int) := let x := x % q; if 2 * x > q then x - q else x
  let some first := leaves.findSome? id | return (C.small.zipIdx.filterMap fun (_, j) =>
    C.lines.findSome? fun | .fn g a => if g == j && a.length == leaves.length then some (j, (List.range a.length).map plainArg) else none | _ => none)
  let mut out : Calls := []
  for (_, g, as) in p.lines.getD (first.ray q) [] do
    if as.length != leaves.length then continue
    let mut ways : List (List (Lin × Nat)) := [[]]
    let spare := leaves.zipIdx.filter (·.1.isNone)
    for a in as.reverse do
      let u := p.vars[a]!
      let opts : List (Lin × Nat) := match leaves.zipIdx.find? fun x => x.1.any (·.ray q == u.ray q) with
        | some (some x, i) =>
          let s := centre (u.lead * invMod x.lead q)
          let o := centre (u.c - s * x.c)
          if s.natAbs > 4096 then [] else
          if p.reds.contains a then [(⟨o, [(s, i)]⟩, q)] else [(⟨o, [(s, i)]⟩, 0)]
        | _ => spare.flatMap fun x => [plainArg x.2, (⟨1, [(-1, x.2)]⟩, 0)]
      ways := opts.flatMap fun x => ways.map (x :: ·)
    out := out ++ ways.map (g, ·)
  return out.eraseDups

/-- Targets that agree with the steps at sample points. -/
def targetsFor (C : Claim) (calls : Calls) (least : Bool) (sh : Shape) (b : Box) : List (Target × Nat × Nat) := Id.run do
  let pts := samples b 48
  let res (x : List Int) := rrun sh.steps sh.leaves (envOf x) 0
  let rs := pts.map res
  if rs.all (· == rs.head!) then return []
  let mut out := []
  for m in [0, C.q] do
    let eq (a b : Int) := (a - b) % m == 0
    if m == 0 && sh.steps.any (·.hard) then
      let base := b.map (·.1)
      let cs := b.zipIdx.filterMap fun (x, i) => if x.1 == x.2 then none else some (res (base.set i (x.1 + 1)) - res base, i)
      let a : Lin := ⟨res base - sumTerms (envOf base) cs, cs.filter (·.1 != 0)⟩
      if (pts.zip rs).all fun y => eq y.2 (a.eval (envOf y.1)) then out := (Target.lin a, m, 0) :: out
    for (j, args) in calls do
        let g := C.small.getD j []
        let val (x : List Int) := rrun (g.map RStep.of) args.length (argsOf 0 (argVal (envOf x)) args 0) 0
        let g0 := val pts.head!
        let some (x, r) := (pts.zip rs).find? fun y => !eq (val y.1) g0 | continue
        let d := if m == 0 then (r - rs.head!) / (val x - g0) else
          let d := (r - rs.head!) * invMod (val x - g0) m % m; if 2 * d > m then d - m else d
        let c := if m == 0 then rs.head! - d * g0 else (rs.head! - d * g0) % m
        if d != 0 && (pts.zip rs).all fun y => eq y.2 (c + d * val y.1) then out := (Target.fn c d g args, m, j) :: out
    if m != 0 && (sh.steps.any (·.hard) || (least || b.length == 1 && b.head!.1 < 0) && rs.all fun r => 0 ≤ r && r < m) then
      let base := b.map (·.1)
      let cs := b.zipIdx.filterMap fun (x, i) => if x.1 == x.2 then none else some (res (base.set i (x.1 + 1)) - res base, i)
      let a : Lin := ⟨res base - sumTerms (envOf base) cs, cs.filter (·.1 != 0)⟩
      if (pts.zip rs).all fun y => eq y.2 (a.eval (envOf y.1)) then out := (Target.lin a, m, 0) :: out
  return out.reverse

/-- The range of the result, from the pieces. -/
partial def rangeOn (L : Lemma) : Cut → Box → Int × Int
  | .piece, b => match arun L.steps L.box.length L.box.length (leaves b 0) (.const 0) with | some r => (r.lo, r.hi) | none => (L.lo, L.hi)
  | .point, b => let r := L.result (corner b 0); (r, r)
  | .split i x l r, b =>
    let (u, v) := (rangeOn L l (b.set i (b.lo i, x)), rangeOn L r (b.set i (x + 1, b.hi i))); (min u.1 v.1, max u.2 v.2)
  | .each i r, b => (List.range (b.hi i + 1 - b.lo i).toNat).foldl (fun m (j : Nat) =>
      let u := rangeOn L r (b.set i (b.lo i + j, b.lo i + j)); (min m.1 u.1, max m.2 u.2)) (2 ^ 70, -2 ^ 70)

def settleLemma (sh : Shape) (b : Box) (t : Target) (m : Nat) : Option Lemma := do
  let L : Lemma := ⟨b, sh.steps, t, m, -2 ^ 70, 2 ^ 70⟩
  let plain := t matches .lin _ && !sh.steps.any (·.hard)
  let L := if plain then { L with lo := 0, hi := m - 1 } else L
  let c ← cutFor L b (if plain then 300 else if b.any fun x => x.2 - x.1 > 2 ^ 17 then 3000 else 70000)
  let r := rangeOn L c b
  if plain && (r.1 < 0 || r.2 ≥ m) then failure
  pure { L with lo := r.1, hi := r.2 }

def inside (a b : Box) : Bool := (a.zip b).all fun (x, y) => y.1 ≤ x.1 && x.2 ≤ y.2
def hull (a b : Box) : Box := (a.zip b).map fun (x, y) => (min x.1 y.1, max x.2 y.2)

/-- Adds a lemma of a library, with the numbers that its functions have in this claim. -/
def Known.learn (kn : Known) (C : Claim) (L : Lemma) : Known :=
  let j := match L.target with | .fn _ _ g _ => C.small.idxOf? g <|> (testOf L.target).map (fun _ => 1000) | _ => some 0
  match j with
  | none => kn
  | some j =>
    let sh : Shape := ⟨L.box.length, L.steps⟩
    { kn with lemmas := kn.lemmas.push L, names := kn.names.push j, byShape := kn.byShape.insert sh (kn.byShape.getD sh [] ++ [kn.lemmas.size]) }

def lemmaFor (C : Claim) (kn : Known) (f : Found') (calls : Calls) (test least : Bool) : Known × Option Nat := Id.run do
  let old := (kn.byShape.getD f.shape []).filter fun j => match kn.lemmas[j]!.target with
    | .fn _ _ _ args => if kn.names[j]! == 1000 then test else calls.contains (kn.names[j]!, args)
    | _ => true
  if let some j := old.find? fun j => inside f.box kn.lemmas[j]!.box then return (kn, some j)
  if let some b := kn.failed[(f.shape, calls)]? then if inside b f.box then return (kn, none)
  for j in old do
    let L := kn.lemmas[j]!
    unless (samples (hull f.box L.box) 64).all (fun x => L.point (x.map fun v => (v, v)) || { L with lo := -2 ^ 70, hi := 2 ^ 70 }.point (x.map fun v => (v, v))) do continue
    if let some L' := settleLemma f.shape (hull f.box L.box) L.target L.m then
      return ({ kn with lemmas := kn.lemmas.set! j L', grown := true }, some j)
  for (t, m, _) in targetsFor C calls least f.shape f.box ++ if test then testsFor f.shape f.box else [] do
    if let some L := settleLemma f.shape f.box t m then return (kn.learn C L, some kn.lemmas.size)
  return ({ kn with failed := kn.failed.insert (f.shape, calls) f.box }, none)

/-- A lemma that explains the anchor `k`. -/
def explainKey (C : Claim) (w : View) (kn : Known) (k : Nat) (replace test : Bool) : Known × Option Ext := Id.run do
  let mut kn := kn
  let mut tried : List (Shape × Box) := []
  for (group, deep) in [(true, false), (false, false), (true, true), (false, true)] do
    let some f := template w kn group deep k | continue
    if f.shape.leaves == 0 || tried.contains (f.shape, f.box) then continue
    tried := (f.shape, f.box) :: tried
    let calls := if C.small.isEmpty then [] else callsFor C kn.prints (f.leaves.map fun
      | .key k => kn.prints.keys[k]?
      | .field r => kn.prints.val C.q (r.val w.t))
    let (kn', j) := lemmaFor C kn f calls test (kn.prints.keys[k]?.any kn.prints.least.contains)
    kn := kn'
    if let some j := j then
      if kn.names[j]! == 1000 then
        let some r := testOf kn.lemmas[j]!.target | continue
        return (kn, some (.test j f.leaves f.refs r.1 r.2))
      return ({ kn with parts := kn.parts.insert k f.parts }, some (.apply j kn.names[j]! f.leaves f.refs replace))
  return (kn, none)

def View.means (w : View) (v : Val) : Bool := v.ts.list.all fun t => t.1 % w.q == 0 || w.meant t.2.1

/-- Records the form of a new node, for use as a leaf. -/
def Known.note (kn : Known) (w : View) (id : Nat) : Known := Id.run do
  let e := (w.place id).get id w.t
  let s := e.slice 0 64 false
  let l := s.v.ts.list
  if l.length < 2 || l.length > 80 || !w.means s.v then return kn
  let len := min s.k 64
  let j := if s.v.s == 0 then (l.map (twos ·.1)).foldl min (twos s.v.c) else 0
  for sg in [false, true] do
    if j < len then
      let r : Ref := ⟨w.place id, id, j, len - j, sg⟩
      let v := r.val w.t
      if v.ts.list.map (·.2.1) == l.map (·.2.1) then
        let k := l.head!.2.1
        let old := kn.forms.getD k []
        if old.any (fun o => o.2.ts.list.map (fun x => (x.1 * l.head!.1, x.2.1)) == l.map fun x => (x.1 * o.2.ts.list.head!.1, x.2.1)) then return kn
        return { kn with forms := kn.forms.insert k (((r, v) :: old).mergeSort fun a b => a.2.ts.list.length ≥ b.2.ts.list.length) }
  return kn

/-- The fields of a new node that a lemma may explain. -/
def candidates (w : View) (kn : Known) (id used : Nat) : List Nat :=
  match (w.place id).get id w.t with
  | .bit .. | .cst _ | .nil | .inp .. => []
  | e =>
    let s := e.slice 0 64 false
    let len := min (min s.k 64) s.top
    let l := s.v.ts.list
    let (k, other) := (key id 0 len (s.v.lo < 0 && len > 1), key id 0 len (s.v.lo ≥ 0))
    if len == 0 || l.isEmpty then [] else
    -- a bitwise operation on masks gives a mask
    if len ≥ 8 && (match l with | [(1, k', _)] => !w.meant k' && ((w.place (k' / 16384)).get (k' / 16384) w.t matches .bit ..) | _ => false) then
      [key id 0 len true, key id 0 len false] else
    match e, l with
    | .num i _ _ _ d _, [(1, k', lo, hi)] =>
      if i != id || k' / 16384 != id then [] else
      if !w.meant k' then (if d.hard then k' :: (if used < len then [key id 0 used true, key id 0 used false] else []) else []) else
      -- a residue that may turn out to be the least one
      match d with
      | .lin v _ => if v.ts.list.any (fun x => !w.meant x.2.1 && hardKey w x.2.1) then [key id 0 len false, k'].eraseDups else if (lo < 0 || hi ≥ w.q) && (-4 * lo < w.q && 4 * hi < 5 * w.q && 4 * hi > 3 * w.q || v.s > 0 && v.ts.list.any (·.1 == 2 ^ v.s - w.q)) &&
          v.ts.list.any (!w.meant ·.2.1) then [k'] else []
      | _ => []
    | _, _ =>
      if !w.means s.v then (if s.v.fitsU len || s.v.fitsS len then k :: (if used < len && used % 8 != 0 then [key id 0 used false] else []) else
        ([key id 0 len false, other] ++ if used < len then [key id 0 used false] else []).eraseDups) else
      if l.any fun x => !w.meant x.2.1 && hardKey w x.2.1 then [key id 0 len false, key id 0 len true] else
      if used < len && used % 8 != 0 && l.length ≤ 2 && !s.v.fitsU used && !s.v.isMask then [key id 0 used false] else
      if l.any fun x => (kn.parts.getD x.2.1 []).any fun p => p != x.2.1 && l.any (·.2.1 == p) then [k] else []

/-- How many low bits of each node are read. -/
def widths (f : Fn) (live : Array Bool) : HashMap Nat Nat := Id.run do
  let mut m : HashMap Nat Nat := {}
  let use (m : HashMap Nat Nat) (a : Atom) (w : Nat) := match a with | .n i => m.insert i (max w (m.getD i 0)) | _ => m
  for a in f.outs do m := use m a 64
  let mut i := f.nIn
  for s in f.body do
    i := i + s.width
    if s.width == 1 && !live[i - 1]! then continue
    match s with
    | .cat l => for x in l do m := use m x.src (x.lo + x.len)
    | .op (.sext w) a .. => m := use m a w
    | s => for a in s.atoms do m := use m a 64
  return m

/-- Comparisons and selections that only feed other selections, or of which only one high bit is read. -/
def inner (f : Fn) (live : Array Bool) : HashSet Nat := Id.run do
  let mut other : HashSet Nat := {}
  let mut cand := #[]
  let mut i := f.nIn
  for a in f.outs do if let .n j := a then other := other.insert j
  for s in f.body do
    i := i + s.width
    if s.width == 1 && !live[i - 1]! then continue
    match s with
    | .op .mux .. => cand := cand.push (i - 1)
    | .cat l => for x in l do if let .n j := x.src then if x.lo == 0 || x.len > 1 then other := other.insert j
    | s =>
      if s matches .op .ltu .. | .op .lts .. then cand := cand.push (i - 1)
      for a in s.atoms do if let .n j := a then other := other.insert j
  return cand.foldl (fun m j => if other.contains j then m else m.insert j) {}

/-! ## Verdicts: results that say whether values are zero or in range -/

/-- The nodes under a verdict, each with the bound that is tracked through maxima. -/
def verdictNodes (C : Claim) (f : Fn) (scalar := false) : HashMap Nat Nat := Id.run do
  let mut m : HashMap Nat Nat := {}
  let any := C.lines.any fun | .any _ => true | _ => false
  for p in C.post do
    match p with
    | .zero x _ | .within x _ => if let some (.n i) := f.outs[x.word]? then m := m.insert i 0
    | _ => pure ()
  let mut i := f.nIn + (f.body.map (·.width)).sum
  for s in f.body.reverse do
    i := i - s.width
    if any then
      match s with
      | .op .eqz .. | .op .mux .. | .op (.borrow _) .. => unless m.contains i do m := m.insert i 0
      | .op .sub (.c 0) .. => if scalar && !m.contains i then m := m.insert i 0
      | _ => pure ()
    let some t := m[i]? | continue
    let (as, t) : List Atom × Nat := match s with
      | .cat l => (l.map (·.src), t)
      | .op .ltu (.c v) b _ | .op .lts (.c v) b _ => ([b], v.toNat)
      | .op .ltu a (.c v) _ | .op .lts a (.c v) _ => ([a], v.toNat - 1)
      | .op .sub (.c 0) b _ | .op (.borrow _) (.c 0) b (.c 0) | .op .sbb (.c 0) (.c 0) b => ([b], 0)
      | .op .mux a (.c _) (.c _) => ([a], 0)
      | .op .mux _ b c => ([b, c], t)
      | .op (.sext _) a .. => ([a], t)
      | .op .eqz a .. => ([a], 0)
      | .op .or a b _ | .op .and a b _ | .op .xor a b _ => ([a, b], t)
      | .op (.tern _) a b c => ([a, b, c], t)
      | _ => ([], t)
    for a in as do if let .n j := a then if m.getD j 0 == 0 then m := m.insert j t
  return m

def Zero.conds : Zero → List Cond
  | .none => []
  | .le _ cs | .two _ cs => cs

/-- The argument of `zeroOf` for a node under a verdict, if it combines several conditions. -/
def trackOf (o : Op) (ea eb ec : Ent) (t : Nat) : Option Nat :=
  let own (e : Ent) := match e with | .num _ _ _ _ _ z => z.conds | _ => []
  (if o == .sub || o == .ltu then [0, 1] else [t]).find? fun t =>
    let cs := (zeroOf o ea eb ec t).conds
    let under := if o == .sub then own eb else if o == .ltu then own ea ++ own eb else if o == .sbb then own ec else []
    if under.isEmpty then cs.length ≥ (if o == .eqz then 16 else 2) else cs == under

end PQ.Lanes
