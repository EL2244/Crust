import Proof.Sample.Check
import Isa.Sym.Infer
/-! # The search for certificates (not trusted) -/
namespace PQ.Sample.Find
open Isa Isa.Core X86 Sym Std

/-! ### Ways -/

/-- The registers that are read before they are written, for each instruction. -/
def live (g : Shape) (p : Program) (from_ : Nat) : HashMap Nat (HashSet Nat) := Id.run do
  let code := p.code.toArray
  let target (e : E) : List Nat := match e with | .sym (.code j) => [j] | _ => []
  let info (i : Nat) : List Nat × List Nat × List Nat :=
    match code[i]?.bind sem with
    | none => ([], [], [])
    | some μ =>
      let (nx, more) := match μ.next with
        | .fall => ([i + 1], [])
        | .jump t => (target t, if (target t).isEmpty then [g.sig.value, g.sig.sp] else [])
        | .branch _ t => ((i + 1) :: target t, [])
      (readsMicro μ ++ more, μ.sets.map (·.1) ++ μ.undef, nx)
  let mut seen : HashMap Nat (List Nat × List Nat × List Nat) := {}
  let mut todo := [from_]
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail
    if seen.contains i then continue
    let x := info i
    seen := seen.insert i x
    todo := x.2.2 ++ todo
  let order := (seen.keys.toArray.qsort (· > ·))
  let mut L : HashMap Nat (HashSet Nat) := {}
  let mut changed := true
  while changed do
    changed := false
    for i in order do
      let (rd, wr, nx) := seen[i]!
      let mut s : HashSet Nat := {}
      for j in nx do for l in (L.getD j {}) do if !wr.contains l then s := s.insert l
      for l in rd do s := s.insert l
      if s.size != (L.getD i {}).size then L := L.insert i s; changed := true
  return L

/-! ### The graph of nodes -/

structure Graph where
  w : Way
  owner : HashMap Nat Nat      -- the first node of the statement
  users : HashMap Nat (List Nat)

def argsOf (s : Stmt) : List Nat := s.atoms.filterMap fun | .n i => some i | _ => none

def Graph.stmt (G : Graph) (i : Nat) : Option Stmt := G.w.x.defs.get (G.owner.getD i i)

def mkGraph (w : Way) : Graph := Id.run do
  let mut owner : HashMap Nat Nat := {}
  let mut users : HashMap Nat (List Nat) := {}
  for i in w.ids do
    let some s := w.x.defs.get i | continue
    for k in [0:s.width] do owner := owner.insert (i + k) i
    for a in argsOf s do
      let a := owner.getD a a
      users := users.insert a (i :: users.getD a [])
  return ⟨w, owner, users⟩

def sorted (s : HashSet Nat) : List Nat := (s.toArray.qsort (· < ·)).toList

/-- The statements under the nodes, not below those with `stop` (which are left out). -/
partial def Graph.under (G : Graph) (roots : List Nat) (stop : Nat → Bool := fun _ => false) : HashSet Nat := Id.run do
  let mut seen : HashSet Nat := {}
  let mut todo := roots
  while !todo.isEmpty do
    let i := G.owner.getD todo.head! todo.head!
    todo := todo.tail
    if seen.contains i || stop i then continue
    let some s := G.stmt i | continue
    seen := seen.insert i
    todo := argsOf s ++ todo
  return seen

partial def Graph.over (G : Graph) (roots : List Nat) : HashSet Nat := Id.run do
  let mut seen : HashSet Nat := {}
  let mut todo := roots.flatMap (G.users.getD · [])
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail
    if seen.contains i then continue
    seen := seen.insert i
    todo := G.users.getD i [] ++ todo
  return seen

def atomNodes (l : List Atom) : List Nat := l.filterMap fun | .n i => some i | _ => none
def isWordLoad (G : Graph) (i : Nat) : Bool := match G.stmt i with | some (.app f ..) => f < 256 | _ => false

/-! ### The state of the search on one way -/

structure S where
  K : Know
  acts : Array Act := #[]
  defs : Array Def := #[]
  shown : Array (Nat × Nat × Bool) := #[]
  loadsDone : List Nat := []
  groupsDone : Nat := 0          -- stores (from the oldest) that have been examined for groups
  kinds : Array Bool := #[]      -- for these: a group of candidates, or a store of unused data
  eager : Bool := false

def S.way (s : S) (G : Graph) : Way := { G.w with leaf := { G.w.leaf with defs := s.defs.toList, shown := s.shown.toList } }

def S.run (s : S) (G : Graph) (a : Act) : Option S := (act (s.way G) s.K a).map fun K => { s with K, acts := s.acts.push a }

def trim (f : Form) : Form := (f.reverse.dropWhile (· == 0)).reverse
def red (f : Form) : Form := trim (f.map (Int.bmod · (2 ^ 64)))

def hintsFor (K : Know) (l : List Slice) : List (Form × Form) := Id.run do
  let mut at_ := 0
  let mut r := #[]
  for s in l do
    if let .n i := s.src then
      if s.lo == 0 && 64 ≤ at_ + s.len then break
      let f := red ((K.forms.get i).getD [])
      let split (md : Int → Nat → Int) : Form × Form :=
        let L : Form := f.map fun (c : Int) => c % ((2 ^ s.lo : Nat) : Int)
        (trim L, trim ((f.zip L).map fun (c, x) => md ((c - x) / ((2 ^ s.lo : Nat) : Int)) (2 ^ s.len)))
      let a := split Int.bmod
      r := r.push (if K.within a.2 0 (2 ^ s.len - 1) then a else split fun c n => c % n)
    at_ := at_ + s.len
  return r.toList

def gcdOf (f : Form) : Nat := f.foldl (fun g c => Nat.gcd g c.natAbs) 0

mutual
/-- Gives the node a form, if that is possible now. -/
partial def ensure (G : Graph) (s : S) (i : Nat) : Option S := do
  if (s.K.forms.get i).isSome then return s
  let st ← G.w.x.defs.get i
  match st with
  | .op .add .. | .op .sub .. | .op .mul _ (.c _) _ | .cat _ =>
    let s ← (argsOf st).foldlM (ensure G) s
    s.run G (.lin i (match st with | .cat l => hintsFor s.K l | _ => []))
  | .op .mux (.n c) x y =>
    let s ← (atomNodes [x, y]).foldlM (ensure G) s
    let (s, front, cone) := frontier G s c
    let (X, Y) := (← s.K.form x, ← s.K.form y)
    for f in front do
      let some (D0, _) := (G.w.x.defs.get f).bind (compareOf s.K) | continue
      for D in [D0, fmul (-1) D0] do
        for c in s.K.pos do
          let delta := ratio D c
          let e := trim (fsub D (fmul delta c))
          if delta ≤ 0 || e.length > 1 then continue
          let top := -(e.headD 0) / delta
          for (U, V) in [(X, Y), (Y, X)] do
            let a := ratio (red (fsub U V)) c
            let v := 7 + s.defs.size
            let s' := { s with defs := s.defs.push (.clamp c top) }
            if let some r := s'.run G (.clamp i D front cone c (red (fsub U (fmul a c))) a delta top v) then return r
    none
  | .app 8 .. =>
    let j ← G.w.R.loads.findIdx? (·.first == i)
    let s ← (argsOf st).foldlM (ensure G) s
    let s ← s.run G (.back j)
    return { s with loadsDone := j :: s.loadsDone }
  | _ => none

/-- The comparisons of linear nodes under a condition, and the nodes between. -/
partial def frontier (G : Graph) (s : S) (c : Nat) : S × List Nat × List Nat := Id.run do
  let mut s := s
  let mut front : HashSet Nat := {}
  let mut cone : HashSet Nat := {}
  let mut todo := [c]
  while !todo.isEmpty do
    let i := G.owner.getD todo.head! todo.head!
    todo := todo.tail
    if front.contains i || cone.contains i then continue
    let some st := G.stmt i | continue
    if st.isFlag then
      if let some s' := (argsOf st).foldlM (ensure G) s then
        if (compareOf s'.K st).isSome then
          s := s'; front := front.insert i; continue
    if let .app .. := st then continue
    cone := cone.insert i
    todo := argsOf st ++ todo
  let up := G.over front.toList
  return (s, sorted front, (sorted cone).filter up.contains)
end

def ensureAtom (G : Graph) (s : S) : Atom → Option S
  | .n i => ensure G s i
  | _ => some s

def ensureSV (G : Graph) (s : S) : SV → Option (S × List (Form × Form) × Form)
  | .c v => some (s, [], cst v.toInt)
  | .n i => (ensure G s i).bind fun s => (s.K.forms.get i).map ((s, [], ·))
  | .cat l => do
    let s ← (atomNodes (l.map (·.src))).foldlM (ensure G) s
    let h := hintsFor s.K l
    return (s, h, ← catForm s.K 0 l h)
  | _ => none

/-- One narrowing of a range by an assumption. -/
def refineOnce (G : Graph) (s : S) : Option S := Id.run do
  for j in [0:G.w.R.asm.length] do
    let some (.n c, b) := (s.way G).asm s.K j | continue
    let (s1, front, cone) := frontier G s c
    for f in front do
      let some (D, _) := (G.w.x.defs.get f).bind (compareOf s1.K) | continue
      let some r := s1.K.range D | continue
      let ok (u : Int) := !refutes (evalAll G.w.x cone (frontVals G.w s1.K D u front)) (.n c, b)
      let (lt, eq, gt) := (ok (-1), ok 0, ok 1)
      let r' := narrow r lt eq gt
      let c0 := D.headD 0
      let body := trim (0 :: D.tail)
      if body.isEmpty then
        if r'.2 < r'.1 then
          if let some x := s1.run G (.refine j D front cone lt eq gt [1] 1 (c0 - 1) (r'.1 - c0 + 1, r'.2 - c0 + 1)) then return some x
        continue
      let a : Int := (if body.getLast! < 0 then -1 else 1) * gcdOf body
      let v := body.map (· / a)
      let up (x y : Int) := -((-x).fdiv y)
      let sp : Span := if 0 < a then (up (r'.1 - c0) a, (r'.2 - c0).fdiv a) else (up (c0 - r'.2) (-a), (c0 - r'.1).fdiv (-a))
      let some old := s1.K.range v | continue
      if old.1 < sp.1 || sp.2 < old.2 then
        if let some x := s1.run G (.refine j D front cone lt eq gt v a c0 sp) then return some x
  return none

def deadFact (s : S) : Option Form := (s.K.facts.find? fun e => (s.K.range e.1).any fun r => r.2 < r.1).map (·.1)

/-! ### Candidates and verdicts -/

structure Verdicts where
  base : Vals                                 -- all nodes that depend on loads only, evaluated
  flags : HashMap Nat (List (Flag × Why))     -- by candidate

def verdicts (G : Graph) (s : S) : Verdicts := Id.run do
  let w := s.way G
  let base := evalAll w.x w.ids .nil
  let mut hull : HashMap Nat (Nat × Nat) := {}
  let mut flags : HashMap Nat (List (Flag × Why)) := {}
  let join (a b : Option (Nat × Nat)) : Option (Nat × Nat) := match a, b with
    | some x, some y => some (min x.1 y.1, max x.2 y.2) | none, b => b | a, none => a
  for i in w.ids do
    let some st := w.x.defs.get i | continue
    let mut h : Option (Nat × Nat) := none
    for a in st.atoms do
      for sl in look base a do
        if let .n k := sl.src then
          h := join h (match s.K.src.get k with
            | some (o, _) => some (o + sl.lo, o + sl.lo + sl.len)
            | none => if isWordLoad G k then some (0, 1000000) else hull[G.owner.getD k k]?)
    if let some x := h then hull := hull.insert i x
    let some (lo, hi) := h | continue
    match w.g.rule, st with
    | .below q, .op o .. =>
      if hi - lo > w.g.bits || lo % w.g.stride != 0 then continue
      let t := lo / w.g.stride
      let bits := if o.isLazy then [0] else (List.range 64).filter (w.g.bits ≤ ·)
      for b in bits do for neg in [false, true] do
        let f : Flag := ⟨i, b, neg⟩
        if let some a := threshold w.g.bits q f st then
          if isCand w s.K t (look base a) then
            let cone := sorted (G.under (atomNodes [a]) (isWordLoad G))
            flags := flags.insert t (flags.getD t [] ++ [(f, .compare cone)])
    | .table _, _ =>
      if !st.isFlag || hi - lo > 8 then continue
      let cone := G.under [i] (isWordLoad G)
      for t in [lo / w.g.stride : (hi + w.g.stride - 1) / w.g.stride] do
        let (lo, hi) := (min lo (w.g.stride * t), max hi (w.g.stride * t + w.g.bits))
        let nodes := (cone.toList.flatMap fun c => ((G.stmt c).map argsOf).getD []).eraseDups.filter fun k =>
          (s.K.src.get k).any fun (o, n) => o ≤ lo && hi ≤ o + n
        for neg in [false, true] do
          let w0 := { w with g := { w.g with entry := 0, rule := match w.g.rule with | .table l => .table (l.map (·.map fun _ => 0)) | r => r } }
          if allBelow (tryOne w0 s.K t ⟨⟨i, 0, neg⟩, [], default⟩ nodes lo (hi - lo) (sorted cone)) (2 ^ (hi - lo)) then
            flags := flags.insert t (flags.getD t [] ++ [(⟨i, 0, neg⟩, .tryAll nodes lo (hi - lo) (sorted cone))])
    | _, _ => pure ()
  return ⟨base, flags⟩

/-- Extends the exhaustive test of a verdict to the nodes that compute the value from the bits of the candidate. -/
def withValue (G : Graph) (s : S) (why : Why) (val : List Slice) : Why :=
  match why with
  | .tryAll nodes lo len cone =>
    let more := G.under (atomNodes (val.map (·.src))) (isWordLoad G)
    let all := cone.foldl (·.insert ·) more
    let roots := atomNodes (val.map (·.src)) ++ (all.toList.flatMap fun c => ((G.stmt c).map argsOf).getD [])
    let nodes := (nodes ++ roots).eraseDups.filter fun k => (s.K.src.get k).any fun (o, n) => o ≤ lo && lo + len ≤ o + n
    .tryAll nodes lo len (sorted all)
  | w => w

/-- Nodes that linear nodes depend on and that are not linear. -/
def leavesOfLinear (G : Graph) : HashSet Nat := Id.run do
  let R := G.w.R
  let regs := (List.range Loc.count).flatMap fun l => if l < 20 || l % 8 == 7 then ((R.regs.get l).map svAtoms).getD [] else []
  let mut todo := atomNodes (R.stores.map (·.addr) ++ R.asm.map (·.1)) ++ regs
  let mut seen : HashSet Nat := {}
  let mut res : HashSet Nat := {}
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail
    if seen.contains i then continue
    seen := seen.insert i
    match G.w.x.defs.get i with
    | some st@(.op o ..) =>
      if o == .popcnt then res := res.insert i else
      if o == .mux then res := res.insert i
      todo := argsOf st ++ todo
    | some st@(.cat _) => todo := argsOf st ++ todo
    | _ => res := res.insert i
  return res

def forceGroup (s : S) (G : Graph) (items : List Item) (how : Method) (j : Nat) (st : Store) (p : Form) (counts : List (Nat × Form))
    (seen : List Nat) : S :=
  let (v, n, K) := (7 + s.defs.size, items.length, s.K)
  let shown := if how.counted && G.w.g.timed && !G.w.g.known then
    items.zipIdx.filterMap fun (it, i) => if isLazy G.w.x it.flag.node then some (it.flag.node, K.ahead + i, it.flag.neg) else none else []
  let K := { K with forms := setForms K.forms counts, iv := if how.counted then K.iv.set v (0, n) else K.iv,
                    ahead := K.ahead + n, ready := K.ready ++ [(n, p, st)], seen := seen ++ K.seen, flags := shown ++ K.flags }
  { s with K, acts := s.acts.push (.group items how v j), shown := s.shown ++ shown,
           defs := if how.counted then s.defs.push (.pop s.K.ahead n) else s.defs }

/-- Examines store `j`: a group of candidates, or none. -/
def findGroup (G : Graph) (V : Verdicts) (s : S) (j : Nat) : Option S := Id.run do
  let w := s.way G
  let e := w.g.entry
  let st := w.R.stores[j]!
  let t := s.K.ahead
  let most := st.size / e
  let C := G.under (atomNodes st.words) (isWordLoad G)
  let v := 7 + s.defs.size
  let cats (c : HashSet Nat) (dep : HashSet Nat) := (sorted c).filter fun i => !dep.contains i && match G.stmt i with | some (.cat _) => true | _ => false
  -- a compression
  if let some (.op .pdep _ mask _) := (C.toList.filterMap G.stmt).find? (fun | .op .pdep .. => true | _ => false) then
    let cone := sorted (G.under (atomNodes [mask]) fun i => isWordLoad G i || isLazy w.x i)
    let under := G.under (atomNodes [mask]) (isWordLoad G)
    let fl := (List.range most).map fun i => (V.flags.getD (t + i) []).find? fun f => under.contains f.1.node && !f.1.neg
    let fl := (fl.takeWhile (·.isSome)).filterMap id
    let mut lanes := #[]
    for k in [0:fl.length] do
      let some p := C.toList.find? fun p => isOp w.x p .pdep (.c (BitVec.ofNat 64 (2 ^ k))) mask | return none
      let some x := C.toList.find? fun x => isOp w.x x .tzcnt (.n p) (.c 0) | return none
      let dep := (G.over [p, x]).erase x
      let mine := (sorted C).filter dep.contains
      let pre := (mine.flatMap fun c => ((G.stmt c).map argsOf).getD []).eraseDups.filter fun a =>
        !dep.contains a && a != x && a != p && match G.w.x.defs.get a with | some (.cat _) => true | _ => false
      lanes := lanes.push (p, x, ((pre ++ mine).toArray.qsort (· < ·)).toList)
    let some (p0, x0, c0) := lanes[0]? | return none
    let items := fl.zipIdx.map fun ((f, why), i) =>
      let x := evalAll w.x c0 ((Trie.nil.set p0 (whole (.c (BitVec.ofNat 64 (2 ^ i))))).set x0 (whole (.c (BitVec.ofNat 64 i))))
      let val := norm (lane e x st 0)
      (⟨f, val, withValue G s why val⟩ : Item)
    let pops := w.ids.filterMap fun c => match w.x.defs.get c with | some (.op .popcnt a ..) => some (c, a) | _ => none
    let more := pops.flatMap fun (_, a) => if (G.under (atomNodes [a]) (isWordLoad G)).contains (items.headD default).flag.node then
      sorted (G.under (atomNodes [a]) fun i => isWordLoad G i || isLazy w.x i) else []
    let cone := ((cone ++ more).eraseDups.toArray.qsort (· < ·)).toList
    let counts := (pops.filter fun (_, a) => isMask w items cone a).map (·.1)
    return some (forceGroup s G items (.press mask cone lanes.toList counts) j st (var v) (counts.map (·, var v)) [])
  -- a table, or one candidate whose verdict moves the pointer
  let lin := leavesOfLinear G
  let inC := (List.range most).map fun i => (V.flags.getD (t + i) []).find? fun f => C.contains f.1.node
  let inC := (inC.takeWhile (·.isSome)).filterMap id
  let single := if most == 1 && inC.isEmpty then ((V.flags.getD t []).filter fun f => (G.over [f.1.node]).any lin.contains).take 1 else []
  let fl := inC ++ single
  if !fl.isEmpty && fl.length ≤ 8 then
    let nodes := fl.map (·.1.node)
    let dep := G.over nodes
    let cnts := (sorted lin).filter dep.contains
    let tabs := w.R.loads.zipIdx.filter fun (l, _) => l.tab.isSome && dep.contains l.first
    let wide := G.under (atomNodes st.words ++ cnts ++ atomNodes (tabs.map (·.1.addr))) (isWordLoad G)
    let cone0 := (sorted wide).filter fun i => dep.contains i && !nodes.contains i
    let pre := cats wide (nodes.foldl (·.insert ·) dep)
    let at_ (cone : List Nat) (pick : Nat → Bool) := evalAll w.x cone (fl.zipIdx.foldl (fun x (f, i) => setFlag w.x x f.1 (pick i)) (evalAll w.x pre .nil))
    let (none_, all_) := (at_ cone0 fun _ => false, at_ cone0 fun _ => true)
    let tabs := tabs.filter fun (l, _) => (const? (look all_ l.addr)).isSome
    let mut s := s
    let mut counts := #[]
    for c in cnts do
      let form (s : S) (x : Vals) : Option (S × Form) := match ofNorm (look x (.n c)) with
        | .c u => some (s, cst u.toInt)
        | .n k => if k == c then none else (ensure G s k).bind fun s => (s.K.forms.get k).map ((s, ·))
        | _ => none
      let some (s1, f0) := form s none_ | continue
      let some (s1, f1) := form s1 all_ | continue
      let d := red (fsub f1 f0)
      if d.length > 1 then continue
      s := s1
      counts := counts.push (c, fadd f0 (fmul (d.headD 0 / fl.length) (var v)))
    let need := G.under (atomNodes st.words ++ counts.toList.map (·.1) ++ atomNodes (tabs.map (·.1.addr))) (isWordLoad G)
    -- nodes that stay opaque in both extreme cases are of no use
    let cone := cone0.filter fun i => need.contains i &&
      !(look all_ (.n i) == whole (.n i) && look none_ (.n i) == whole (.n i) && !(G.stmt i matches some (.app ..)))
    let used := (cone.flatMap fun c => ((G.stmt c).map argsOf).getD []) ++ atomNodes st.words
    let pre := pre.filter used.contains
    let items := fl.zipIdx.map fun ((f, why), i) =>
      let val := norm (lane e (at_ cone0 (· == i)) st 0)
      (⟨f, val, withValue G s why val⟩ : Item)
    return some (forceGroup s G items (.cases pre cone counts.toList (tabs.map (·.2))) j st (var v) counts.toList (tabs.map (·.2)))
  -- all accepted
  let vals := (List.range most).map fun i => norm (through .nil (lane e V.base st i))
  if !(vals.zipIdx.all fun (x, i) => valueOk w s.K (t + i) x) then return none
  for a in [0:w.R.asm.length] do
    let some (.n c, b) := w.asm s.K a | continue
    let under := G.under [c] (isWordLoad G)
    let fl := (List.range most).filterMap fun i => (V.flags.getD (t + i) []).find? fun f => under.contains f.1.node
    if fl.length == most then
      let items := (fl.zip vals).map fun ((f, why), x) => (⟨f, x, why⟩ : Item)
      let cones := fl.map fun f => let o := G.over [f.1.node]; (sorted under).filter o.contains
      if refuteEach w (.n c, b) items cones then return some (forceGroup s G items (.all a (sorted C) cones) j st (cst most) [] [])
    let .below q := w.g.rule | continue
    let tree := (sorted under).filter fun i => G.stmt i matches some (.op .mux ..)
    if tree.isEmpty then continue
    let pre := cats (C.fold (·.insert ·) under) {}
    let x := evalAll w.x pre .nil
    let T := maxTree w s.K x 0 (t + 64) tree .nil
    let mut tops := #[]
    for i in sorted under do
      let some sti@(.op ..) := G.stmt i | continue
      for bit in [0:64] do for neg in [false, true] do
        let f : Flag := ⟨i, bit, neg⟩
        let some top := threshold w.g.bits q f sti | continue
        let o := G.over [i]
        let cone := (sorted under).filter o.contains
        if (List.range' t most).any (fun u => topOk w s.K x T (.n c, b) q u f top cone) then tops := tops.push (f, top, cone)
    let items := vals.map fun x => (⟨default, x, default⟩ : Item)
    let how := Method.most a tree pre tops.toList
    if (gather w s.K st items v how).isSome then return some (forceGroup s G items how j st (cst most) [] [])
  return none

/-! ### One way -/

/-- Places a load; with `force` also where its range is not shown. -/
def placeLoad (G : Graph) (s : S) (force : Bool) (all := false) : Option S := Id.run do
  -- loads after the next store wait, so that ways with a common prefix have the same facts
  let upto := match G.w.R.stores.reverse[s.groupsDone]? with
    | some st => if all || s.eager then 1000000 else (atomNodes st.words).foldl max 0 + 1
    | none => 1000000
  for (l, j) in G.w.R.loads.zipIdx.reverse do
    if l.tab.isSome || s.loadsDone.contains j || upto ≤ l.first then continue
    let some s1 := ensureAtom G s l.addr | continue
    let some f := s1.K.form l.addr | continue
    let d := red (fsub f (fsub (var 2) G.w.h.left))
    if d.length > 1 || d.headD 0 < 0 then
      if let some r := s1.run G (.back j) then return some { r with loadsDone := j :: r.loadsDone }
      continue
    let d := (d.headD 0).toNat
    if let some r := s1.run G (.load j d) then return some { r with loadsDone := j :: r.loadsDone }
    if force then
      let K := { s1.K with src := addSrc s1.K.src l.first (8 * d) l.size ((l.size + 7) / 8), seen := j :: s1.K.seen }
      return some { s1 with K, acts := s1.acts.push (.load j d), loadsDone := j :: s1.loadsDone }
  return none

partial def placeAll (G : Graph) (s : S) : S :=
  match placeLoad G s true true with
  | some s => placeAll G s
  | none => s

def storeNext (G : Graph) (s : S) (force : Bool) : Option S := Id.run do
  let st :: todo := s.K.todo | return none
  let k := G.w.R.stores.length - s.K.todo.length
  let some isGroup := s.kinds[k]? | return none
  let some s := ensureAtom G s st.addr | return none
  let some f := s.K.form st.addr | return none
  let e : Int := G.w.g.entry
  for c in s.K.pos do
    let d := red (fsub f (fadd (var 1) (fmul e c)))
    if let some r := s.run G (if isGroup then .commit c else .junk c d) then return some r
  if force then
    for c in s.K.pos do
      let d := red (fsub f (fadd (var 1) (fmul e c)))
      if isGroup && d.isEmpty then
        let (n, p, _) :: ready := s.K.ready | return none
        return some { s with K := { s.K with pos := s.K.pos.map (fadd p), t := s.K.t + n, todo, ready }, acts := s.acts.push (.commit c) }
      if !isGroup && d.length ≤ 1 then
        return some { s with K := { s.K with todo }, acts := s.acts.push (.junk c d) }
  return none

/-- Nodes that are candidates, under what is observed. -/
def showAll (G : Graph) (s : S) : Option S := Id.run do
  if !G.w.g.known || !G.w.g.timed then return none
  let mut s := s
  let mut more := false
  for i in sorted (G.under (atomNodes G.w.R.leaks) (isWordLoad G)) do
    let some (.cat l) := G.w.x.defs.get i | continue
    if s.shown.any (·.1 == i) then continue
    let some ⟨.n k, lo, _⟩ := l.head? | continue
    let some (o, _) := s.K.src.get k | continue
    let t := (o + lo) / G.w.g.stride
    if let some r := S.run { s with shown := s.shown.push (i, t, false) } G (.show i t [i]) then s := r; more := true
  return if more then some s else none

partial def settle (G : Graph) (s : S) (V : Option Verdicts) : S × Option Verdicts := Id.run do
  if (deadFact s).isSome then return (s, V)
  if let some s := refineOnce G s then return settle G s V
  if let some s := placeLoad G s false then return settle G s V
  if let some s := showAll G s then return settle G s V
  if let some s := storeNext G s false then return settle G s V
  let n := G.w.R.stores.length
  if s.groupsDone < n then
    if let some s := placeLoad G s true then return settle G s V
    let V := V.getD (verdicts G (placeAll G s))
    let found := findGroup G V s (n - 1 - s.groupsDone)
    if found.isNone && !s.eager then return settle G { s with eager := true } (some V)
    let s := match found with
      | some s => { s with kinds := s.kinds.push true }
      | none => { s with kinds := s.kinds.push false }
    return settle G { s with groupsDone := s.groupsDone + 1 } (some V)
  if let some s := placeLoad G s true then return settle G s V
  if let some s := storeNext G s true then return settle G s V
  return (s, V)

def wrap (s : S) (from_ : Nat) (last : Acts) : Acts := (s.acts.toList.drop from_).foldr .act last

structure Arrival where
  head : Head        -- with the ranges of this arrival
  k : Form
  c : Form
  hints : List (List (Form × Form))

structure Setting where
  g : Shape
  p : Program
  c : Cfg
  m : SMem
  cuts : List (Nat × Nat)      -- instruction, and the m of its heads
  live : HashMap Nat (HashSet Nat)
  varying : HashMap (Nat × Nat) Int := {}

def arrive (X : Setting) (heads : Array Head) (G : Graph) (s : S) (pc : Nat) : Except String (S × Arrival) := do
  let h := G.w.h
  let m' := (X.cuts.lookup pc).getD 1
  let adv := X.g.stride * s.K.t / 8
  if h.m % m' != 0 then throw "the steps of two heads do not fit"
  let r' := ((h.r : Int) - adv) % m'
  let fk := trim (fadd (fmul (h.m / m') (var 5)) (cst (((h.r : Int) - adv - r') / m')))
  let some kr := s.K.range fk | throw "no range of k"
  let regs := sorted ((X.live.getD pc {}).insert (if X.g.a64 then A64.link else Loc.mxcsr))
  for h' in heads do
    if h'.pc != pc || h'.m != m' || h'.r != r'.toNat || !h'.fixed.all (fun e => G.w.R.regs.get e.1 == some (valSV e.2)) then continue
    let some (s1, hs) := h'.lin.foldlM (fun (x : S × List (List (Form × Form))) (e : Loc × Form) =>
      ((G.w.R.regs.get e.1).bind (ensureSV G x.1)).map fun (y : S × List (Form × Form) × Form) => (y.1, x.2 ++ [y.2.1])) (s, []) | continue
    let fit := s1.K.pos.filterMap fun c => if regsAre G.w s1.K fk c h'.lin hs then (s1.K.range c).map ((c, ·)) else none
    if let some (c, cr) := fit.foldl (fun (b : Option (Form × Span)) (x : Form × Span) => if b.all (fun (b : Form × Span) => x.2.2 < b.2.2) then some x else b) none then
      return (s1, ⟨{ h' with k := (max 0 kr.1, kr.2), c := cr }, fk, c, hs⟩)
  let mut s := s
  let mut fixed := #[]
  let mut lin := #[]
  for l in regs do
    let some v := G.w.R.regs.get l | throw s!"register {l} is read and has no value"
    match v, X.varying[(pc, l)]? with
    | .c x, none => fixed := fixed.push (l, Val.c x)
    | .p b o, _ => fixed := fixed.push (l, Val.ptr b o)
    | v, _ =>
      let some (s1, hs, f) := ensureSV G s v | throw s!"register {l} is not linear at {where_ X.p pc}: {repr v}"
      s := s1
      lin := lin.push (l, hs, red f)
  let mut best : Option (Form × Span × List (Loc × Form)) := none
  for c in s.K.pos do
    let some cr := s.K.range c | continue
    let mut out := #[]
    for (l, _, f) in lin do
      let a := ratio f c
      let f1 := trim (fsub f (fmul a c))
      let b := match X.varying[(pc, l)]? with
        | some b => if h.m == 0 || f1.length ≤ 1 then b else f1.getD 5 0 / (h.m / m')
        | none => if h.m == 0 then (if f1.getD 2 0 != 0 && f1.headD 0 != 0 then -(f1.getD 2 0) * m' else 0) else f1.getD 5 0 / (h.m / m')
      let f2 := trim (fsub f1 (fmul b fk))
      if f2.length ≤ 5 then out := out.push (l, trim (fadd f2 (fadd (fmul b (var 5)) (fmul a (var 6)))))
    if out.size == lin.size && best.all (fun b => cr.2 < b.2.1.2) then best := some (c, cr, out.toList)
  let some (c, cr, out) := best | throw s!"no position fits the registers at {where_ X.p pc}: {repr (lin.map fun x => (x.1, x.2.2))} {repr s.K.pos}"
  return (s, ⟨⟨pc, fixed.toList, out, m', r'.toNat, (max 0 kr.1, kr.2), cr, 0⟩, fk, c, lin.toList.map (·.2.1)⟩)

def sameHead (a b : Head) : Bool := a.pc == b.pc && a.fixed == b.fixed && a.lin == b.lin && a.m == b.m && a.r == b.r

partial def leaveBy (G : Graph) (s : S) (V : Option Verdicts) (depth : Nat) : Except String (S × Acts) := do
  let from_ := s.acts.size
  let (s, V) := settle G s V
  if let some f := deadFact s then return (s, wrap s from_ (.dead f))
  let s0 := s
  let w := G.w
  let get (l : Loc) := (w.R.regs.get l).getD .poison
  let some (s, _, _) := ensureSV G s w.R.rip | throw "the return address"
  let some (s, _, _) := ensureSV G s (get w.g.sig.sp) | throw "the stack pointer"
  let some (s, hints, f) := ensureSV G s (get w.g.sig.value) | throw s!"the value: {repr (get w.g.sig.value)}"
  let some c := s.K.pos.find? (same64 f) | throw s!"the value is no position: {f} {s.K.pos}"
  let rest := fsub (fmul 8 w.h.left) (cst (w.g.stride * s.K.t))
  if s.K.within c 256 256 || s.K.within rest 0 0 || depth == 0 || w.h.m == 0 then return (s, wrap s from_ (.exit c hints))
  let s := s0
  let some r := s.K.range (var 5) | throw "k"
  let at_ := ((w.g.stride * s.K.t / 8 : Nat) - (w.h.r : Int)) / w.h.m
  let acts := wrap s from_
  let side (sp : Span) (s0 : S) := leaveBy G { s with K := { s.K with facts := (var 5, sp) :: s.K.facts }, defs := s0.defs, shown := s0.shown } V (depth - 1)
  let (s1, l) ← side (r.1, at_) s
  let (s2, r) ← side (at_ + 1, r.2) s1
  return (s2, acts (.split (var 5) at_ l r))

partial def plan (g : Cfg) (m : SMem) (cuts : List Nat) (dead : Run → Bld → Bool) (R : Run) (B : Bld) (n : Nat) (moved : Bool) (fuel : Nat) :
    Except String (Plan × Bld) := do
  if fuel == 0 then throw "the way does not end"
  let .code i := R.rip | return (.leaf n, B)
  if moved && cuts.contains i then return (.leaf n, B)
  match step g m none R B with
  | some (R, B) => plan g m cuts dead R B (n + 1) true (fuel - 1)
  | none =>
    let some (R1, B) := step g m (some true) R B | throw s!"stuck at {where_ g.p i}"
    let (t, B) ← if dead R1 B then pure (.leaf 0, B) else plan g m cuts dead R1 B 0 true (fuel - 1)
    let some (R2, B) := step g m (some false) R B | throw "stuck"
    let (f, B) ← if dead R2 B then pure (.leaf 0, B) else plan g m cuts dead R2 B 0 true (fuel - 1)
    return (.fork n t f, B)

partial def narrowAll (G : Graph) (s : S) : S :=
  if (deadFact s).isSome then s else
  match refineOnce G s with
  | some s => narrowAll G s
  | none => s

structure Result where
  plan : Plan
  leaves : List Leaf
  arrivals : List Head

/-- All ways from a head; heads that are reached are looked up or added. -/
def ways (X : Setting) (heads : Array Head) (h : Head) : Except String (Result × Array Head) := do
  let B := Bld.init h.lin.length
  let dead (R : Run) (B : Bld) : Bool :=
    (deadFact (narrowAll (mkGraph ⟨{ X.g with timed := false }, ⟨X.c, X.m, defsOf B.rev⟩, h, R, default, B.rev.reverse.map (·.1)⟩) { K := h.know R })).isSome
  let (pl, _) ← plan X.c X.m (X.cuts.map (·.1)) dead h.run B 0 false 4000
  let some (Rs, B) := explore X.c X.m pl h.run B | throw "explore"
  let mut heads := heads
  let mut leaves := #[]
  let mut arrivals := #[]
  for R in Rs do
    let G := mkGraph ⟨X.g, ⟨X.c, X.m, defsOf B.rev⟩, h, R, default, B.rev.reverse.map (·.1)⟩
    let s : S := { K := h.know R }
    match R.rip with
    | .code pc =>
      let (s, _) := settle G s none
      if let some f := deadFact s then
        leaves := leaves.push ⟨s.defs.toList, s.shown.toList, wrap s 0 (.dead f)⟩
        continue
      let (s, a) ← arrive X heads G s pc
      let j ← match heads.findIdx? (sameHead a.head) with
        | some j => pure j
        | none => do
          heads := heads.push { a.head with k := (1, X.g.block * max 1 X.g.blocks / a.head.m), c := (0, 1024), rank := 500 - heads.size }
          pure (heads.size - 1)
      arrivals := arrivals.push a.head
      leaves := leaves.push ⟨s.defs.toList, s.shown.toList, wrap s 0 (.goto j a.k a.c a.hints)⟩
    | _ =>
      let (s, acts) ← leaveBy G s none 1
      leaves := leaves.push ⟨s.defs.toList, s.shown.toList, acts⟩
  return (⟨pl, leaves.toList, arrivals.toList⟩, heads)

/-- A constant that differs between iterations of a loop is taken to be linear in k. -/
def learn (X : Setting) (h : Head) (first : Span) (a : Head) (adv : Int) : Option ((Nat × Nat) × Int) :=
  if h.pc != a.pc || adv == 0 || first.1 != first.2 then none else
  (h.fixed.zip a.fixed).findSome? fun (x, y) => match x.2, y.2 with
    | .c u, .c v => if x.1 == y.1 && u != v && !X.varying.contains (h.pc, x.1) then some ((h.pc, x.1), (u.toInt - v.toInt) / adv) else none
    | _, _ => none

partial def search (X : Setting) (entry : Nat) : Except String (Array Head × Array Result) := do
  let starts := (List.range (max 1 X.g.blocks)).map fun b => start X.g entry (b + 1) 1000
  let mut heads := starts.toArray
  let mut firstK : HashMap Nat Span := {}
  let mut i := 0
  while i < heads.size do
    if heads.size > 60 then throw "too many heads"
    let before := heads.size
    let (r, hs) ← ways X heads heads[i]!
    for (l, a) in (r.leaves.filterMap fun l => Id.run do
        let mut x := l.acts
        repeat
          match x with
          | .act _ y => x := y
          | _ => break
        match x with | .goto j k .. => some (j, k) | _ => none).zip r.arrivals do
      if l.1 != i || before == 0 then
        if !firstK.contains l.1 then firstK := firstK.insert l.1 a.k
        if let some (key, b) := learn X heads[i]! (firstK.getD i (0, 1)) a (-(l.2.headD 0)) then
          return ← search { X with varying := X.varying.insert key b } entry
    heads := hs
    i := i + 1
  -- ranges, from above
  let mut res := #[]
  for _ in [0:6] do
    res := #[]
    for h in heads do res := res.push (← ways X heads h).1
    let all := res.toList.flatMap (·.arrivals)
    let next := heads.mapIdx fun j h => if j < starts.length then h else
      match all.filter (sameHead h) with
      | [] => h
      | a :: r => r.foldl (fun h a => { h with k := (min h.k.1 a.k.1, max h.k.2 a.k.2), c := (min h.c.1 a.c.1, max h.c.2 a.c.2) }) { h with k := a.k, c := a.c }
    if (next.zip heads).all (fun (a, b) => a.k == b.k && a.c == b.c) then break
    heads := next
  res := #[]
  for h in heads do res := res.push (← ways X heads h).1
  return (heads, res)

/-- The first step that the check refuses. -/
partial def blame (w : Way) (heads : List Head) (a : Acts) (K : Know) : Option String :=
  match a with
  | .act x r => match act w K x with
    | some K => blame w heads r K
    | none => some s!"refused at t = {K.t}, ahead = {K.ahead}: {(repr x).pretty.take 3000}; facts {K.facts}; pos {K.pos}"
  | .split f x l r => match K.range f with
    | some s => (blame w heads l { K with facts := (f, s.1, x) :: K.facts }) <|> blame w heads r { K with facts := (f, x + 1, s.2) :: K.facts }
    | none => some "split"
  | a => if acts w heads a K then none else
    some s!"refused at the end: {(repr a).pretty.take 1000}; done {done w K}, todo {K.todo.length}, seen {K.seen} of {w.R.loads.length}, t {K.t}, facts {K.facts}, pos {K.pos.map fun c => (c, K.range c)}"

def blameHead (X : Setting) (heads : List Head) (h : Head) (r : Result) : Option String :=
  match explore X.c X.m r.plan h.run (Bld.init h.lin.length) with
  | none => some "explore"
  | some (Rs, B) =>
    if !plainBody B.rev then some "an assumption in the body" else
    (Rs.zip r.leaves).zipIdx.findSome? fun ((R, l), j) =>
      (blame ⟨X.g, ⟨X.c, X.m, defsOf B.rev⟩, h, R, l, B.rev.reverse.map (·.1)⟩ heads l.acts (h.know R)).map (s!"way {j}: " ++ ·)

end PQ.Sample.Find
