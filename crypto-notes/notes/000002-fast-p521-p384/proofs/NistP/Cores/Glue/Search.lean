import NistP.Cores.Glue.Check
import NistP.Arith.NetFind
import Isa.Word.Text
/-! # Search for the certificates of `Glue.check` (not trusted) -/
namespace NistP.Arith.Glue
open Isa Isa.Sym NistP.Arith.Net NistP.Word Isa.Word Std

def stmtMap (g : Fn) : HashMap Nat Stmt := Id.run do
  let mut r := {}
  let mut k := g.nIn
  for s in g.body do
    if s.width > 0 then r := r.insert k s
    k := k + s.width
  pure r

def shape : Stmt → Stmt := Stmt.rename []

/-- Extends the map of nodes so that node `a` of `h` goes to `b`. -/
partial def unify (h g : HashMap Nat Stmt) (nIn : Nat) (a b : Atom) (ρ : HashMap Nat Atom) : Option (HashMap Nat Atom) :=
  match a with
  | .c _ => if a == b then some ρ else none
  | .n i =>
    match ρ[i]? with
    | some x => if x == b then some ρ else none
    | none =>
      if i < nIn then some (ρ.insert i b) else
      match b with
      | .c _ => none
      | .n j =>
        match h[i]?, g[j]? with
        | some s, some t =>
          let go (s : Stmt) : Option (HashMap Nat Atom) :=
            let blank (s : Stmt) : Stmt := match s with
              | .op o .. => .op o (.c 0) (.c 0) (.c 0)
              | .cat l => .cat (l.map fun x => { x with src := .c 0 })
              | .sel _ l => .sel (.c 0) (l.map fun _ => .c 0)
              | s => s
            if blank s != blank t then none else
            (s.atoms.zip t.atoms).foldlM (fun ρ p => unify h g nIn p.1 p.2 ρ) (ρ.insert i b)
          match go s with
          | some r => some r
          | none => if s.swap != s then go s.swap else none
        | _, _ => none

/-- All places where `h` occurs in `g`. -/
partial def sites (h g : Fn) : List Occ :=
  let hm := stmtMap h
  let gm := stmtMap g
  let nodes := (gm.toList.map (·.1)).mergeSort
  let n := h.nIn + bodyWidth h.body
  let back : HashMap Stmt Nat := gm.fold (fun r k s => r.insert s k) {}
  let forward (ρ : HashMap Nat Atom) : HashMap Nat Atom := Id.run do
    let mut ρ := ρ
    let mut k := h.nIn
    for s in h.body do
      if !ρ.contains k && s.atoms.all (fun a => match a with | .n i => ρ.contains i | _ => true) then
        let f (a : Atom) : Atom := match a with | .n i => ρ.getD i a | _ => a
        let t : Stmt := match s with
          | .op o a b c => .op o (f a) (f b) (f c)
          | .cat l => .cat (l.map fun x => { x with src := f x.src })
          | .sel x l => .sel (f x) (l.map f)
          | s => s
        if let some j := back[t]? <|> back[t.swap]? then ρ := ρ.insert k (.n j)
      k := k + s.width
    pure ρ
  let rec rest (outs : List Atom) (ρ : HashMap Nat Atom) : Option (HashMap Nat Atom) :=
    match outs with
    | [] => some ρ
    | .c _ :: r => rest r ρ
    | .n i :: r => if ρ.contains i then rest r ρ else
        nodes.findSome? fun j => (unify hm gm h.nIn (.n i) (.n j) ρ).bind (rest r)
  let outs := (h.outs.mergeSort fun a b => match a, b with | .n i, .n j => i ≥ j | _, _ => true)
  match outs with
  | .n i :: r => nodes.filterMap fun j => (((unify hm gm h.nIn (.n i) (.n j) {}).map forward).bind (rest r)).map fun ρ =>
      ⟨0, (List.range h.nIn).map (ρ.getD · (.c 0)), (List.range' h.nIn (n - h.nIn)).map fun k =>
        match ρ.getD k (Atom.c 0) with | .n x => x | _ => 0⟩
  | _ => []

structure Search where
  s : St
  owner : HashMap Nat (Nat × Int × Nat) := {}     -- node ↦ element, weight, number of words of the element
  seen : Nat := 0
  twice : HashSet Nat := {}                       -- nodes that are in several elements
  notes : String := ""
  pending : Array Nat := #[]
  cert : Array Cmd := #[]
  walked : Nat := 0
  tables : Bool := false

def clean (a : NF) : List (Nat × Int × Int) := (addTerms 1 a.terms []).filter (·.2.2 != 0)

def Search.index (x : Search) : Search := Id.run do
  let mut o := x.owner
  let mut tw := x.twice
  for i in [x.seen:x.s.nV] do
    let b := (x.s.vars.get i).get!
    let t := clean b
    for (k, _, w) in t do
      if o.contains k then tw := tw.insert k
      if t.length > 1 || !o.contains k then o := o.insert k (i, w, t.length)
  pure { x with owner := o, twice := tw, seen := x.s.nV }

def Search.express (m : Nat) (x : Search) (a : NF) : Except String Lin := do
  let mut rest : NF := ⟨addTerms 1 a.terms [], a.c⟩
  let mut out : List (Nat × Int) := []
  for _ in [0:64] do
    match rest.terms.find? (·.2.2 % (m : Int) != 0) with
    | none => return ⟨out.mergeSort (·.1 ≤ ·.1), centre m rest.c⟩
    | some (k, _, w) =>
      let some (i, w', _) := x.owner[k]? | throw s!"node {k} is in no element"
      let c := centre m (w * (egcd (w' % (m : Int)) m).2.1)
      rest := NF.addMul rest (-c) (x.s.vars.get i).get!
      out := (i, c) :: out
  if !a.terms.any (x.twice.contains ·.1) then throw "no linear form"
  Net.express m ((List.range x.s.nV).map fun i => (x.s.vars.get i).get!) a

def Search.emit (m : Nat) (gs : List Stage) (fn : Trie Stmt) (x : Search) (c : Cmd) (what : String) : Except String Search := do
  let some s := step m gs fn x.s c | throw s!"{what}: refused"
  let cert := if x.walked > 0 then x.cert.push (.walk x.walked) else x.cert
  pure ({ x with s, cert := cert.push c, walked := 0 }.index)

/-- Joins selected words to selected elements, as far as possible. -/
partial def Search.flush (m : Nat) (gs : List Stage) (fn : Trie Stmt) (x : Search) : Except String Search := do
  let mut groups : HashMap (List Nat × List (List (Nat × Int))) (Array (Nat × Int) × Nat) := {}
  let mut order := #[]
  for k in x.pending do
    let some (i, _, fs) := x.s.sel.get k | continue
    let ts := fs.map clean
    if !ts.all (·.all fun t => x.owner.contains t.1) then continue
    if x.tables && ts.flatten.isEmpty && fs.any (·.c ≥ 65536) then continue      -- limbs of constants: see `adopt`
    let (w, n) := match ts.flatten.head? with | some t => x.owner[t.1]!.2 | none => (1, 1)
    let key := ([i.src, i.lo, i.len] ++ (if ts.flatten.isEmpty then [k] else []), ts.map fun l => (l.map fun t => (x.owner[t.1]!.1, t.2.2)).mergeSort (·.1 ≤ ·.1))
    if !groups.contains key then order := order.push key
    groups := groups.insert key ((groups.getD key (#[], n)).1.push (k, w), n)
  let mut x := x
  let mut any := false
  for key in order do
    let (ns, n) := groups[key]!
    if ns.size != n then continue
    let some (i, _, fs) := x.s.sel.get ns[0]!.1 | continue
    let some (_, as) := gather x.s i fs.length ns.toList | throw "gather"
    let drop := { x with pending := x.pending.filter fun k => !ns.any (·.1 == k) }
    let some f := idxForm m x.s i | x := drop; continue
    let .ok args := (f :: as).mapM (x.express m) | x := drop; continue
    x ← x.emit m gs fn (.pick ⟨pickId i.lo i.len, args, x.s.nV, 1⟩ ns.toList) s!"selection at node {ns[0]!.1}"
    x := { x with pending := x.pending.filter fun k => !ns.any (·.1 == k) }
    any := true
  if any then x.flush m gs fn else pure x

/-- Words selected among large constants become elements where they are first used, with the weights that they have there. -/
def Search.adopt (m : Nat) (gs : List Stage) (fn : Trie Stmt) (x : Search) (d : Side) (at' : List Atom) : Except String Search := do
  let some l := feForms x.s.form at' d.words d.elems | pure x
  let mut x := x
  for a in l do
    let free := (clean a).filterMap fun (k, _, w) =>
      if x.owner.contains k then none else (x.s.sel.get k).bind fun (i, _, fs) =>
        if fs.all (clean · |>.isEmpty) then some (i, k, w) else none
    for i in (free.map (·.1)).eraseDups do
      let ns := free.filter (·.1 == i)
      let c := ns.foldl (fun c e => if e.2.2.natAbs < c.natAbs then e.2.2 else c) ns.head!.2.2
      let ns := ns.map fun e => (e.2.1, e.2.2 / c)
      let some (_, _, fs) := x.s.sel.get ns.head!.1 | continue
      let some (_, as) := gather x.s i fs.length ns | throw "gather"
      let some f := idxForm m x.s i | throw s!"index word {i.src}: range"
      let args ← (f :: as).mapM (x.express m)
      x ← x.emit m gs fn (.pick ⟨pickId i.lo i.len, args, x.s.nV, 1⟩ ns) s!"constants at node {ns.head!.1}"
      x := { x with pending := x.pending.filter fun k => !ns.any (·.1 == k) }
  pure x

def explain (s : St) (d : Side) (at' : List Atom) : String := Id.run do
  let mut r := ""
  for e in d.words do
    let f := formOf s.form ((listAt at' e.1).getD (.c 0))
    if !(e.2.lo ≤ f.r.lo && f.r.hi ≤ e.2.hi) then
      r := r ++ s!"\n  word {e.1} ({atomText (at'.getD e.1 (.c 0))}): wanted {e.2.lo}..{e.2.hi}, known {f.r.lo}..{f.r.hi}"
  pure (r.take 1500).toString

def Search.args (m : Nat) (x : Search) (d : Side) (at' : List Atom) (what : String) : Except String (List Lin) := do
  let some l := feForms x.s.form at' d.words d.elems | throw s!"{what}: a word has another range{explain x.s d at'}"
  let a ← l.zipIdx.mapM fun (e, k) => (x.express m e).mapError (s!"{what}, element {k}: " ++ ·)
  if !need m x.s d at' a then throw s!"{what}: not met{explain x.s d at'}"
  pure a

/-- The part of `g` that computes the nodes `outs` from the nodes `ins`, and its place. -/
def cutFrom (gm : HashMap Nat Stmt) (ins outs : List Nat) : Fn × Occ := Id.run do
  let mut need : HashSet Nat := {}
  let mut todo := outs
  for _ in [0:4 * gm.size * 17] do
    let k :: r := todo | break
    todo := r
    if need.contains k || ins.contains k then continue
    need := need.insert k
    for a in (gm.getD k default).atoms do if let .n j := a then todo := j :: todo
  let pos := need.toList.mergeSort
  let ρ : HashMap Nat Nat := HashMap.ofList (ins ++ pos).zipIdx
  let f : Atom → Id Atom := fun | .n j => .n (ρ.getD j 0) | a => a
  pure (⟨ins.length, pos.map fun k => mapAtomsM f (gm.getD k default), outs.map fun k => f (.n k)⟩, ⟨0, ins.map .n, pos⟩)

def cutOut (g : Fn) (ins outs : List Nat) : Fn × Occ := cutFrom (stmtMap g) ins outs

def cutAll (g : Fn) (ins : List Nat) (l : List (List Nat)) : List (Fn × Occ) :=
  let gm := stmtMap g
  l.map (cutFrom gm ins)

def top (l : List Atom) : Nat := l.foldl (fun r a => match a with | .n i => max r (i + 1) | _ => r) 0

def find (m : Nat) (gs : List Stage) (i o : Side) (fn : Fn) (given : List (Nat × Occ) := []) (tables := false) :
    Except String (List Cmd × List Lin) := do
  let tr := stmtTrie fn.body fn.nIn .nil
  let some s0 := init gs fn i | throw "inputs"
  let mut x : Search := ({ s := s0, tables } : Search).index
  -- a part is applied when all its nodes have been passed
  let mut parts : List (Nat × Fn × List Nat × Occ) := []
  for (g, id) in gs.zipIdx do
    if let .part h := g.src then
      if given.any (·.1 == id) then parts := parts ++ (given.filter (·.1 == id)).map (fun (_, p) => (top p.ins, h, [id], p)); continue
      if (gs.take id).any (fun g' => match g'.src with | .part h' => h' == h | _ => false) then continue
      let ids := gs.zipIdx.filterMap fun (g', j) => match g'.src with | .part h' => if h' == h then some j else none | _ => none
      parts := parts ++ ((sites h fn).filter fun p => (siteOf tr [h] p).isSome).map fun p => (top (p.ins), h, ids, p)
  parts := parts.mergeSort (·.1 ≤ ·.1)
  for st in fn.body.map some ++ [none] do
    while true do
      let (t, _, ids, p) :: r := parts | break
      if t > x.s.cur then break
      parts := r
      x ← x.flush m gs tr
      let mut err := ""
      let mut done := false
      for id in ids do
        let g := gs[id]!
        match x.args m g.i (p.ins) s!"part {id} before node {t}" with
        | .ok a => x ← x.emit m gs tr (.part ⟨id, a, x.s.nV, g.o.elems.length⟩ p) s!"part {id}"; done := true; break
        | .error e => err := err ++ "\n" ++ e
      if !done then x := { x with notes := x.notes ++ err }
    match st with
    | none => pure ()
    | some (.app c as _) =>
      x ← x.flush m gs tr
      let mut err := ""
      let mut done := false
      for (g, id) in gs.zipIdx do
        if let .call c' := g.src then
          if c == c' then
            if tables then x ← x.adopt m gs tr g.i as
            match x.args m g.i as s!"stage {id} at node {x.s.cur}" with
            | .ok a => x ← x.emit m gs tr (.call ⟨id, a, x.s.nV, g.o.elems.length⟩) s!"stage {id}"; done := true; break
            | .error e => err := err ++ "\n" ++ e
      if !done then throw s!"call of function {c} at node {x.s.cur}:{err}\nparts left out:{x.notes}"
    | some _ =>
      let k := x.s.cur
      x := { x with s := walk 1 x.s, walked := x.walked + 1 }
      for g in 0 :: x.s.grids do
        if (x.s.sel.get (g * vbase + k)).isSome then x := { x with pending := x.pending.push (g * vbase + k) }
  x ← x.flush m gs tr
  let res ← (x.args m o fn.outs "results").mapError (· ++ "\nparts left out:" ++ x.notes)
  pure ((if x.walked > 0 then x.cert.push (.walk x.walked) else x.cert).toList, res)

end NistP.Arith.Glue
