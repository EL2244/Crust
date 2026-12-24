import NistP.Small.Check.Plot
/-! # Where to cut the statements of paths, and the atoms that the checks meet (a search) -/
namespace NistP.Small.Plot
open NistP.SmallBase NistP.SmallBase.Trace Isa
open Isa.Sym (Trie)

@[noinline] unsafe def enter (r : IO.Ref Stock) (a : Trace.Atom) : Option Nat := unsafeBaseIO do
  r.modifyGet fun s => match Atoms.enter a s.atoms with
    | some (i, A) => (some i, { s with atoms := A })
    | none => (none, s)
/-- Twice a sum that is known is no new unknown. -/
@[noinline] unsafe def enterNew (r : IO.Ref Stock) (a : Trace.Atom) : Option Nat :=
  let known (a : Trace.Atom) := unsafeBaseIO do return ((← r.get).atoms.look a).isSome
  match a with
  | .poly p => if !known a && p.length > 1 && p.half.any fun q => known (.poly q) then none else enter r a
  | _ => enter r a
@[noinline] unsafe def fetch (r : IO.Ref Stock) (i : Nat) : Option Trace.Atom := unsafeBaseIO do return (← r.get).atoms.back i

unsafe def plan (stock : IO.Ref Stock) (grow : Bool) (h : Hunt) (ctxs : Array Ctx) (lawOk : Law → Bool) (given : List Given) (n : Nat) (revs : Array Rev) (goals : Array Goal) (budget : Nat) : IO Plan := do
  let paths := revs.map Path.of
  let h := { h with runs := fun f => (ctxs[0]!.runs.get f).map (·.i) }
  let now (v : Nat) : IO Ctx := do
    let s ← stock.get
    let c := { ctxs[v]! with laws := adding (numbered s.laws.toList) 1000 s.more.toList, known := numbered s.known.toList }
    return if grow then { c with look := enterNew stock, back := fetch stock } else c
  let mut lawActs : Std.HashMap USize (Array Act) := {}
  let mut seen : Std.HashSet (USize × List Node) := {}
  let mut next : Std.HashMap USize USize := {}
  let mut cut : Std.HashSet USize := {}
  for p in paths do
    for q in [0:p.tails.size] do
      let (a, b) := (ptrAddrUnsafe p.tails[q]!, if q + 1 < p.tails.size then ptrAddrUnsafe p.tails[q + 1]! else 0)
      if next.getD a b != b then cut := cut.insert a
      next := next.insert a b
    for c in claims h n p.body ++ roomClaims h n p.body ++ h.others h.runs p.body do
      let some (L, β, key, ds) := lawOf p.body (p.own n) c false | throw (.userError s!"no law for {repr c.res}")
      let a := ptrAddrUnsafe p.tails[key]!
      if seen.contains (a, c.res) then continue
      seen := seen.insert (a, c.res)
      let mut k := (← stock.get).lawAt[L]?
      if k.isNone then
        let some (L', _) := lawOf p.body (p.own n) c true | unreachable!
        k := (← stock.get).lawAt[L']?
        if k.isNone then
          let L := if lawOk L then L else L'
          unless lawOk L do throw (.userError s!"the law fails for {repr c.res} {repr L.fn}")
          k ← stock.modifyGet fun s => if grow then (some s.laws.size, { s with laws := s.laws.push L, lawAt := s.lawAt.insert L s.laws.size })
            else (some (1000 + s.more.size), { s with more := s.more.push L, lawAt := s.lawAt.insert L (1000 + s.more.size) })
      lawActs := lawActs.alter a fun o => some ((o.getD #[]).push (.law k.get! β ds))
  let extent := goals.map fun g => Id.run do
    let p := paths[g.p]!
    let some l := g.tests | return (p.body.size, [])
    let mut (upto, todo, met) := (0, l.toArray, ({} : Std.HashSet Nat))
    for _ in [0:1000000] do
      let some a := todo.back? | break
      todo := todo.pop
      let .n i := a | continue
      let some o := p.own n i | continue
      if met.contains o then continue
      met := met.insert o
      if p.body[o]!.2 matches .app .. then upto := max upto (o + 1) else todo := todo ++ p.body[o]!.2.atoms.toArray
    return (upto, ((met.toArray.filter (upto ≤ ·)).qsort (· < ·)).toList)
  for (g, e) in goals.zip extent do if e.1 > 0 then cut := cut.insert (ptrAddrUnsafe paths[g.p]!.tails[e.1 - 1]!)
  let starts ← (Array.range ctxs.size).mapM fun v => do
    let some s := (← now v).start given n | throw (.userError "the inputs have no facts")
    pure s
  let mut pieces : Array Piece := #[]
  let mut memo : Std.HashMap (Nat × Option Nat × USize × Nat) (Option Nat) := {}
  let mut ends := #[]
  for (g, (upto, late)) in goals.zip extent do
    let p := paths[g.p]!
    let mut won := none
    for (v, mode) in g.tries do
      let mut (cur, pos, alive) : Option Nat × Nat × Bool := (none, 0, true)
      let mut rest := late
      while alive && (pos < upto || !rest.isEmpty) do
        if pos ≥ upto then pos := rest.head!; rest := rest.tail
        let single := pos ≥ upto
        let isRun (q : Nat) : Option Nat := match p.body[q]!.2 with | .app f .. => h.runs f | _ => none
        let tag := match (isRun pos).map mode with | some .full => 1 | some .skip => 2 | some .stops => 3 | some (.refuse x) => 4 + x | none => if single then 9 else 0
        let key := (v, cur, ptrAddrUnsafe p.tails[pos]!, tag)
        if let some r := memo[key]? then
          match r with
          | some k => cur := some k; pos := if single then upto else pos + pieces[k]!.m
          | none => alive := false
          continue
        let mut s := match cur with | some k => pieces[k]!.st | none => starts[v]!
        let mut (q, acts, t0) := (pos, #[], ← IO.getNumHeartbeats)
        let mut c ← now v
        repeat
          let (i, a) := p.body[q]!
          let mut here : Array Act := #[]
          if let (some j, .app f args _) := (isRun q, a) then
            if mode j != .skip then
              let some I := c.runs.get f | throw (.userError "a run is not listed")
              let k := (runOf h.D j).nArg
              let rope := ropeOf (args.take k).toArray
              let l := Given.finds s.net c.le raws (rope.nodes k args) I.given
              let st ← stock.get
              let mut e := (st.knownAt.getD (keyOf j l) []).find? fun x => st.known[x]!.i == j && st.known[x]!.l.length == l.length && (st.known[x]!.l.zip l).all fun y => y.1.1 == y.2.1 && decide (y.1.2 = y.2.2)
              if e.isNone && grow && I.given.all (·.has s.net c.le raws (rope.nodes k args) l) then
                if let some x := found (enter stock) c.back h.D.consts j l then
                  e ← stock.modifyGet fun s => (some s.known.size, { s with known := s.known.push x, knownAt := s.knownAt.alter (keyOf j l) fun o => some (s.known.size :: o.getD []) })
                  c ← now v
                  t0 ← IO.getNumHeartbeats
              match e with
              | some e' => here := here.push (.run e' (mode j) k rope)
              | none =>
                IO.eprintln s!"run {j} lacks {(toString (repr ((I.given.filter (!·.has s.net c.le raws (rope.nodes k args) l)).take 2))).take 400}"
                alive := false; break
          if let .app f args _ := a then if args.length > 40 && (c.means.get f).any (!·.2.isEmpty) then here := here.push (.wide args.length (ropeOf args.toArray))
          here := here ++ lawActs.getD (ptrAddrUnsafe p.tails[q]!) #[]
          let l := here.toList.map (i, ·)
          match c.through [p.tails[q]!] l s with
          | some t => s := t
          | none => alive := false; break
          acts := acts ++ l
          q := q + 1
          if single || q ≥ upto || cut.contains (ptrAddrUnsafe p.tails[q - 1]!) || (isRun (q - 1)).isSome || (isRun q).isSome || (← IO.getNumHeartbeats) - t0 + 20 * (q - pos) > budget then break
        if alive then
          memo := memo.insert key (some pieces.size)
          pieces := pieces.push ⟨cur, v, g.p, q - 1, q - pos, acts.toList, s⟩
          cur := some (pieces.size - 1); pos := if single then upto else q
        else
          memo := memo.insert key none
          IO.eprintln s!"goal on path {g.p}: try {v} stops at {q} of {upto}: {(toString (repr p.body[q]!)).take 300}"
      if alive && g.ok (← now v) (match cur with | some k => pieces[k]!.st | none => starts[v]!) then won := some (v, cur); break
    let some w := won | throw (.userError s!"goal {ends.size} on path {g.p} fails")
    ends := ends.push w
  return ⟨starts, pieces, ends⟩

/-- Adds to the stock what the paths of u need.  aims gets the means to number atoms. -/
unsafe def gather (stock : IO.Ref Stock) (h : Hunt) (c : Ctx) (lawOk : Law → Bool) (given : List Given) (E : List Bool → Edge.Sym.Env) (u : Edge.Sym.Sum)
    (aims : (Trace.Atom → Option Nat) → Sig (Option Poly) (Option DT) → List (List Bool) × (List Bool → List Node → List Aim)) : IO Unit := do
  let (πs, goals) := aims (enter stock) (sigOf (enter stock) (fetch stock))
  let ws ← πs.toArray.mapM fun π => do
    let some x := (Edge.Sym.whole (E π) u 1000000).bind fun (_, o, s) => closeOut π o s | throw (.userError s!"path {π} fails")
    pure (x.1, x.2.rev, x.2.base)
  let ws := ShareCommon.shareCommon' ws
  discard <| plan stock true h (variants.map c.but).toArray lawOk given ws[0]!.2.2 (ws.map (·.2.1)) (πs.zipIdx.flatMap fun (π, p) => (goals π ws[p]!.1).map (⟨·, p⟩)).toArray 30000

structure Sample where
  hunt : Hunt
  ctx : Ctx
  lawOk : Law → Bool
  given : List Given
  env : List Bool → Edge.Sym.Env
  entry : Edge.Sym.Sum
  aims : (Trace.Atom → Option Nat) → Sig (Option Poly) (Option DT) → List (List Bool) × (List Bool → List Node → List Aim)

unsafe def surveyed (l : List Sample) : Option (Atoms × List Law × List Known) :=
  match unsafeIO do let r ← IO.mkRef {}; l.forM fun x => gather r x.hunt x.ctx x.lawOk x.given x.env x.entry x.aims; let s ← r.get; pure (s.atoms, s.laws.toList, s.known.toList) with
  | .ok x => some x
  | .error e => dbgTrace (toString e) fun _ => none
/-- What the samples need, if they pass -/
@[implemented_by surveyed] opaque survey (l : List Sample) : Option (Atoms × List Law × List Known)

end NistP.Small.Plot
