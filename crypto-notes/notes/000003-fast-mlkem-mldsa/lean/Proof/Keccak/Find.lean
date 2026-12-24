import Proof.Keccak.Top
import Std.Data.HashMap
/-! # The search for states, summaries and hints (not trusted) -/
namespace PQ.Keccak
open Isa Isa.Sym Std

deriving instance Hashable for Atom
deriving instance Hashable for Term

structure Tables where
  moved : HashMap Nat (Nat × Nat)
  out : HashMap Nat (Nat × Nat)

def tables (_ : Unit) : Tables := Id.run do
  let mut a := {}; let mut b := {}
  for k in [0:25] do
    let m := moved k
    let o := Nat.xor m (Nat.xor (moved (along k 2)) (unit (26 + k) 0))
    for r in [0:64] do
      a := a.insert (rotF m r) (k, r)
      b := b.insert (rotF o r) (k, r)
      if k == 0 then b := b.insert (rotF (Nat.xor o (unit 25 0)) r) (k, r)
  pure ⟨a, b⟩

structure Search where
  P : Trie Desc := .nil
  n : Nat := 0
  next : HashMap Nat Nat := {}
  homes : HashMap Nat (List Nat) := {}
  unset : List Nat := []        -- rounds whose constant is not known yet
  cut : List Nat := []          -- rounds of which a lane was named
  depth : HashMap Nat Nat := {}
  grow : Option Bool := none    -- make rounds as they are needed: with constants that are inputs (true) or those of the standard
  summaries : List (Nat × Summary) := []
  proofs : List (Nat × List Hint × List (Nat × Stmt × List V)) := []
  deriving Inhabited

def Search.push (x : Search) (d : Desc) (follow := true) : Search :=
  let home (l : List Atom) := l.foldl (fun (h : HashMap Nat (List Nat)) a => match a with
    | .n i => h.insert i (h.getD i [] ++ [x.n]) | _ => h) x.homes
  let x' := { x with P := x.P.set x.n d, n := x.n + 1 }
  match d with
  | .load l => { x' with homes := home l }
  | .absorb s l => { x' with homes := home l, next := if follow then x.next.insertIfNew s x.n else x.next }
  | .round s _ => { x' with next := x.next.insertIfNew s x.n, depth := x.depth.insert x.n (x.depth.getD s 0 + 1) }
  | .view s => if s == x.n then x' else { x' with next := x.next.insertIfNew s x.n }

def Search.prog (x : Search) : List Desc := (List.range x.n).map fun i => (x.P.get i).getD default

partial def Search.term (x : Search × HashMap Term Nat) (t : Term) : (Search × HashMap Term Nat) × Nat :=
  match x.2[t]? with
  | some i => (x, i)
  | none =>
    let (x, d) := match t with
      | .load l => (x, Desc.load l)
      | .absorb u l => let (x, s) := term x u; (x, .absorb s l)
      | .round u c => let (x, s) := term x u; (x, .round s c)
    ((x.1.push d, x.2.insert t x.1.n), x.1.n)

/-- The step after state s, made if there is none. -/
def Search.after (x : Search) (s : Nat) : Search × Nat :=
  match x.next[s]?, x.grow with
  | some t, _ => (x, t)
  | none, none => (x.push (.view s), x.n)
  | none, some true => ({ x.push (.round s (.c 0)) with unset := x.n :: x.unset }, x.n)
  | none, some false => (x.push (.round s (.c (Spec.Keccak.roundConstants.getD (x.depth.getD s 0) 0))), x.n)

def Search.stepsAfter (x : Search) (s : Nat) : Search × List Nat :=
  let (x, t) := x.after s
  match x.P.get t with
  | some (.absorb ..) => let (x, u) := x.after t; (x, [u, t])
  | _ => (x, [t])

def Search.candidates (x : Search) (vs : List V) : Search × List Nat :=
  match vs.findSome? fun | .lin t .. => some t | _ => none with
  | some t => (x, [t])
  | none => vs.foldl (init := (x, [])) fun (x, l) v => match v with
    | .nm (.lane s _) .. | .nm (.form s _) .. => let (x, m) := x.stepsAfter s; (x, l ++ m)
    | .nm (.atom (.n i)) .. => (x.homes.getD i []).foldl (init := (x, l)) fun (x, l) s => match x.P.get s with
      | some (.load _) => let (x, m) := x.stepsAfter s; (x, l ++ m ++ [s])
      | _ => (x, l ++ [s])
    | _ => (x, l)

def value (P : Trie Desc) (h : Hint) (E : Trie V) : Stmt → V
  | .op o a b c => opV P h o (valueOf E a) (valueOf E b) (valueOf E c) (sameAtom a b)
  | .cat l => catV P h E l
  | _ => .none

def blank : Hint := ⟨100000, 0, 0, 0, 0, []⟩

def lowest (F : Nat) : Nat := Nat.log2 (F ^^^ (F &&& (F - 1)))

def Search.attempt (x : Search) (T : Tables) (E : Trie V) (s : Stmt) (vs : List V) (t : Nat) : Hint × V := Id.run do
  let fs := vs.filterMap fun v => match toAff x.P t v with | some ([(_, F)], _) => T.moved[F]? | _ => none
  let mut h := { blank with step := t }
  let mut v := value x.P h E s
  if v == .none then
    for (k, r) in fs do
      for (k', r') in fs do
        if r == r' && k' == along k 1 && v == .none then
          h := { h with q := along k 4, r }; v := value x.P h E s
  let .lin _ [(m, F)] _ := v | return (h, v)
  if m != ones then return (h, v)
  let (k, r) := match x.P.get t with
    | some (.round ..) => T.out.getD F (99, 0)
    | _ => (lowest F % 64, lowest F / 64)
  if k == 0 && x.unset.contains t then return (h, v)
  let h' := { h with lane := k + 1, by_ := r }
  let v' := value x.P h' E s
  return if v' == .none then (h, v) else (h', v')

/-- The state of which the word is currently a lane, and its position. -/
partial def Search.place (x : Search) : Name → Option (Nat × Nat)
  | .atom (.n i) => (x.homes.getD i []).findSome? fun s => match x.P.get s with
    | some (.load l) => x.place (.lane s (indexOf (.n i) l 0))
    | _ => none
  | .lane s k => match (x.next[s]?).map fun t => (t, x.P.get t) with
    | some (t, some (.absorb _ l)) => if l.length ≤ k then some (t, k) else some (s, k)
    | _ => some (s, k)
  | _ => none

def asForm (P : Trie Desc) : V → V
  | v@(.lin t l c) =>
    let other := if isRound P t then v else .none
    match l, base P t with
    | [(m, F)], some b =>
      let G := F &&& lanesOnly
      if m != ones then other else if inStep P t b F then .nm (.form b F) 0 c
      else if formIn P t t G == some F then .nm (.form t G) 0 c else other
    | _, _ => other
  | v => v

def Search.stateOf (x : Search) : V → Option Nat
  | .nm (.form s _) .. => some s
  | .nm n .. => (x.place n).map (·.1)
  | _ => none

/-- The states and inputs of a function, from the values at a call. A state that is given is a view of itself. -/
def Search.inputsAt (x : Search) (vs : List V) : List Desc × List V × List Nat :=
  let vs := vs.map (asForm x.P)
  let ss := ((vs.flatMap fun v => match v with
    | .lin t .. => [t, (base x.P t).getD t]
    | _ => (x.stateOf v).toList).eraseDups.toArray.qsort (· < ·)).toList
  let ins := vs.map fun
    | .nm (.form s F) r c => V.nm (.form (ss.idxOf s) F) r c
    | .nm n r c => (match x.place n with | some (s, k) => .nm (.lane (ss.idxOf s) k) r c | none => .none)
    | .lin t l c => .lin (ss.idxOf t) l c
    | _ => .none
  (ss.zipIdx.map fun (s, i) => match x.P.get s with
    | some (.round b c) => if ss.contains b then .round (ss.idxOf b) c else .view i
    | _ => .view i, ins, ss.map (x.depth.getD · 0))

def Search.statesAt (x : Search) (S : Summary) (ns : List Name) (vs : List V) : Search × List Nat := Id.run do
  let mut x := x
  let mut μ : Array Nat := #[]
  for d in S.prog do
    match d with
    | .load _ => μ := μ.push 0
    | .view s =>
      if s < μ.size then μ := μ.push μ[s]! else
        let c := (S.ins.zip vs).filterMap fun
          | (.nm (.lane t _) .., v) | (.nm (.form t _) .., v) => if t == s then x.stateOf (asForm x.P v) else none
          | (.lin t .., .lin u ..) => if base (Trie.ofList S.prog) t == some s then base x.P u else none
          | _ => none
        μ := μ.push (c.foldl max 0)
    | .absorb s _ => let (y, t) := x.after μ[s]!; x := y; μ := μ.push t
    | .round s rc =>
      let (y, t) := x.after μ[s]!
      x := y
      if x.grow.isSome then
        if let .atom a := mapAtom (Trie.ofList ns) rc then
          x := { x with P := x.P.set t (.round μ[s]! a), unset := x.unset.erase t, cut := t :: x.cut }
      μ := μ.push t
  pure (x, μ.toList)

structure Result where
  x : Search
  hints : List Hint
  outs : List V
  lost : List (Nat × Stmt × List V)   -- statements without a value whose operands have one
  deriving Inhabited

mutual
/-- fns gives the functions that are called. -/
partial def Search.walk (x : Search) (T : Tables) (fns : List (Nat × Fn)) (f : Fn) (ins : List V) : Result := Id.run do
  let mut x := x
  let mut E := Trie.ofList ins
  let mut i := f.nIn
  let mut hs := #[]
  let mut lost := #[]
  for s in f.body do
    let vs := s.atoms.map (valueOf E)
    let mut h := blank
    if let .app g args _ := s then
      if (x.summaries.lookup g).isNone then
        if let some fg := fns.lookup g then
          let (S, r) := summarise x T fns fg vs
          x := { x with summaries := (g, S) :: r.x.summaries, proofs := (g, r.hints, r.lost) :: r.x.proofs }
      if let some S := x.summaries.lookup g then
        let (y, μ) := x.statesAt S (bindAll E S.ins args) vs
        x := y; h := { h with states := μ }
        if (callV x.P x.summaries h E g args).isEmpty then
          let want := S.ins.map (mapV (Trie.ofList (bindAll E S.ins args)) (Trie.ofList μ))
          lost := lost.push (i, .app g [] 0, (want.zip vs).flatMap fun (u, v) => if agrees x.P u v then [] else [u, v])
    else if value x.P h E s == .none || (vs.any fun | .lin .. => true | _ => false) then
      let (y, ts) := x.candidates vs
      x := y
      let mut best := (h, V.none)
      for t in ts do
        if best.2 == .none then best := x.attempt T E s vs t
        if best.2 == .none && x.unset.contains t then
          if let some a := vs.findSome? fun | .nm (.atom (.n j)) .. => if x.homes.contains j then none else some (Atom.n j) | _ => none then
            if let some (.round b _) := x.P.get t then
              x := { x with P := x.P.set t (.round b a), unset := x.unset.erase t }
              best := x.attempt T E s vs t
      h := best.1
      if h.lane != 0 then x := { x with cut := h.step :: x.cut }
      if best.2 == .none && !vs.contains .none then lost := lost.push (i, s, vs)
    E := step x.P x.summaries h E i s
    hs := hs.push h
    i := i + s.width
  pure ⟨x, hs.toList, f.outs.map (valueOf E), lost.toList⟩

/-- The summary of f, for calls with values like vs, and its hints. -/
partial def summarise (x : Search) (T : Tables) (fns : List (Nat × Fn)) (f : Fn) (vs : List V) : Summary × Result :=
  let (ds, ins, depths) := x.inputsAt vs
  let go (var : Bool) :=
    let r := (ds.foldl Search.push { grow := some var, summaries := x.summaries, proofs := x.proofs, depth := .ofList (depths.zipIdx.map Prod.swap) }).walk T fns f ins
    let held := (ins ++ r.outs.map (asForm r.x.P)).filterMap (fun | .lin t .. => some t | _ => none) ++ List.range ds.length
    let prog := r.x.prog.zipIdx.map fun | (.round s c, t) => if r.x.cut.contains t || r.x.depth.getD t 0 ≤ 24 && held.contains t then .round s c else .view s | (d, _) => d
    let outs := (r.outs.map (asForm r.x.P)).map fun v => if plainV (Trie.ofList prog) v then v else .none
    (Summary.mk prog ins outs, r)
  go false
end

def named (ids : HashMap Term Nat) : Out → V
  | .word (.c w) c => .c (w ^^^ c)
  | .word a c => .nm (.atom a) 0 c
  | .lane t k => .nm (.lane (ids.getD t 0) k) 0 0

end PQ.Keccak
