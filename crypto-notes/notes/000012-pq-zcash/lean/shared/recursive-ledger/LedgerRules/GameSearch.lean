import LedgerRules.GameWin
/-! Small-scope exhaustive search. Test harness, not part of the definitions. -/
namespace LedgerRules
/-- Free terms with a cached 64-bit digest; equality is decided on the digest (test use only). -/
inductive FT | mk (h : UInt64) (kind : Nat) (args : List FT)
def FT.h : FT → UInt64 | .mk h _ _ => h
unsafe def FT.decImpl (a b : FT) : Decidable (a = b) := unsafeCast (a.h == b.h)
instance (a b : FT) : Nonempty (Decidable (a = b)) := ⟨Classical.propDecidable _⟩
@[implemented_by FT.decImpl] opaque FT.dec (a b : FT) : Decidable (a = b)
instance : DecidableEq FT := FT.dec
def mix (a b : UInt64) : UInt64 :=
  let x : UInt64 := (a ^^^ (b + (0x9E3779B97F4A7C15 : UInt64) + (a <<< (6 : UInt64)) + (a >>> (2 : UInt64)))) * (0xBF58476D1CE4E5B9 : UInt64)
  let x : UInt64 := (x ^^^ (x >>> (29 : UInt64))) * (0x94D049BB133111EB : UInt64)
  x ^^^ (x >>> (32 : UInt64))
def FT.atom (kind a b c : Nat) : FT := .mk (mix (mix (mix 77 a.toUInt64) b.toUInt64) c.toUInt64) kind []
partial def FT.known (K : List FT) : FT → Bool
  | t@(.mk _ k as) => k == 0 || K.contains t || (k == 2 && as.all (FT.known K))
def ftOps : Ops FT :=
  { H := fun t xs => .mk (xs.foldl (fun a x => mix a x.h) (mix 1 t.toUInt64)) 2 xs,
    num := fun k => .mk ((List.range (1 + k.natAbs.log2 / 64)).foldl (fun a i => mix a (k.natAbs >>> (64 * i)).toUInt64) (if k < 0 then 3 else 4)) 0 [], lt := fun a b => a.h < b.h }
def ftEnv (accts : List Acct) (roles : List Role) : Env FT :=
  { seed := .atom 1 1 0, coin := .atom 1 2, memo := .atom 1 3, nseed := .atom 1 4 0, accts, roles, knows := FT.known, lt := ftOps.lt, pub := fun x => ftOps.H 0 [x] }

/-- What the coalition is in a scenario, and the scope. -/
structure Scn where
  name : String
  depth : Nat
  pak := false      -- holds the proving key of account (0,0)
  host := false     -- holds all proving keys of party 0, sees its plans, may press
  job := false      -- delegated prover
  seeds := false    -- named note seeds, known to the coalition's payee
  tape := false     -- replayed coins
  fork := 1         -- tips tried: the newest block and fork - 1 ancestors
  notes := 1        -- notes paid to (0,0) and credited before the search starts
  honest := true    -- honest payments in the alphabet
  rich := false     -- more requests
  merge := false
  raw := false      -- plans are shown before the press
  sync := false     -- sync sessions, honest and hostile

variable {W : Type} [DecidableEq W] {c : Core W} (E : Env W)
abbrev Macro (c : Core W) := String × List (Move c)
def tips (S : Scn) (w : World c) : List Nat := ((w.nodes.getLast?.map (·.path)).getD []).take S.fork
def lastDisk (w : World c) (p : Nat) : List Nat := [0, (diskIds w p).getLast?.getD 0].eraseDups
/-- honest moves, the same for every core; own: a payment key of the coalition -/
def honestMoves (S : Scn) (own : W) (w : World c) : List (Macro c) :=
  let r := w.plans.length
  let v := w.packs.length
  let tail (d t f dp : Nat) (r : Nat) : List (Move c) := [.prove r d t f dp [], .send v [.pool]]
  let leak (t : Nat) : List (Move c) := (if S.host then [.reveal (.plan r)] else []) ++ (if S.job then [.job r t 0 0 [.prover 0]] else [])
  (tips S w).flatMap fun t => match w.nodes[t]? with
  | none => []
  | some n =>
    let hs := ((held w n).map fun y => (y.1, y.2.1)).eraseDups
    let rf (m : c.Note) : NRef := (nm E w m).ref.getD (.got 99)
    let sd := if S.seeds then 1 else 0
    let reqs : List (String × Nat × IReq W) := (hs.flatMap fun (a, m) =>
      let i := [(a, rf m)]
      let x := c.value m
      let cap := min x 1
      [(s!"pay n{(nm E w m).id} to B", a.1, { ins := i, outs := [(.acct (1, 0), x - cap, sd)], pub := 0, cap, chg := .acct a, memo := r, len := 1 }),
       (s!"pay n{(nm E w m).id} to X", a.1, { ins := i, outs := [(.word own, x - cap, sd)], pub := 0, cap, chg := .acct a, memo := r, len := 1 })] ++
      (if S.rich then [(s!"cash n{(nm E w m).id}", a.1, { ins := i, outs := [], pub := (x - cap : Nat), cap, chg := .acct (a.1, 0), ext := {till := n.chain.length + 1} })] else [])) ++
      (if S.rich then [("deposit B to A", 1, { ins := [], outs := [(.acct (0, 0), 1, sd)], pub := -2, cap := 1, chg := .acct (1, 0), memo := r, len := 1, ext := {coin := 3} })] else []) ++
      (match hs.filter (·.1.1 == 0) with
        | [x, y] => if S.rich then [("pay both to B", 0, { ins := [x, y].map fun z => (z.1, rf z.2), outs := [(.acct (1, 0), c.value x.2 + c.value y.2, 0)], pub := 0, cap := 0, chg := .acct x.1 })] else []
        | _ => [])
    let tapes := if S.tape then 0 :: ((w.ev.reverse.zipIdx.filterMap fun | (.plan .., i) => some (i + 2) | _ => none).take 1) else [0]
    [(s!"empty@{t}", [Move.mine t []])] ++
    (if S.sync && w.asks.length < 2 then hs.flatMap fun (a, m) => [(0, 1), (1, 2), (1, 3)].map fun (lo, hi) => (s!"sync n{(nm E w m).id} {lo}..{hi} @{t}",
      [Move.ask a (rf m) 0 t { lo, hi, birth := true } [.svc 0], .serve w.asks.length ((lastDisk w a.1).getLast?.getD 0) t]) else []) ++
    (if !S.honest || r ≥ 3 then [] else reqs.flatMap fun (s, p, q) => (lastDisk w p).flatMap fun d => tapes.map fun tp =>
      (s!"{s} d{d} tape{tp} @{t}", if S.raw then [Move.plan p d t q tp, .join r [] [], .reveal (.plan r)] else
        [Move.plan p d t q tp, .join r [] [], .press r []] ++ leak t ++ tail d t q.cap 0 r)) ++
    (if S.raw then (s!"free plan @{t}", [Move.plan 1 0 t { ins := [], outs := [(.acct (0, 0), 1, 0)], pub := -2, cap := 1, chg := .acct (1, 0), ext := { coin := 8 } } 0,
      .join r [] [], .reveal (.plan r)]) :: (List.range r).map fun i => (s!"press r{i}", [Move.press i []]) else []) ++
    (w.planL.flatMap fun (x, i) => if v ≥ 4 then [] else ([(0, 0), (x.req.cap, 0), (x.req.cap, 1)].eraseDups.map fun (f, dp) =>
      (s!"prove r{i} fee{f} depth{dp} @{t}", tail 0 t f dp i))) ++
    ((List.range v).map fun i => (s!"mine v{i} @{t}", [Move.mine t [i]])) ++
    (if S.merge then (List.range v).flatMap fun i => (List.range i).flatMap fun j => [(s!"mine v{j} v{i} @{t}", [Move.mine t [j, i]]),
      (s!"merge v{j} v{i} @{t}", [.agg 0 t (.lift 0) [j], .agg 0 t (.lift 0) [i], .agg 0 t .merge [v, v + 1], .send (v + 2) [.pool]])] else []) ++
    (E.accts.flatMap fun a => ((inboxAt w a.1 n).eraseDups.filter fun x => x.1 == a && !hs.contains x).flatMap fun x =>
      (lastDisk w a.1).map fun d => (s!"credit n{(nm E w x.2).id} d{d} @{t}", [Move.credit a (rf x.2) d t]))

def okEv : Ev → Bool
  | .block _ _ _ _ _ _ ok => ok | .credit _ _ _ ok => ok | .prove _ _ _ _ _ _ _ ok => ok | .agg _ _ _ _ _ ok => ok | _ => true
structure Found where
  states : Nat := 0
  hits : List (Game × Mode × List String) := []
def Found.add (f : Found) (g : Game) (mde : Mode) (p : List String) : Found :=
  match f.hits.find? fun x => x.1 == g && x.2.1 == mde with
  | some x => if x.2.2.length ≤ p.length then f else { f with hits := (g, mde, p) :: f.hits.filter fun x => !(x.1 == g && x.2.1 == mde) }
  | none => { f with hits := (g, mde, p) :: f.hits }
def check (gs : List Game) (old w : World c) (p : List String) (f : Found) : Found :=
  let ns := if w.nodes.length > old.nodes.length && w.plans.length == old.plans.length then
      w.nodes.zipIdx.filter fun x => x.2 == 0 || x.2 ≥ old.nodes.length else w.nodes.zipIdx
  gs.foldl (fun f g => if ns.any fun (n, t) => winAt E w t n g then
      let f := f.add g .any p
      if win .fresh E w g then f.add g .fresh p else f else f) { f with states := f.states + 1 }
partial def dfs (gs : List Game) (gen : World c → List (Macro c)) (d : Nat) (w : World c) (p : List String) (f : Found) : Found :=
  if d == 0 then f else (gen w).foldl (fun f (s, ms) => match run E w ms with
    | none => f
    | some w' => if (w'.ev.take (w'.t - w.t)).all (fun e => okEv e || match e with | .credit .. => ms.length > 1 | _ => false) then
        dfs gs gen (d - 1) w' (s :: p) (check E gs w w' (s :: p) f) else check E [.pay, .faithful] w w' (s :: p) f) f
def Found.join (a b : Found) : Found := b.hits.foldl (fun f x => f.add x.1 x.2.1 x.2.2) { a with states := a.states + b.states }
/-- two levels in turn, the rest in parallel -/
def search (gs : List Game) (gen : World c → List (Macro c)) (d : Nat) (w : World c) : Found :=
  let lvl (x : World c × List String) := (gen x.1).filterMap fun (s, ms) => (run E x.1 ms).bind fun w' =>
    if (w'.ev.take (w'.t - x.1.t)).all (fun e => okEv e || match e with | .credit .. => ms.length > 1 | _ => false) then some (w', s :: x.2) else none
  if d ≤ 2 then dfs E gs gen d w [] {} else
  let ts := ((lvl (w, [])).flatMap lvl).map fun x => Task.spawn fun _ => dfs E gs gen (d - 2) x.1 x.2 {}
  ts.foldl (fun f t => f.join t.get) (dfs E gs gen 2 w [] (check E gs (World.start c) w [] {}))
def Found.show (f : Found) : String :=
  s!"states {f.states}" ++ String.join (Game.all.flatMap fun g => [Mode.fresh, Mode.any].filterMap fun mde =>
    (f.hits.find? fun x => x.1 == g && x.2.1 == mde).bind fun x =>
      if mde == .any && f.hits.any (fun y => y.1 == g && y.2.1 == .fresh) then none else
      some s!"\n    {repr g} {repr mde}: {"; ".intercalate x.2.2.reverse}")
def accts3 : List Acct := [(0, 0), (0, 1), (1, 0)]
def opening (S : Scn) : List (Move c) := accts3.map (fun a => .reveal (.pk a)) ++ (if S.pak then [.reveal (.pak (0, 0))] else []) ++
  (if S.host then [.reveal (.host (0, 0)), .reveal (.host (0, 1))] else []) ++ (if S.seeds then [.reveal (.nseed 0)] else [])
end LedgerRules
