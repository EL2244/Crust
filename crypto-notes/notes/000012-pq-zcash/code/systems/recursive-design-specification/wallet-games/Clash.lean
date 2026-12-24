import CallCache
import Plays
/-! The list of calls that std_run names, computed on a play and tested for a clash. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks WalletNet WalletNet.PlanLaws CallCache
/-- drops an entry whose objects are those of an earlier one, by address -/
unsafe def once {α} (k : α → List USize) (l : List α) : List α := (l.foldl (fun (s, r) a => if s.contains (k a) then (s, r) else (s.insert (k a), a :: r)) (({} : Std.HashSet (List USize)), [])).2.reverse
/-- Lst.of, with each object listed once -/
unsafe def objects {P : Prog N} (ms : List (Move P)) : Lst P :=
  let ws := (ms.scanl (fun w m => w.bind (step E · m)) (some {})).filterMap id; let sn := once ([ptrAddrUnsafe ·]) (ws.flatMap (·.snaps))
  ⟨once (fun x => [ptrAddrUnsafe x.1, ptrAddrUnsafe x.2.1, ptrAddrUnsafe x.2.2]) (ws.flatMap fun w => ms.flatMap fun | .mine p b t => (w.chain p).toList.map (·, b, t) | _ => []),
   once (fun x => [.ofNat x.1, ptrAddrUnsafe x.2]) (ws.flatMap (·.recs.flatMap fun r => r.who.toList.map (·, r.q))), (N.gen :: ms.map (·.co)).eraseDups,
   once ([ptrAddrUnsafe ·]) (sn.map (·.st)), once ([ptrAddrUnsafe ·]) (sn.flatMap (·.ln.pub.flatMap fun | (_, _, .net _ _ _ x) => [x] | _ => [])),
   once (fun x => [.ofNat x.1, ptrAddrUnsafe x.2]) (ws.flatMap (·.acts.zipIdx.map Prod.swap))⟩
instance : Hashable OnceLinks.Call := ⟨fun a => mixHash (hash a.ins) (match a with
  | .pool t _ | .lane t _ => hash t | .ek v _ j i => hash (v, j, i) | .lkg a b => hash (a, b) | .kem _ s m => hash (s, m) | .kemD _ k j m _ => hash (k, j, m) | _ => 0)⟩
/-- the events of clash, counted on distinct calls with values val: ill-formed calls, colliding pairs, small values, failed decapsulations, calls on or above a cycle -/
def events (val : OnceLinks.Call → Option W) (cs : List OnceLinks.Call) : List Nat := Id.run do
  let keys := cs.filter fun | .pool u _ => u == DomainTagNumber.ka | .lane u _ => u == 300 | _ => false      -- all that form reads of the list
  let vs := cs.filterMap fun a => (val a).map (a, ·)
  let by' : Std.HashMap W (List OnceLinks.Call) := vs.foldl (fun m (a, v) => m.alter v fun l => a :: l.getD []) {}
  let pairs := by'.fold (fun n _ l => n + (l.flatMap fun a => l.filter fun b => a != b && a.meet b).length) 0
  let mut users : Std.HashMap W (List (OnceLinks.Call × W)) := {}; let mut need : Std.HashMap OnceLinks.Call Nat := {}; let mut todo := []
  for (a, v) in vs do
    let ins := a.ins.eraseDups.filter by'.contains; let n := (ins.map fun x => (by'.getD x []).length).sum
    for x in ins do users := users.alter x fun l => (a, v) :: l.getD []
    need := need.insert a n; if n == 0 then todo := v :: todo
  let mut done := 0
  while !todo.isEmpty do
    let v := todo.head!; todo := todo.tail; done := done + 1
    for (a, u) in users.getD v [] do
      let n := need.getD a 0 - 1; need := need.insert a n; if n == 0 then todo := u :: todo
  return [cs.countP (!·.form S keys), pairs / 2, vs.countP fun (a, v) => a.meet (.lane 0 []) && v.toNat < 2 ^ 128, cs.countP (·.fails S), vs.length - done]
unsafe def clashes (s : String) (st : Bool) (p : Play (wallet st) Unit) : IO Unit := do
  if h : startOk as bs 0 = true then
    let z ← run (wallet st) p
    if 125 < z.ms.length then return      -- the list is a product of the run's blocks, states, requests and random words
    let some w := HushGames.run E z.ms.reverse | return      -- a play that edits the world is not a run
    let Y := objects z.ms.reverse
    let cs := (Std.HashSet.ofList (((set_start (b := b0) h (Standard.ek_ok _)).au au1).allC st E Y).list).toList
    let cut (a : OnceLinks.Call) := (a.val S).map fun v => { v with a := 0, b := 0, c := 1, d := v.d % 2 ^ 16 }
    IO.println s!"  {s}: {flags w}; {z.ms.length} moves, {((mined w.best).filter fun x => !(w.pressed x).isEmpty).length} mined, {cs.length} calls, events {events (·.val S) cs}; on 16-bit values {events cut cs}"; (← IO.getStdout).flush
