import LedgerRules.CoreGame
import LedgerRules.GameRun
import LedgerRules.Leak
/-! Pairs of runs of the recursive design on the machine, against the allowed leakage.
    The law of the view is exact over the hidden orders of actions; anchor words and history rows (public functions) are dropped. -/
open LedgerRules LedgerRules.ChainCircuits
def ltS (_ : List (Nat × List Nat)) (a b : Term) : Bool := hash a < hash b
def leakBase0 : Leak := leakOf AllowedLeakage.onCore
def leakA (i : AllowedLeakage.Item) : Leak := leakOf fun j => AllowedLeakage.onCore j || j = i
structure Dial where
  P : Par := { lgE := 1, L := 0, dI := 4, dH := 5, own := false }
  two := true
  K := 12
  leaf := false
def dPk (p : Pack Term) : Doc Term := .bag (p.map fun y => .cons (dBody y.1) (.n y.2.1))
def cut (w : VWit Term U Bool) : VWit Term U Bool :=
  { w with rt := .nil, hr := .nil, sp := .nil, hist := [], pos := w.pos.map fun p => { p with path := p.path.map fun s => (s.1, .nil) } }
def kc (g : Dial) (σ : List (Nat × List Nat)) : Core Term :=
  let o := symOps (ltS σ); let Hs := hGap g.P g.two g.K
  { core o g.P Hs (fun _ => 0) with
    docPack := dPk, docBlk := dl dPk
    job := fun ks ch p ss fee d => (dl (fun | .own (.v x) (.v _ w) => .cons (dFact (.v { x with anc := .nil })) (dVW (cut w))
                                            | .own (.s x) w => if g.leaf then .cons (dFact (.s x)) (dWit w) else .nil | _ => .nil)
      (((prove o g.P Hs (arch o g.P Hs ch) (fun j => (ks (0, j)).nk) p [] fee (ch.length - d)).map (·.2)).getD []), if g.leaf then ss else []) }
inductive M
  | plan (p tip : Nat) (q : IReq Term) (tape : Nat := 0) | press (r : Nat) (to : List Role := []) | prove (r tip fee : Nat) (dp : Nat := 0)
  | job (r tip fee : Nat) | send (v : Nat) (to : Role := .pool) | agg (tip : Nat) (op : AggOp) (a : List Nat) | mine (tip : Nat) (vs : List Nat)
  | credit (a : Acct) (n : NRef) (tip : Nat) | rev (x : Rev) | join (r : Nat) | ask (x : Acct × NRef) (tip : Nat) (pl : Pol)
def M.mv {c : Core Term} (σ : List Nat) : M → Move c
  | .plan p t q tp => .plan p 0 t { q with ins := if σ.isEmpty then q.ins else σ.filterMap (q.ins[·]?) } tp | .press r to => .press r to | .prove r t f d => .prove r 0 t f d [] | .job r t f => .job r t f 0 [.prover 0]
  | .send v to => .send v [to] | .agg t op a => .agg 0 t op a | .mine t vs => .mine t vs | .credit a n t => .credit a n 0 t | .rev x => .reveal x
  | .join r => .join r [] [] σ | .ask x t pl => .ask x.1 x.2 0 t pl [.svc 0]
def accts : List Acct := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)]
def orders (ms : List M) : List (List (Nat × List Nat)) := ms.zipIdx.foldl (fun acc (m, i) => match m with
  | .plan _ _ q 0 => let ids := List.range (q.ins.length + q.outs.length)
      acc.flatMap fun a => (LedgerRules.Obs.perms ids).map fun l => let k := q.ins.length   -- inputs in wire order
        (i + 1, l) :: (i + 2, l.map fun j => if j < k then (l.filter (· < k)).idxOf j else j) :: a
  | _ => acc) [[]]
def hk (a : Array Nat) : UInt64 := a.foldl (fun h x => mixHash (h * 0x9E3779B97F4A7C15) (if x < 2 ^ 63 then hash x else hash (toString x))) 7   -- all limbs
def okS : Ev → String
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ _ ok | .press _ _ ok | .prove _ _ _ _ _ _ _ ok | .agg _ _ _ _ _ ok | .block _ _ _ _ _ _ ok | .credit _ _ _ ok => if ok then "." else "X" | _ => "."
/-- leak key, law of the view, the core's verdicts -/
def law (g : Dial) (L : Leak) (C : List Role) (ms : List M) : UInt64 × List (UInt64 × Float) × String := Id.run do
  let os := orders ms
  let ts := os.map fun σ => Task.spawn fun _ => (run (symEnv accts C (ltS σ)) (World.start (kc g σ)) (ms.zipIdx.map fun (m, i) => m.mv ((σ.lookup (i + 1)).getD []))).map fun w => (hk (viewKey w.view), w.ev.reverse)
  let mut m : Std.HashMap UInt64 Float := {}
  let mut ev : List Ev := []
  for t in ts do match t.get with
    | some (k, e) => m := m.insert k (m.getD k 0 + 1 / os.length.toFloat); ev := e
    | none => return (0, [], "inadmissible")
  return (hk (leakKey (L C ev)), m.toList, String.join (ev.map okS))
def tv (a b : List (UInt64 × Float)) : Float := a.foldl (fun s x => s + max 0 (x.2 - (b.lookup x.1).getD 0)) 0
def A0 : Acct := (0, 0)
def A1 : Acct := (0, 1)
def B0 : Acct := (1, 0)
def B1 : Acct := (1, 1)
def req (ins : List (Acct × NRef)) (outs : List (Acct × Nat × Nat)) (cap : Nat) (chg : Acct) (pub : Int := 0) (coin := 0) (memo := 0) (len := 0) : IReq Term :=
  { ins, outs := outs.map fun x => (.acct x.1, x.2), pub, cap, chg := .acct chg, memo, len, ext := { coin } }
def pay (r tip : Nat) (q : IReq Term) (p : Nat := (q.ins.head?.map (·.1.1)).getD 2) (to : List Role := []) : List M := [.plan p tip q, .join r, .press r to]
def a : Acct × NRef := (A0, .out 0 0)
def a' : Acct × NRef := (A1, .out 0 1)
def b : Acct × NRef := (B0, .out 0 2)
/-- block 1: party 2 deposits three notes of 4; plan 0, pack 0 -/
def st0 : List M := pay 0 0 (req [] [(A0, 4, 0), (A1, 4, 0), (B0, 4, 0)] 0 (2, 0) (-12) 2) ++
  [.prove 0 0 0, .mine 0 [0], .credit A0 a.2 1, .credit A1 a'.2 1, .credit B0 b.2 1]
def empty (f n : Nat) : List M := (List.range n).map fun i => .mine (f + i) []
def cash (x : Acct × NRef) (v : Nat := 4) := req [x] [] v x.1
abbrev Tr := String × Dial × Leak × List Role × List M × List M
def two (f : α → List M) (x y : α) : List M × List M := (st0 ++ f x, st0 ++ f y)
def own : Dial := { P := { ({} : Dial).P with own := true } }
set_option maxRecDepth 4000 in
def traces : List Tr := [
  ("control: whose note is spent", {}, leakBase0, [.pool], two (fun x => pay 1 1 (req [x] [(B1, 3, 0)] 1 x.1) ++ [.prove 1 1 1, .send 1, .mine 1 [1]]) a b),
  ("control: kinds, two keys of one owner, re-signed retry", {}, leakBase0, [.pool], two (fun q => pay 1 1 q ++ [.prove 1 1 1, .send 1, .mine 1 []] ++ pay 2 2 (cash a) ++ [.prove 2 2 0, .send 2])
      (req [a, a'] [] 8 A0) (req [a] [(B1, 3, 0)] 1 A0)),
  ("control: four actions, two cells, payee sees its note", {}, leakBase0, [.pool], two (fun q => pay 1 1 q ++ [.prove 1 1 1, .mine 1 [1], .rev (.note (.out 1 0))])
      (req [a, a'] [(B1, 2, 0), (B0, 2, 0)] 4 A0) (req [a] [(B1, 2, 0), (B0, 1, 0), (A1, 0, 0)] 1 A0)),
  ("control: fee swap by reorg, child re-signed", {}, leakBase0, [.pool], two (fun (x : Nat → (Acct × NRef) × Nat) => pay 1 1 (req [a] [(B1, 1, 0)] 3 A0) ++
      [.prove 1 1 0, .prove 1 1 1, .mine 1 [1], .credit A0 (.chg 1 0) 2] ++ pay 2 2 (cash (x 0).1 (x 0).2) ++ [.prove 2 2 0, .send 3, .mine 1 [2], .credit A0 (.chg 1 1) 3] ++
      pay 3 3 (cash (x 1).1 (x 1).2) ++ [.prove 3 3 0, .send 4]) (fun f => ((A0, .chg 1 f), 3 - f)) (fun _ => (a', 4))),
  ("control: proving keys of two accounts", {}, leakBase0, [], two (fun k => [.rev (.pak A1), .rev (.pak k)]) A0 B0),
  ("control: two jobs, two lanes", {}, leakBase0, [.prover 0], two (fun x => pay 1 1 (cash a') ++ pay 2 1 (cash x) ++ [.job 1 1 0, .job 2 1 0]) a b)]
def trLayout : List Tr := [
  ("own layout: change or second payee", own, leakBase0, [], two (fun k => pay 1 1 (req [a] [(B1, 1, 0), (k, 2, 0)] 1 A0) ++ [.prove 1 1 1, .mine 1 [1]]) A0 B0),
  ("one leaf: two jobs", { leaf := true }, leakBase0, [.prover 0], two (fun x => pay 1 1 (cash a') ++ pay 2 1 (cash x) ++ [.job 1 1 0, .job 2 1 0]) a b),
  ("lane input shown to the prover", {}, leakBase0, [.prover 0], two (fun c => pay 1 1 (req [] [(B1, 1, 0)] 0 B1 (-1) c) ++ [.job 1 1 0]) 4 6),
  ("pooled rows: two old notes or one", { K := 1 }, leakBase0, [.pool], two (fun q => empty 1 4 ++ pay 1 5 q ++ [.prove 1 5 1, .send 1])
      (req [a, a'] [] 8 A0) (req [a] [(B1, 3, 0)] 1 A0)),
  ("reused seed", {}, leakBase0, [.pool], two (fun (x : (Acct × NRef) × Nat) => pay 1 1 (req [a] [(B1, 3, x.2)] 1 A0) ++ [.prove 1 1 1, .send 1] ++
      pay 2 1 (req [x.1] [(B1, 3, x.2)] 1 A0) ++ [.prove 2 1 1, .send 2]) (a, 0) (a', 1)),
  ("window dates the plan for a prover", { P := { ({} : Dial).P with win := 3 } }, leakBase0, [.prover 0], two (fun t => empty 1 4 ++ pay 1 t (cash a) ++ [.job 1 5 0]) 3 5),
  ("clone spends a spent note", {}, leakBase0, [.pool], two (fun x => pay 1 1 (cash a) ++ pay 2 1 (cash a') ++
      [.prove 1 1 0, .prove 2 1 0, .mine 1 [1], .mine 2 [2]] ++ pay 3 3 (cash x) ++ [.prove 3 3 0, .send 3]) a a')]
def trAnchor : List Tr := [
  ("anchor height under empty blocks", { P := { ({} : Dial).P with lgE := 2 } }, leakBase0, [.pool], two (fun d => empty 1 1 ++ pay 1 2 (cash a) ++ [.prove 1 2 0 d, .send 1]) 0 1),
  ("plan shown: one party or two", {}, leakBase0, [], two (fun x => pay 1 1 (cash a') ++ pay 2 1 (cash x) ++ [.rev (.plan 1), .rev (.plan 2)]) a b),
  ("co-signer sees two presses", {}, leakBase0, [.peer 0], two (fun x => pay 1 1 (cash a') 0 [.peer 0] ++ pay 2 1 (cash x) x.1.1 [.peer 0]) a b),
  ("lift then mine, chain only", { P := { ({} : Dial).P with lgE := 2 } }, leakA .ancBlock, [], two (fun d => empty 1 1 ++ pay 1 2 (cash a) ++ [.prove 1 2 0 d, .agg 2 (.lift 0) [1], .mine 2 [2]]) 0 1),
  ("merge order, chain only", {}, leakBase0, [], two (fun l => pay 1 1 (cash a) ++ pay 2 1 (req [a'] [(B1, 1, 0)] 3 A0) ++ pay 3 1 (req [b] [] 3 B0 1) ++
      [.prove 1 1 0, .prove 2 1 0, .prove 3 1 0, .agg 1 .merge l, .mine 1 [4]]) [1, 2, 3] [1, 3, 2]),
  ("no spend, no lane input, fee 0", {}, leakBase0, [.pool], two (fun q => pay 1 1 q 0 ++ [.prove 1 1 0, .send 1]) (req [] [(B1, 0, 0), (B0, 0, 0)] 0 A0) (req [a] [(B1, 4, 0)] 0 A0)),
  ("spent test reads the hidden tip", { P := { ({} : Dial).P with lgE := 2 } }, leakBase0, [.pool], two (fun (d : Nat) => pay 1 1 (cash a) ++ pay 2 1 (req [a] [] 3 A0 1) ++
      [.prove 1 1 0, .mine 1 [1], .prove 2 (1 + d) 0 d, .send 2]) 0 1),
  ("host keys of two addresses", {}, leakBase0, [], two (fun k => [.rev (.host A1), .rev (.host k)]) A0 B0)]
def trChange : List Tr := [
  ("own layout, one change output each: the change note is shown", own, leakBase0, [], two (fun (v : Nat) => pay 1 1 (req [a] [(B1, v, 0), (A0, 3 - v, 0)] 1 A0) ++
      [.prove 1 1 1, .mine 1 [1], .rev (.note (.chg 1 1))]) 1 2),
  ("plan shown: order of the request", {}, leakBase0, [], two (fun l => pay 1 1 (req [a] l 1 A0) ++ [.rev (.plan 1)]) [(B1, 1, 0), (B0, 2, 0)] [(B0, 2, 0), (B1, 1, 0)]),
  ("job for a note spent meanwhile", { P := { ({} : Dial).P with lgE := 2 } }, leakBase0, [.prover 0], two (fun x => pay 1 1 (cash x) ++ pay 2 1 (req [a] [] 3 A0 1) ++
      [.prove 1 1 0, .mine 1 [1], .job 2 2 0]) a a'),
  ("seed shown after a deposit was pressed", {}, leakBase0, [.peer 0], two (fun p => pay 1 1 (req [] [(B1, 1, 0)] 0 B1 (-1) 4) p [.peer 0] ++ [.rev (.seed 3)]) 3 2),
  ("two = false: clone spends a spent note", { two := false }, leakBase0, [.pool], two (fun x => pay 1 1 (cash a) ++ pay 2 1 (cash a') ++
      [.prove 1 1 0, .prove 2 1 0, .mine 1 [1], .mine 2 [2]] ++ pay 3 3 (cash x) ++ [.prove 3 3 0, .send 3]) a a'),
  ("co-signer sees a request on a spent note", {}, leakBase0, [.peer 0], two (fun x => pay 1 1 (cash a) ++ pay 2 1 (cash b) ++
      [.prove 1 1 0, .prove 2 1 0, .mine 1 [1, 2]] ++ pay 3 2 (req [a] [] (4 - x) A0 x) 0 [.peer 0]) 0 1)]
def trRead : List Tr := [
  ("kind of a private read", {}, leakBase0, [.svc 0], two (fun pl => empty 1 4 ++ [.ask a 5 pl]) { lo := 0, hi := 1, mode := 2, birth := true } { lo := 0, hi := 1, mode := 2, decoys := 1 }),
  ("reads show the index of the hidden tip", {}, leakBase0, [.svc 0], two (fun t => empty 1 6 ++ [.ask a t { lo := 0, hi := 1, mode := 2 }]) 5 7),
  ("own layout, child of a fee-swapped change re-proved; change asked as an output", own, leakBase0, [.pool], two (fun (x : Acct × NRef) => pay 1 1 (req [a] [(B1, 0, 0), (A0, 3, 0)] 1 A0) ++
      [.prove 1 1 0, .prove 1 1 1, .mine 1 [1], .credit A0 (.chg 1 0) 2] ++ pay 2 2 (req [x] [] 4 A0) ++ [.prove 2 2 0, .send 3, .mine 1 [2], .prove 2 3 0, .send 4]) (A0, .chg 1 0) a'),
  ("late mining two blocks after proving (L = 1)", { P := { ({} : Dial).P with L := 1 } }, leakBase0, [.pool], two (fun x => pay 1 1 (cash x) ++ [.prove 1 1 0, .send 1] ++ empty 1 2 ++ [.mine 3 [1]]) a b),
  ("job with two inputs", {}, leakBase0, [.prover 0], two (fun l => pay 1 1 (req l [] 8 A0) ++ [.job 1 1 0]) [a, a'] [a', a])]
-- arguments: prefixes of pair names (none: all pairs)
def main (args : List String) : IO Unit := do
  for (nm, g, L, C, x, y) in traces ++ trLayout ++ trAnchor ++ trChange ++ trRead do
    if args.isEmpty || args.any (fun s => nm.startsWith s) then
      let u := law g L C x; let v := law g L C y
      IO.println s!"{nm}: leak {if u.1 = v.1 then "EQUAL" else "differs"}, TV {tv u.2.1 v.2.1}, support {u.2.1.length}/{v.2.1.length}, verdicts {u.2.2.drop 8} | {v.2.2.drop 8}"
      (← IO.getStdout).flush
