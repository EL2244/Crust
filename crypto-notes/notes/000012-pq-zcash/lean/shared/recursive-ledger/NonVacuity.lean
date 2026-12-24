import LedgerRules.VictimSearch
import LedgerRules.EndedSlotOrder
import LedgerRules.DesignLaws
import LedgerRules.SyncServiceNode
/-! Non-vacuity at the standard dials (compiled; hash-consed terms). One scripted run on the node; every game is read at the tip;
    then the same moves on nodes with one function broken, which must lose the named games. -/
open LedgerRules LedgerRules.ChainCircuits
abbrev Tb := IO.Ref (Std.HashMap USize (List (Blk FT) × NonScalar))
unsafe def arU (r : Tb) (P : Par) (H : Hist) (ch : List (Blk FT)) : Arch FT (H.S FT) := match ch with
  | [] => Arch.init oF P H
  | b :: t => unsafeBaseIO do
    if let some x ← r.modifyGet fun m => (m[ptrAddrUnsafe ch]?, m) then return unsafeCast x.2
    let a ← force fun _ => (arU r P H t).push oF P H b
    r.modify (·.insert (ptrAddrUnsafe ch) (ch, unsafeCast a)); return a
@[implemented_by arU] def arM (_ : Tb) (P : Par) (H : Hist) (ch : List (Blk FT)) : Arch FT (H.S FT) := arch oF P H ch
def depositMoves {c : Core FT} (r p t : Nat) : List (Move c) :=
  [.plan p 0 t { ins := [], outs := [(.acct (0, 0), 60, 0), (.acct (1, 0), 30, 0)], pub := -92, cap := 2, chg := .acct (p, 0), memo := r, len := 1, ext := { coin := 512 * r + 2 * p + 1 } } 0,
   .join r [] [], .press r [], .prove r 0 t 1 0 []]
/-- two deposits merged and mined, credits, gap empty blocks, a payment mined on a fork, two open payments, a job; then a hostile block on a third branch -/
def script {c : Core FT} (gap : Nat) : List (Move c) := let t := 1 + gap
  let pay (r p : Nat) (i : NRef) (v : Nat) : List (Move c) :=
    [.plan p 0 t { ins := [((p, 0), i)], outs := [(.acct (1 - p, 0), v - 2, 0)], pub := 0, cap := 2, chg := .acct (p, 0), memo := r } 0, .join r [] [], .press r [], .prove r 0 t 1 0 []]
  depositMoves 0 0 0 ++ depositMoves 1 1 0 ++ [.agg 0 0 .merge [0, 1], .send 2 [.pool], .mine 0 [2]] ++
  [.credit (0, 0) (.out 0 0) 0 1, .credit (1, 0) (.out 0 1) 0 1, .credit (0, 0) (.out 1 0) 0 1, .credit (1, 0) (.out 1 1) 0 1] ++
  (List.range gap).map (fun i => .mine (1 + i) []) ++ pay 2 0 (.out 0 0) 60 ++ pay 3 1 (.out 0 1) 30 ++ pay 4 0 (.out 1 0) 60 ++
  [.job 3 t 2 0 [.prover 0], .mine t [], .mine t [3], .credit (1, 0) (.out 2 0) 0 (t + 2)]
/-- the coalition deposits its own coin in a block of its own above t -/
def evil {c : Core FT} (w : World c) (t : Nat) : Option (Move c) := do
  let n ← w.nodes[t]?; let ks (_ : Acct) := c.pak (adv 0) 0; let x := c.pk (ks (0, 0))
  let p ← c.join (← c.part ks c.disk0 n.chain ⟨[], [(x, 5, adv 1)], -5, 0, x, [], { coin := 2 }⟩ fun i => adv (9 + i)).1 [] [0]
  let r ← c.prove ks c.disk0 n.chain p [] [] 0 0 fun i => adv (99 + i)
  pure (.forge t (c.mkBlk n.chain [r.1]) r.2.1)
def play (nm : String) (c : Core FT) (E : Env FT) (gap : Nat) (gs : List Game) : IO Unit := do
  let go (w : World c) (ms : List (Move c)) := ms.foldl (fun w m => (step E w m).getD w) w
  let w := go (World.start c) (script gap); let w := go w (evil w (1 + gap)).toList
  let tips := w.nodes.zipIdx.filter fun x => if gap > 99 then x.2 > gap + 2 else x.2 ≤ 1 || x.2 > gap
  for mde in [Mode.fresh, .any] do
    let won := gs.filter fun g => tips.any fun (n, t) => winAt E w t n g
    let some n := w.nodes.getLast? | return
    IO.println s!"{nm} {repr mde}: Params {Params c}, fair {fair mde w}, moves {w.t}, nodes {w.nodes.length}, hostile tip {!n.clean}, blocks {n.chain.length}, epoch {tagEpoch c n}, txs {n.exec.length}, held {(held w n).length}, swept {((held w n).filter fun y => sweep E w y.1 y.2.1 (w.nodes.length - 1) 0).length}, A wins {won.map fun g => ((toString (repr g)).splitOn ".").getLast!}"
    (← IO.getStdout).flush
-- arguments: history slot (0 gap files, 1 4-ary files, 2 the same with ends), core, empty blocks, history rows (Params asks 16384), first game, number of games
def main (a : List String) : IO Unit := do
  let nat (i : Nat) := (a[i]?.bind (·.toNat?)).getD 0
  let P := Par.stdFour; let gap := nat 2
  let H := match nat 0 with | 0 => hGap P false (nat 3) | 1 => hQuad P false false 13 8 (nat 3) | _ => (hQuad P false false 13 8 (nat 3)).ended
  let E : Env FT := env (← IO.mkRef [], ← IO.mkRef {}, true)
  let ar := arM (← IO.mkRef {}) P H; let v := coreV oF P true H (fun _ => 0) ar
  let c := match nat 1 with      -- 0 node, 1 no parts, 2 node with neither reads nor service (own files), 3 no parts, service
    | 0 => prof oF v none | 1 => v | 2 => { prof oF v none with want := fun _ => [] } | _ => coreL oF P true H (fun _ => 0) ar
  let gs := if gap > 99 && nat 5 == 0 then [Game.balance, .oneSpend, .supply, .phantom, .authority, .once, .graft, .twin, .refee, .spend, .burn, .receive, .survive, .agg, .deleg, .order] else Game.all
  if nat 5 > 0 then return ← play s!"node {repr ((gs.drop (nat 4)).take (nat 5))}" c E gap ((gs.drop (nat 4)).take (nat 5))
  play "node" c E gap gs
  if gap > 99 then return
  let late (ch : List c.Blk) := ch.length > gap + 1
  play "no accept late" { c with accept := fun k d ch b x => if late ch then (false, d) else c.accept k d ch b x } E gap gs
  play "no prove late" { c with prove := fun k d ch p s h f dp co => if late ch then none else c.prove k d ch p s h f dp co } E gap gs
  play "fee 0 refused" { c with prove := fun k d ch p s h f dp co => if f == 0 then none else c.prove k d ch p s h f dp co } E gap gs
  play "no part of 60" { c with part := fun k d ch q co => if q.outs.any (·.2.1 == 58) then none else c.part k d ch q co } E gap gs
  play "no cut" { c with agg := fun ch op ks co => if op == .cut then none else c.agg ch op ks co } E gap gs
  play "miner drops late" { c with mkBlk := fun ch ks => c.mkBlk ch (if late ch then ks ++ ks else ks) } E gap gs
  play "empty job" { c with job := fun _ _ _ _ _ _ => (.nil, []) } E gap gs
  play "fee misread" { c with head := fun t => { c.head t with fee := (c.head t).fee + 1 } } E gap gs
  play "one class" { c with cls := fun _ => zero oF } E gap gs
  play "pub misread" { c with head := fun t => { c.head t with pub := 0 } } E gap gs
  play "no outs" { c with moves := fun b l t => { c.moves b l t with outs := [] } } E gap gs
  play "one txid" { c with head := fun t => { c.head t with txid := zero oF }, sign := fun s q => (c.sign s q).map fun x => ({ x.1 with txid := zero oF }, x.2) } E gap gs
  play "txid misread" { c with head := fun t => if (c.head t).ext.coin == 0 then { c.head t with txid := oF.H 0 [(c.head t).txid] } else c.head t } E gap gs
  play "fat state" { c with docSt := fun s => .cons (c.docSt s) (.ws (List.replicate 9999 (zero oF))) } E gap gs
  play "one key" { c with sk := fun _ _ => zero oF } E gap gs
  play "turned" { c with docPK := fun k => .bag [c.docPK k, .w (adv 1), .w (adv 2), .w (adv 1)] } E gap gs
