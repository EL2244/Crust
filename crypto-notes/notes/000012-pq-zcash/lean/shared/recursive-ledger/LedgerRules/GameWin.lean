import LedgerRules.GameRun
/-! Win conditions. A core meets game g in a mode if no admissible run ends in a world that wins. -/
namespace LedgerRules
/-- The runs that are played. fresh: coins are fresh and a named note seed is mined once a branch. any: coins and note seeds may repeat. -/
inductive Mode | fresh | any deriving DecidableEq, Repr
inductive Game
  | balance | oneSpend | supply | phantom | authority | once | nm | graft | faithful | pay | spend | burn | receive
  | survive | roadblock | reprove | bump | stateless | prune | agg | twin | canon | deleg | order | key | sync | refee | refork | delegAll | syncList
  deriving DecidableEq, Repr
def Game.all : List Game := [.balance, .oneSpend, .supply, .phantom, .authority, .once, .nm, .graft, .faithful, .pay, .spend,
  .burn, .receive, .survive, .roadblock, .reprove, .bump, .stateless, .prune, .agg, .twin, .canon, .deleg, .order, .key, .sync, .refee, .refork, .delegAll, .syncList]
def Game.classI : Game → Bool
  | .balance | .oneSpend | .supply | .phantom | .authority | .nm | .faithful | .prune | .canon => true | _ => false
/-- the soft games -/
def Game.soft : Game → Bool | .order | .delegAll | .refork | .syncList => true | _ => false

/-- these ask nothing of capacity, so they run on past the declared life -/
def Game.ever : Game → Bool | .once | .graft | .refee | .twin | .stateless => true | _ => false

/-- multiset difference; none if xs is not contained in l -/
def take? [BEq α] (l xs : List α) : Option (List α) := xs.foldlM (fun l x => if l.contains x then some (l.erase x) else none) l
def same [BEq α] (a b : List α) : Bool := (take? a b).any (·.isEmpty)

variable {W : Type} [DecidableEq W] {c : Core W} (mde : Mode) (E : Env W) (w : World c)
def total (ns : List c.Note) : Int := (ns.map fun n => (c.value n : Int)).sum
def totalS (ns : List (W × Nat)) : Int := (ns.map fun n => (n.2 : Int)).sum
/-- notes made and not spent; none if a spend has no making left -/
def live (xs : List (Exec c)) : Option (List (W × Nat)) :=
  xs.foldlM (fun l x => (take? l (x.mv.ins.map sv)).map (· ++ x.mv.outs ++ x.mv.chg)) []
def honestAcct (n : c.Note) : Option Acct := (acctOf c E (c.owner n)).filter fun a => !w.bad.contains a.1
def after (n : Node c) (u : Nat) : List (Exec c) := n.exec.filter (·.node > u)
def fresh (n : Node c) : List (Exec c) := n.exec.filter fun x => n.path.head? == some x.node
/-- credits on this branch whose note no later transaction spends -/
def held (n : Node c) : List (Acct × c.Note × Nat) := w.credits.filter fun y =>
  !w.bad.contains y.1.1 && c.value y.2.1 > 0 && n.path.contains y.2.2 && (after n y.2.2).all fun x => !x.mv.ins.contains y.2.1
def planAt (x : Exec c) : Option (PlanRec c) := (planOf w x.head.txid).bind w.plan?
def seedsOn (n : Node c) : List Nat := n.exec.flatMap fun x => (plansOf w x.head.txid).flatMap (·.1.seeds)
def taped : Bool := w.ev.any fun | .plan _ _ _ _ _ _ _ _ _ _ _ _ tape _ => tape != 0 | _ => false
/-- declared life, in blocks -/
def life (c : Core W) : Nat := c.E * (c.maxEpoch - 1)
/-- Requests stay inside the declared caps, which count as at least the floors of Params. In mode fresh, coins are fresh
    and a named note seed is mined once a branch. -/
def fair0 : Bool := (w.ev.all fun
    | .plan _ _ _ i o pub cap _ _ len x .. => i.length + o.length ≤ max c.maxActs 64 && len ≤ max c.maxMemo 64 && x.coin + x.till < 2 ^ 32 &&
        pub.natAbs + cap + (o.map (·.2.1)).sum ≤ max c.maxValue 2100000000000000
    | .deliver _ n _ => n.value ≤ max c.maxValue 2100000000000000 | _ => true) &&
  (mde == .any || (!taped w && w.nodes.all fun n => (seedsOn w n).eraseDups.length == (seedsOn w n).length))
/-- and chains inside the declared life; a core that declares under 2^24 blocks is played to 2^24 -/
def fair : Bool := fair0 mde w && w.nodes.all fun n => n.chain.length < max (life c) (2 ^ 24)

/-- the coalition was shown the openings of plan i -/
def opened (i : Nat) : Bool := w.ev.any fun
  | .job j _ _ _ to | .press j to _ | .part j to => j == i && sees E to | .reveal (.plan j) => j == i | _ => false
def pos (l : List (W × Nat)) := l.filter (·.2 > 0)
/-- the transaction does what the display says -/
def agrees (x : Exec c) (D : Display c.Note W) : Bool :=
  let f := x.head.fee
  D.txid == x.head.txid && D.pub == x.head.pub && D.memo == x.head.memo && D.ext == x.head.ext && D.last.all (x.epoch ≤ ·) &&
  total D.ins == total D.outs + total D.chg.toList + D.net &&
  (match D.chg with
    | some k => f ≤ D.cap && c.owner (c.atFee k f) == c.owner k && c.value (c.atFee k f) + f == c.value k &&
        pos x.mv.chg == pos [sv (c.atFee k f)]
    | none => D.rest > 0) &&
  (take? x.mv.ins D.ins).any fun i => (take? x.mv.outs ((D.outs ++ D.conds).map sv)).any fun k => i.length + (pos k).length ≤ D.rest
def subs : List α → List (List α) | [] => [[]] | a :: r => subs r ++ (subs r).map (a :: ·)
/-- presses of honest owners cover every honest input and coin of x; inputs, paid outputs and change count once -/
def approved (x : Exec c) : Bool :=
  let need := x.mv.ins.filterMap fun m => (honestAcct E w m).map fun a => (a.1, m)
  (subs (w.presses.filter fun y => agrees x y.2)).any fun Ds =>
    (take? (Ds.flatMap fun y => y.2.ins.map fun m => (y.1, m)) need).isSome && (x.head.ext.coin % 2 == 0 || Ds.any fun y => y.1 == coinOwner x.head.ext.coin) &&
    (take? x.mv.ins (Ds.flatMap (·.2.ins))).isSome && (take? x.mv.outs (Ds.flatMap fun y => y.2.outs.map sv)).isSome &&
    (Ds.filter fun y => total y.2.chg.toList > 0).length ≤ 1 &&
    Ds.all fun y => (Ds.filter fun z => z.1 == y.1 && z.2.net > 0).length ≤ 1
/-- payees and amounts, with all that goes to key k summed -/
def split (k : W) (l : List (W × Nat)) : List (W × Nat) × Nat := ((pos l).filter (·.1 != k), ((l.filter (·.1 == k)).map (·.2)).sum)
def allNotes : List c.Note := w.names.filterMap (·.note) ++ w.inbox.map (·.2.1) ++ w.nodes.flatMap (fun n => (fresh n).flatMap (·.mv.ins)) ++
  w.presses.flatMap fun x => x.2.ins ++ x.2.outs ++ x.2.conds ++ x.2.chg.toList

def tryMine (t : Nat) (vs : List Nat) : Option (Node c) := do
  let w' ← step E w (.mine t vs)
  guard (w'.nodes.length > w.nodes.length)
  w'.nodes.getLast?
/-- From seed, disk d and public data, in one honest block: accept and cash out note m above block t.
    only = some ws: plan and proof steps use no word beyond keys, note, coins, ws and what a pruned node holds. -/
def sweep (a : Acct) (m : c.Note) (t d : Nat) (only : Option (List W) := none) : Bool := Option.isSome do
  let n ← w.nodes[t]?
  guard (c.accept (keys c E a.1) (diskOf w a.1 d).1 n.chain (inboxAt w a.1 n) (a, m)).1
  let w := { w with got := w.got ++ [m] }
  let r := w.plans.length
  let w' ← run E w [.plan a.1 d t { ins := [(a, .got (w.got.length - 1))], outs := [], pub := c.value m, cap := 0, chg := .acct a } 0,
    .join r [] [], .press r [], .prove r d t 0 0 []]
  let b ← tryMine E w' t [w.packs.length]
  guard (only.all fun ws => (w'.plan? r).any fun x => (w.nodes[t]?).any fun n =>
    let k := ws ++ pruned c n ++ (c.docNote m).words ++ (c.docPK (keys c E a.1 a)).words ++ (docSigs x.sigs).words ++
      [w.t, w'.t - 1].flatMap fun s => (List.range 64).map (E.coin s)
    can E k (c.docPlan x.plan) && (c.prove (keys c E a.1) (diskOf w a.1 d).1 n.chain x.plan x.sigs [] 0 0 (E.coin (w'.t - 1))).any fun y =>
      (runSteps E w' (some k) w'.log (diskOf w a.1 d).2 y.2.1).isSome)
  guard ((fresh b).any fun x => x.mv.ins == [m] && x.head.pub == c.value m)
/-- held notes that could be swept below this block (or were credited here) and cannot be swept above it -/
def lost (t : Nat) (n : Node c) : List (Acct × c.Note × Nat) := (held w n).filter fun y =>
  !sweep E w y.1 y.2.1 t 0 && (y.2.2 == t || (n.path[1]?).any fun u => sweep E w y.1 y.2.1 u 0)
def byStranger (t : Nat) (n : Node c) (y : Acct × c.Note × Nat) : Bool := y.2.2 != t && !n.clean &&
  (fresh n).all fun x => x.mv.ins.all fun m => (acctOf c E (c.owner m)).all (·.1 != y.1.1)
/-- nothing that the owner, the deadline or the payment protocol did stands against plan r above n -/
def due (r : PlanRec c) (n : Node c) : Bool := !w.bad.contains r.p && !r.mixed && !taped w &&
  (c.keep.all fun k => (w.nodes[r.tip]?).any fun u => nextEpoch c n ≤ epochAt c u + k) &&
  !((r.txid.toList.flatMap (plansOf w)).any fun (_, i) => (after n r.tip).any fun x => !x.planned &&
    (w.ev.contains (.reveal (.plan i)) || opened E w i && w.presses.any fun y => y.1 == r.p && y.2.txid == x.head.txid)) &&
  (r.req.ext.till == 0 || n.chain.length ≤ r.req.ext.till) && r.seeds.all (!(seedsOn w n).contains ·) && r.seeds.eraseDups == r.seeds &&
  n.exec.all fun x => some x.head.txid != r.txid && (r.req.ext.coin == 0 || x.head.ext.coin != r.req.ext.coin)
/-- honest versions and aggregates, valid when made, now refused above block t inside their life -/
def voided (t : Nat) (n : Node c) : List (PackRec c) := (w.packL.filter fun (k, v) =>
  k.hon && ((k.anchor :: k.was).all fun i => n.path.contains i &&
    (w.nodes[i]?).any fun a => n.chain.length + c.early < (tagEpoch c a + 2) * c.E) &&
  ((tryMine E w k.tip [v]).any fun b => (fresh b).all fun y => y.planned && (plansOf w y.head.txid).all (due E w ·.1 n) &&
    (after n (k.was.foldl min k.anchor)).all fun x => y.mv.ins.all (!x.mv.ins.contains ·)) && (tryMine E w t [v]).isNone).map (·.1)
def allClean (n : Node c) (u : Nat) : Bool := n.path.all fun i => i ≤ u || (w.nodes[i]?).all (·.clean)
/-- one index for each distinct disk that p ever wrote, and the empty disk -/
def diskIds (p : Nat) : List Nat := (List.range ((w.disks.filter (·.1 == p)).length + 1)).filter fun d =>
  (List.range d).all fun e => c.docDisk (diskOf w p e).1 != c.docDisk (diskOf w p d).1
/-- an approved plain plan whose inputs stand where they stood cannot be proved and mined above t, at a fee in fs,
    on a live anchor at or above the credits -/
def stalled (reborn : Bool) (fs : Nat → List Nat) (t : Nat) (n : Node c) : Bool := w.planL.any fun (r, i) =>
  r.alone && r.txid.isSome && (r.req.ext.coin % 2 == 0 || !(approval r).isEmpty) && due E w r n &&
  n.path.zipIdx.any fun (an, dp) => ((w.nodes[an]?).any fun a => dp == 0 || n.chain.length + c.early < (tagEpoch c a + 2) * c.E) &&
  (r.req.ins.all fun x => (held w n).any fun y => y.2.1 == x.2 && y.2.2 ≤ an && (reborn || (w.nodes[r.tip]?).any (·.path.contains y.2.2))) &&
  (fs r.req.cap).any fun f => (r.req.ext.coin != 0 || r.req.pub + f ≥ 0) && (diskIds w r.p).any fun d =>
    !((step E w (.prove i d t f dp [])).bind fun w' => tryMine E w' t [w.packs.length]).any fun b =>
      (fresh b).any fun x => some x.head.txid == r.txid && x.head.fee == f
def bodies (v : Nat) : List (Doc W) := ((w.pack? v).map fun k => (c.packTxs k.pack).map c.docTx).getD []
/-- d adds to the bodies at most 16 words that they do not give, two numbers a body, and stays linear -/
def slim (d : Doc W) (all : List (Doc W)) : Bool := let ws := all.flatMap (·.words)
  (d.words.filter (!E.knows ws ·)).eraseDups.length ≤ 16 && d.words.length ≤ c.bound.1 + c.bound.2 * ws.length &&
  d.size + ws.length ≤ c.bound.1 + d.words.length + (all.map (2 + ·.size)).sum
/-- a stranger lifts, merges and cuts packs u, v above t, also after v has landed; bodies stay, results are valid -/
def aggOk (t u v dp : Nat) : Bool :=
  let k := w.packs.length
  let t' := w.nodes.length
  (run E w [.agg 0 t (.lift dp) [u], .agg 0 t (.lift dp) [v], .agg 0 t .merge [k, k + 1], .agg 0 t .cut [k + 2, k + 1],
      .mine t [v], .agg 0 t' .cut [k + 2, k + 1]]).any fun w' =>
    let all := bodies w' (k + 2)
    same all (bodies w u ++ bodies w v) && same (bodies w' (k + 3)) (bodies w u) &&
    ((w'.pack? (k + 2)).any fun m => slim (c := c) E (c.docPack m.pack) all) &&
    ((tryMine E w' t [k + 2]).any fun b => b.chain.head?.any fun x => same ((c.txs x).map c.docTx) all) &&
    (tryMine E w' t [k + 3]).isSome && ((tryMine E w' t' [u]).isNone || (same (bodies w' (k + 4)) (bodies w u) && (tryMine E w' t' [k + 4]).isSome))
/-- u and v are each valid above t and share no plan, input, coin or seed -/
def apart (t u v : Nat) : Bool := (tryMine E w t [u]).any fun a => (tryMine E w t [v]).any fun b =>
  let rs := (fresh a ++ fresh b).filterMap (planAt w)
  (rs.map fun r => 2 * (r.req.ins.length + r.req.outs.length) + 1).sum ≤ 2 * max c.maxActs 64 + 1 && rs.all (·.alone) &&
  (fresh b).all fun y => (planAt w y).any (due E w · a) && (fresh a).all fun x => x.mv.ins.all (!y.mv.ins.contains ·)
/-- One honest session at block t over epochs lo..hi-1 from disk d: short, and asked without discarded blocks.
    A list (mode 0) is answered by the honest service: the read box gives it the birth row only. -/
def session (a : Acct) (m : c.Note) (mode lo hi : Nat) (birth : Bool) (t d : Nat) : Option (World c × Nat) := do
  let n ← w.nodes[t]?
  let k := (w.disks.filter (·.1 == a.1)).length
  let w' ← run E { w with got := w.got ++ [m] } [.ask a (.got w.got.length) d t { lo, hi, mode, birth } [], .serve w.asks.length (k + 1) t]
  let q ← (w'.asks.getLast?).bind (·.2)
  let size (i : Nat) := ((diskOf w' a.1 i).2.map fun x => (c.docFact x.1).size).sum
  guard (can E (pruned c n ++ (c.docNote m).words ++ (c.docPK (keys c E a.1 a)).words ++ (List.range (64 * (1 + hi - lo))).map (E.coin w.t) ++
      (diskOf w a.1 d).2.flatMap fun x => (c.docFact x.1).words) (.cons (c.docAsk q) (.ws ((c.want q).map (·.2)))) &&
    (c.docAsk q).size ≤ c.bound.1 + c.bound.2 * (hi - lo) && (mode != 0 || (c.want q).length ≤ birth.toNat) &&
    size (k + 2) ≤ size d + c.bound.1 * (1 + (n.chain.map fun b => 1 + (c.docBlk b).size).sum.log2) * (1 + hi - lo))
  pure (w', k + 2)
/-- After one session over the closed epochs (a list to a service, or private reads), held at any block of this epoch, or two split at any earlier block,
    note m is swept from keys, the statements served (proofs, or data as facts) and what a pruned node holds.
    A note of the tag epoch needs no session. -/
def synced (modes : List Nat) (a : Acct) (m : c.Note) (u t : Nat) (n : Node c) : Bool := modes.any fun mode =>
  (n.exec.filter fun x => x.node ≤ u && (x.mv.outs ++ x.mv.chg).contains (sv m)).any fun x =>
  let e := tagEpoch c n
  if x.epoch ≥ e then sweep E w a m t 0 (some []) else (n.path.filter (· ≥ u)).all fun v => (w.nodes[v]?).all fun n' =>
    let e' := tagEpoch c n'
    e' ≤ x.epoch || Option.isSome do
      let (w1, d) ← session E w a m mode x.epoch e' true v 0
      let (w2, d) ← if e' == e then some (w1, d) else session E w1 a m mode e' e false t d
      guard (sweep E w2 a m t d (some ((diskOf w2 a.1 d).2.flatMap fun y => (c.docFact y.1).words)))

/-- the job holds more than plan, proving keys and chain give, or some proof step can be made neither by the prover (job, chain) nor by the host without the chain (plan, keys);
    early: the job is handed out before the press; all: the prover also gets the signatures and must make every step -/
def undelegable (early all : Bool) (n : Node c) : Bool := w.planL.any fun (r, _) => r.alone && r.txid.isSome &&
  let ks := keys c E r.p
  let co := (List.range (64 * (1 + r.req.ins.length + r.req.outs.length))).map (E.coin w.t)
  let (j, ss) := c.job ks n.chain r.plan (if early then [] else r.sigs) r.req.cap 0
  let far := j.words ++ n.chain.flatMap (fun b => (c.docBlk b).words) ++ co
  let ss := if all then r.sigs ++ ss else ss
  let near := if all then [] else (c.docPlan r.plan).words ++ r.req.ins.flatMap (fun x => (c.docPK (ks x.1)).words) ++ co
  !can E ((c.docPlan r.plan).words ++ (docSigs r.sigs).words ++ r.req.ins.flatMap (fun x => (c.docPak (ks x.1)).words) ++
    n.chain.flatMap fun b => (c.docBlk b).words) j ||
  (c.prove ks c.disk0 n.chain r.plan r.sigs [] r.req.cap 0 (E.coin w.t)).any fun (_, st, _) => st.any fun
    | .own f x => !((!all && can E near (c.docWit x)) || can E far (c.docWit x) && (c.R f x).any (·.all (sigOk E w ss)))
    | .via op _ => !(can E near (c.docOp op) || can E far (c.docOp op))

/-- a prover runs after the press: the steps that are not bare signatures fail without signatures. A bare fact is declared,
    rests on one signature, and its statement and witness follow from the device's request. -/
def late (n : Node c) : Bool := w.planL.any fun (r, _) => r.alone && r.txid.isSome &&
  (c.prove (keys c E r.p) c.disk0 n.chain r.plan r.sigs [] r.req.cap 0 (E.coin w.t)).any fun (_, st, _) =>
    (runSteps E w none r.sigs [] st).isSome && (runSteps E w none [] [] (st.filter fun
      | .own f x => !(c.bare f && (c.R f x).any (·.length ≤ 1) && can E (c.docSReq (c.sreq r.plan r.p)).words (.cons (c.docFact f) (c.docWit x)))
      | _ => true)).isNone
/-- what the host puts out above n from disk d, on the same coins: plans for past requests, packs, asks -/
def outputs (n : Node c) (p d : Nat) : List (Option (Doc W)) := let dk := (diskOf w p d).1; let ks := keys c E p; let co := E.coin w.t
  ((w.planL.filter (·.1.p == p)).flatMap fun (r, _) => [(c.part ks dk n.chain r.req co).map fun x => .cons (c.docPlan x.1) (c.docPart x.2.1)] ++
    (r.req.cap :: w.ev.filterMap fun | .prove _ _ f .. => some f | _ => none).eraseDups.flatMap fun f => (List.range n.path.length).map fun dp =>
      if r.closed then (c.prove ks dk n.chain r.plan r.sigs [] f dp co).map (c.docPack ·.1) else none) ++
  w.ev.filterMap fun | .ask _ a _ i pol .. => if a.1 == p then (noteAt w i).map fun m => (c.ask ks dk n.chain (a, m) pol (pol.extend.bind fun j => (w.asks[j]?).bind (·.2)) co).map (c.docAsk ·.1) else none | _ => none

def winAt (t : Nat) (n : Node c) : Game → Bool
  | .balance => (fresh n).any fun x => total x.mv.ins != totalS x.mv.outs + totalS x.mv.chg + x.head.pub + x.head.fee
  | .oneSpend => (live n.exec).isNone
  | .supply => (n.exec.map fun x => x.head.pub + (x.head.fee : Int)).sum + total ((held w n).map (·.2.1)).eraseDups > 0
  | .phantom => w.credits.any fun y => y.2.2 == t && !(c.owner y.2.1 == pkOf c E y.1 && (live n.exec).all (·.contains (sv y.2.1)))
  | .authority => (fresh n).any fun x => !approved E w x
  | .once => w.presses.any fun (p, D) => !w.bad.contains p && (n.exec.filter (·.head.txid == D.txid)).length > 1
  | .nm => (t == 0 && (allNotes w).any fun a => (allNotes w).any fun b => a != b && c.nid a == c.nid b && c.value a ≤ c.maxValue && c.value b ≤ c.maxValue) ||
      (fresh n).any fun x => (w.nodes.any fun n' => (fresh n').any fun y => x.head.txid == y.head.txid &&
        !(x.head.pub == y.head.pub && x.head.memo == y.head.memo && x.head.ext == y.head.ext && same x.mv.ins y.mv.ins &&
          same x.mv.outs y.mv.outs)) ||
      (plansOf w x.head.txid).any fun (r, _) => !(x.head.memo == r.req.memo &&
        ((take? x.mv.outs ((c.made r.plan x.head.fee).1.map sv)).any fun k => !r.alone || k.isEmpty) &&
        (take? x.mv.chg ((c.made r.plan x.head.fee).2.map sv)).any fun k => !r.alone || k.isEmpty)
  | .graft => (fresh n).any fun x => (x.mv.outs ++ x.mv.chg).any fun s =>
      (((nmS E w s).src.bind w.plan?).any fun r => !w.bad.contains r.p && (r.req.ext.coin == 0 || r.req.ext.coin % 2 == 1)) &&
      ((w.names[(nmS E w s).id]?).bind (·.note)).any fun m => !w.ev.contains (.reveal (.plan (nmS E w s).src.get!)) && !(madeBy w x.head).contains m &&
        !w.presses.any fun y => y.2.txid == x.head.txid && ((nmS E w s).src.bind w.plan?).any (·.p == y.1)
  | .faithful => t == 0 && ((w.planL.any fun (r, _) => r.closed && match c.sign (E.seed r.p) (c.sreq r.plan r.p) with
        | none => r.alone
        | some (D, _) =>
          let q := r.req
          let a := split q.chg ((q.chg, q.cap) :: q.outs.map fun x => (x.1, x.2.1))
          let b := split q.chg ((D.chg.toList ++ D.outs).map fun m => (c.owner m, c.value m))
          !(same D.ins (q.ins.map (·.2)) && D.pub == q.pub && D.memo == q.memo && D.ext == q.ext && (take? b.1 a.1).isSome && a.2 ≤ b.2 &&
            (if D.chg.any (c.owner · == q.chg) then D.cap == q.cap else q.cap == 0 && !r.alone) &&
            (take? (D.outs.map sv) (pos ((r.outs.filterMap id).map sv))).isSome && (!r.alone || D.rest == 0 && D.conds.isEmpty && D.net == q.pub &&
              same a.1 b.1 && a.2 == b.2 && same (pos (D.outs.map sv)) (pos ((c.made r.plan 0).1.map sv))))) ||
      w.packL.any fun (k, _) => (k.plan.bind w.plan?).any fun r => (c.packTxs k.pack).map (fun x => some (c.head x).txid) != [r.txid])
  | .pay => w.refused.any fun (u, q) =>
      u == t && (!q.ins.isEmpty || (q.ext.coin != 0 && !q.outs.isEmpty)) && (q.ext.coin != 0 || q.pub + q.cap ≥ 0) &&
      (q.ext.till == 0 || n.chain.length ≤ q.ext.till) && (q.outs.map (·.2.2)).eraseDups.length == q.outs.length &&
      (n.exec.all fun x => (q.ext.coin == 0 || x.head.ext.coin != q.ext.coin) &&
        (planAt w x).all fun r => r.req.outs.all fun y => q.outs.all (·.2.2 != y.2.2)) &&
      total (q.ins.map (·.2)) == (q.outs.map fun x => (x.2.1 : Int)).sum + q.pub + q.cap &&
      q.ins.eraseDups.length == q.ins.length && q.ins.all fun x => (held w n).any (·.2.1 == x.2) && sweep E w x.1 x.2 t 0
  | .spend => (lost E w t n).any fun y => !byStranger E t n y
  | .burn => (lost E w t n).any (byStranger E t n)
  | .receive => n.exec.any fun x => w.presses.any fun (p, D) => !w.bad.contains p && agrees x D &&
      (D.outs ++ D.chg.toList.map (c.atFee · x.head.fee)).any fun m => (x.mv.outs ++ x.mv.chg).contains (sv m) &&
      ((after n x.node).all fun y => !y.mv.ins.contains m) && c.value m > 0 && c.wait ≤ n.path.idxOf x.node && (honestAcct E w m).any fun a =>
        let box := inboxAt w a.1 n
        ((x.planned && !box.contains (a, m)) || !(c.accept (keys c E a.1) c.disk0 n.chain (box ++ [(a, m)]).eraseDups (a, m)).1)
  | .survive => (tryMine E w t []).isNone || (voided E w t n).any fun k => allClean w n k.anchor
  | .roadblock => (voided E w t n).any fun k => !allClean w n k.anchor
  | .reprove => stalled E w false (fun cap => [cap]) t n
  | .refork => stalled E w true (fun cap => [cap]) t n
  | .refee => (fresh n).any fun x => x.planned && (plansOf w x.head.txid).all fun (r, i) => r.alone && !w.bad.contains r.p &&
      !opened E w i &&
      w.ev.all fun | .prove _ j f .. => j != i || f != x.head.fee | _ => true
  | .bump => stalled E w false List.range t n
  | .stateless => (E.accts.any fun a => (inboxAt w a.1 n).any fun x => (diskIds w a.1).any fun d =>
        (c.accept (keys c E a.1) (diskOf w a.1 d).1 n.chain (inboxAt w a.1 n) x).1 !=
        (c.accept (keys c E a.1) c.disk0 n.chain (inboxAt w a.1 n) x).1) ||
      ((held w n).any fun y => (diskIds w y.1.1).any fun d => sweep E w y.1 y.2.1 t d != sweep E w y.1 y.2.1 t 0) ||
      (E.accts.any fun a => (diskIds w a.1).any fun d => outputs E w n a.1 d != outputs E w n a.1 0) ||
      (t == 0 && w.disks.any fun (p, d, tab) => !can E (w.K ++ tab.flatMap (fun x => (c.docFact x.1).words) ++
        (E.accts.filter (·.1 == p)).flatMap (fun a => (c.docPK (keys c E p a)).words) ++
        (w.inbox.filter (·.1.1 == p)).flatMap (fun x => (c.docNote x.2.1).words) ++
        (w.planL.filter (·.1.p == p)).flatMap (fun x => (c.docPlan x.1.plan).words) ++ w.packL.flatMap (fun k => (c.docPack k.1.pack).words) ++
        (w.asks.filter (·.1 == p)).flatMap fun q => q.2.toList.flatMap fun q => (c.docAsk q).words) (c.docDisk d))
  | .prune =>
      let small := fair .any w && E.accts.all (·.2 < 2 ^ 64)
      n.chain.length < 2 ^ 64 && (c.docSt n.st).size > c.bound.1 * (1 + n.chain.length.log2) + c.bound.2 * ((recent c n).map fun b => 1 + ((c.txs b).map fun x => (c.docTx x).size).sum).sum ||
      (c.docBlk (c.mkBlk n.chain [])).size > 64 || !can E (pruned c n) (c.docBlk (c.mkBlk n.chain [])) ||
      (c.store n.chain).length > c.bound.1 * (1 + (n.chain.map fun b => 1 + (c.docBlk b).size).sum) ||
      (small && w.planL.any fun (r, _) => let ms := madeAll c r.plan 0
        ms.any (fun m => (c.docNote m).size > 16) || r.alone && (max ms.length r.sigs.length > r.req.ins.length + r.req.outs.length + 4 ||
          [c.docPlan r.plan, c.docSReq (c.sreq r.plan r.p)].any fun d =>
            d.size > c.bound.1 + 64 * (1 + r.req.ins.length + r.req.outs.length) + r.req.memo.length)) ||
      w.packL.any fun (k, _) => ((k.plan.bind w.plan?).any fun r => small && r.alone &&
          (c.docPack k.pack).size > c.bound.1 + c.bound.2 * (1 + r.req.ins.length + r.req.outs.length + r.req.memo.length)) ||
        (c.docBlk (c.mkBlk n.chain [k.pack])).size > 64 + 2 * (c.docPack k.pack).size ||
        !can E (pruned c n ++ (c.docPack k.pack).words) (c.docBlk (c.mkBlk n.chain [k.pack]))
  | .agg => w.packL.any fun (k, u) => w.packL.any fun (k', v) => u != v && k.hon && k'.hon &&
      let ep (i : Nat) := (w.nodes[i]?).map (tagEpoch c)
      apart E w t u v && ((tryMine E w t [u, v]).isNone || (k'.anchor :: k.was ++ k'.was).all (ep · == ep k.anchor) &&
        (n.path.findIdx? fun i => ep i == ep k.anchor).any fun dp => !aggOk E w t u v dp)
  | .twin => w.credits.any fun x => w.credits.any fun y => n.path.contains x.2.2 && n.path.contains y.2.2 &&
      x.1 == y.1 && x.2.1 != y.2.1 && c.cls x.2.1 == c.cls y.2.1
  | .canon => (w.planL.any fun (r, _) => !(c.docPart r.part).sorted E.lt || r.closed && [c.docPlan r.plan, c.docSReq (c.sreq r.plan r.p),
        .list ((madeAll c r.plan 0).map c.docNote)].any (!·.sorted E.lt) || (List.range (r.req.cap + 1)).any fun f =>
          (List.range n.path.length).any fun dp => !(c.job (keys c E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt) ||
      (E.accts.any fun a => !((c.docPK (keys c E a.1 a)).sorted E.lt && (c.docPak (keys c E a.1 a)).sorted E.lt)) ||
      (w.packL.any fun (k, v) => (k.hon || w.ev.any fun | .absorb _ _ u true => u == v | _ => false) && !((c.docPack k.pack).sorted E.lt && (c.docBlk (c.mkBlk n.chain [k.pack])).sorted E.lt)) ||
      (w.asks.any fun q => q.2.any fun q => !(c.docAsk q).sorted E.lt) || (w.ev.any fun
        | .block b _ _ vs _ true true => b == t && vs.all (fun v => (w.pack? v).all (·.hon)) && n.chain.head?.any fun x => !(c.docBlk x).sorted E.lt
        | _ => false)
  | .deleg => undelegable E w false false n
  | .delegAll => undelegable E w false true n
  | .sync => (held w n).any fun y => sweep E w y.1 y.2.1 t 0 && !synced E w [0, 2] y.1 y.2.1 y.2.2 t n
  | .syncList => (held w n).any fun y => sweep E w y.1 y.2.1 t 0 && !synced E w [0] y.1 y.2.1 y.2.2 t n
  | .order => undelegable E w true false n || late E w n
  | .key => t == 0 && E.accts.any fun a => (!w.bad.contains a.1 && E.knows w.K (c.sk (E.seed a.1) a.2)) ||
      E.accts.any fun b => (a != b && pkOf c E a == pkOf c E b) || (a.1 != b.1 && vkOf c E a == vkOf c E b)

def win (g : Game) : Bool := (g.classI || g == .key || if g.ever then fair0 mde w else fair mde w) && w.nodes.zipIdx.any fun (n, t) => winAt E w t n g
end LedgerRules
