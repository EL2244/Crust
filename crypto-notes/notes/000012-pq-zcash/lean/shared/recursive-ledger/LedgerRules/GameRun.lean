import LedgerRules.GameSyntax
/-! The machine: the bare ledger on a block tree, ideal proofs, ideal signatures, ideal delivery. -/
namespace LedgerRules
variable {W : Type} [DecidableEq W]

/-- Secrets, accounts, the coalition, and what it may write given the words it saw. -/
structure Env (W : Type) where
  seed : Nat → W
  coin : Nat → Nat → W
  memo : Nat → Nat → W
  nseed : Nat → W
  accts : List Acct
  roles : List Role
  knows : List W → W → Bool
  lt : W → W → Bool        -- the wire order of the design's Ops
  pub : W → W              -- H 0 [.]

inductive Payee (W : Type) where
  | acct (a : Acct) | word (x : W)

/-- A request in names. -/
structure IReq (W : Type) where
  ins : List (Acct × NRef)
  outs : List (Payee W × Nat × Nat)   -- note seed: 0 fresh, k+1 the named seed k
  pub : Int
  cap : Nat
  chg : Payee W
  memo : Nat := 0
  len : Nat := 0
  ext : Ext := {}
/-- odd coin 2(256k + p) + 1 belongs to party p -/
def coinOwner (coin : Nat) : Nat := coin / 2 % 256
def IReq.coinOk (q : IReq W) (joint : Bool) (p : Nat) : Bool := joint || q.ext.coin % 2 == 0 || coinOwner q.ext.coin == p

abbrev Steps (c : Core W) := List (Step c.Fact c.Wit c.Op)
abbrev Tab (c : Core W) := List (c.Fact × c.Wit)

/-- d: which disk of the party is loaded (0 empty = Restore, old = Rollback, twice = Clone).
    tape: 0 fresh coins, k+1 the coins of step k again. tip: any block (Reorg). -/
inductive Move (c : Core W) where
  | plan (p d tip : Nat) (q : IReq W) (tape : Nat)
  | part (r : Nat) (to : List Role)
  | join (r : Nat) (honest : List Nat) (hostile : List c.Part) (order : List Nat := [])  -- [] = identity
  | press (r : Nat) (to : List Role)
  | pressX (p : Nat) (s : c.SReq)
  | prove (r d tip fee depth : Nat) (help : List Nat)
  | job (r tip fee depth : Nat) (to : List Role)
  | send (v : Nat) (to : List Role)
  | agg (a tip : Nat) (op : AggOp) (args : List Nat)
  | ask (a : Acct) (n : NRef) (d tip : Nat) (pol : Pol) (to : List Role)
  | serve (s d tip : Nat)
  | answer (at_ d tip : Nat) (steps : Steps c) (fs : List c.Fact)
  | mine (tip : Nat) (packs : List Nat)
  | forge (tip : Nat) (b : c.Blk) (steps : Steps c)
  | offer (k : c.Pack) (steps : Steps c)
  | deliver (a : Acct) (n : c.Note) (tip : Nat)
  | credit (a : Acct) (n : NRef) (d tip : Nat)
  | reveal (x : Rev)
  | nop

structure Exec (c : Core W) where
  head : Head W
  mv : Moves c.Note W
  node : Nat
  epoch : Nat
  planned : Bool           -- its txid was an honest plan's when it was mined

structure Node (c : Core W) where
  path : List Nat          -- this block, its parent, ..., 0
  chain : List c.Blk
  st : c.St
  exec : List (Exec c)     -- oldest first, whole branch
  clean : Bool             -- every transaction of this block is an honest plan's

structure PlanRec (c : Core W) where
  p : Nat
  tip : Nat
  req : Req c.Note W
  plan : c.Plan
  part : c.Part
  outs : List (Option c.Note)  -- the note made for each requested output (none: folded into the change)
  seeds : List Nat             -- named note seeds
  closed : Bool
  alone : Bool             -- no co-payer
  mixed : Bool             -- a hostile part was joined
  txid : Option W := none  -- set by the press
  sigs : List (W × W) := []
  id : Option W := none    -- the txid that a press would show, set when the plan is closed

structure PackRec (c : Core W) where
  pack : c.Pack
  tab : Tab c
  plan : Option Nat
  tip : Nat
  anchor : Nat
  hon : Bool := true
  was : List Nat := []     -- anchors of the packs it was made from
  oks : List W := []       -- txids for which it carries the coin owner's approval
  rel : Nat := 0           -- step at which its proof bytes were released

structure Name (c : Core W) where
  nid : W
  note : Option c.Note
  src : Option Nat
  ref : Option NRef

structure World (c : Core W) where
  t : Nat := 1
  nodes : List (Node c)
  log : List (W × W) := []                        -- signature box
  presses : List (Nat × Display c.Note W) := []
  K : List W := []                                -- the coalition's words,
  KF : Tab c := []                                -- proofs (it cannot read the witnesses),
  KS : List (W × W) := []                         -- signatures
  view : List (Doc W) := []                       -- newest first, one entry a move
  ev : List Ev := []                              -- newest first
  plans : List (Option (PlanRec c)) := []
  packs : List (Option (PackRec c)) := []
  asks : List (Nat × Option c.Ask) := []
  heard : List (Nat × Nat) := []                  -- step and number of each ask shown to the coalition
  hkeys : List W := []                            -- payment keys of the coalition named in requests
  KC : List W := []                               -- approved txids whose approval the coalition was shown
  taint : List Nat := []                          -- packs that contain an offer
  sent : List Nat := []                           -- packs shown
  got : List c.Note := []                         -- hostile deliveries
  disks : List (Nat × c.Disk × Tab c) := []
  inbox : List (Acct × c.Note × Nat) := []        -- oldest first
  credits : List (Acct × c.Note × Nat) := []
  names : List (Name c) := []
  bad : List Nat := []                            -- revealed seeds
  paks : List Acct := []                          -- accounts whose proving key was handed to the coalition
  refused : List (Nat × Req c.Note W) := []       -- plain requests that host or device refused, with the tip

def World.start (c : Core W) : World c := { nodes := [⟨[0], [], c.init, [], true⟩] }

section
variable (c : Core W) (E : Env W)
def keys (p : Nat) : Acct → c.PK := fun a => c.pak (E.seed p) a.2
def pkOf (a : Acct) : W := c.pk (keys c E a.1 a)
def vkOf (a : Acct) : W := E.pub (c.sk (E.seed a.1) a.2)
/-- the device of p; the box records signatures under p's own keys only -/
def device (p : Nat) (s : c.SReq) : Option (Display c.Note W × List (W × W)) := (c.sign (E.seed p) s).map fun x =>
  (x.1, x.2.filter fun y => E.accts.all (fun a => vkOf c E a != y.1) || E.accts.any fun a => a.1 == p && vkOf c E a == y.1)
def acctOf (x : W) : Option Acct := E.accts.find? fun a => pkOf c E a == x
def epochAt (n : Node c) : Nat := (n.chain.length - 1) / c.E       -- of the block itself
def tagEpoch (n : Node c) : Nat := (n.chain.length - c.lag) / c.E  -- of an anchor at this block
def recent (n : Node c) : List c.Blk := n.chain.take (n.chain.length - (epochAt c n + 1 - c.kept) * c.E)
/-- what a pruned node holds -/
def pruned (n : Node c) : List W := (c.docSt n.st).words ++ (recent c n).flatMap fun b => (c.docBlk b).words
def madeAll (pl : c.Plan) (fee : Nat) : List c.Note := (c.made pl fee).1 ++ (c.made pl fee).2
def nextEpoch (n : Node c) : Nat := n.chain.length / c.E          -- of a block on top of it
variable {c} (w : World c)
def honestKey (v : W) : Bool := E.accts.any fun a => !w.bad.contains a.1 && vkOf c E a == v
def sigOk (held : List (W × W)) (s : W × W) : Bool := held.contains s || !honestKey E w s.1
def can (K : List W) (d : Doc W) : Bool := d.words.all (E.knows K)
def sees (to : List Role) : Bool := to.any E.roles.contains
def look (tab : Tab c) (f : c.Fact) : Option c.Wit := (tab.find? (·.1 == f)).map (·.2)

/-- The proof box. K = none: honest code; K = some ws: every word written must be known from ws. -/
def runSteps (K : Option (List W)) (held : List (W × W)) : Tab c → Steps c → Option (Tab c)
  | tab, [] => some tab
  | tab, .own f x :: r => do
    guard (K.all fun k => can E k (c.docWit x) && can E k (c.docFact f))
    let s ← c.R f x
    guard (s.all (sigOk E w held))
    runSteps K held ((f, x) :: tab) r
  | tab, .via op ps :: r => do
    guard (K.all fun k => can E k (c.docOp op) && ps.all fun f => can E k (c.docFact f))
    let prem ← ps.mapM fun f => (look tab f).map fun x => (f, x)
    let (f, x) ← c.post op prem
    let s ← c.R f x
    guard (c.postF op ps == some f && s.all (prem.flatMap fun y => (c.R y.1 y.2).getD []).contains)
    runSteps K held ((f, x) :: tab) r

def restrict (tab : Tab c) (fs : List c.Fact) : Option (Tab c) := fs.mapM fun f => (look tab f).map fun x => (f, x)
def diskOf (p d : Nat) : c.Disk × Tab c :=
  if d = 0 then (c.disk0, []) else (((w.disks.filter (·.1 == p))[d - 1]?).map (·.2)).getD (c.disk0, [])
def inboxAt (p : Nat) (n : Node c) : List (Acct × c.Note) :=
  (w.inbox.filter fun x => x.1.1 == p && n.path.contains x.2.2).map fun x => (x.1, x.2.1)
def sv (n : c.Note) : W × Nat := (c.nid n, c.value n)
def World.plan? (r : Nat) : Option (PlanRec c) := (w.plans[r]?).join
def World.pack? (v : Nat) : Option (PackRec c) := (w.packs[v]?).join
def World.planL : List (PlanRec c × Nat) := w.plans.zipIdx.filterMap fun x => x.1.map (·, x.2)
def World.packL : List (PackRec c × Nat) := w.packs.zipIdx.filterMap fun x => x.1.map (·, x.2)
def nmS (s : W × Nat) : INote :=
  let i := w.names.findIdx (·.nid == s.1)
  let y := w.names[i]?
  match y.bind (·.note) with
  | none => ⟨i, none, s.2, i, none, none, none⟩
  | some n =>
    let k := (w.names.findIdx? fun z => z.nid != s.1 && z.ref.isSome && z.note.any fun m => c.cls m == c.cls n).getD i
    ⟨i, acctOf c E (c.owner n), s.2, k, y.bind (·.src), y.bind (·.ref), (w.names[k]?).bind (·.ref)⟩
def nm (n : c.Note) : INote := nmS E w (sv n)
def World.nameS (xs : List (Name c)) : World c :=
  { w with names := xs.foldl (fun l x => if l.any (·.nid == x.nid) then l.map fun y => if y.nid == x.nid then
      { y with note := y.note <|> x.note, ref := y.ref <|> x.ref } else y else l ++ [x]) w.names }
def World.name (ns : List c.Note) (src : Option Nat := none) (ref : Option NRef := none) : World c :=
  w.nameS (ns.map fun n => ⟨c.nid n, some n, src, ref⟩)
def noteAt : NRef → Option c.Note
  | .out r i => (w.plan? r).bind fun x => (x.outs[i]?).join
  | .chg r f => (w.plan? r).bind fun x => if x.closed then (c.made x.plan f).2.head? else none
  | .got k => w.got[k]?
/-- a seal that is the change of a closed plan at some fee gets that name before it is read -/
def World.nameChg (ss : List (W × Nat)) : World c := (List.range w.plans.length).foldl (fun w r => ss.foldl (fun w s =>
  let f := (((noteAt w (.chg r 0)).map c.value).getD 0) - s.2
  w.name ((noteAt w (.chg r f)).filter (c.nid · == s.1)).toList (some r) (some (.chg r f))) w) w
def credited (n : Node c) (a : Acct) (m : c.Note) : Bool := w.credits.any fun y => y.1 == a && y.2.1 == m && n.path.contains y.2.2
def align : List c.Note → List (W × Nat × W) → List (Option c.Note)
  | _, [] => []
  | l, x :: r => match l.find? fun m => c.owner m == x.1 && c.value m == x.2.1 with
    | some m => some m :: align (l.erase m) r | none => none :: align l r
def World.emit (e : Ev) (d : Doc W := .nil) : World c :=
  { w with t := w.t + 1, ev := e :: w.ev, view := d :: w.view, K := d.words.foldl (fun l x => if l.contains x then l else x :: l) w.K }
def World.save (p : Nat) (d : c.Disk) (tab : Tab c) : World c := { w with disks := w.disks ++ [(p, d, tab)] }
def planOf (id : W) : Option Nat := w.plans.findIdx? (·.any (·.id == some id))
/-- all honest plans closed on this id (several if joint), and the notes they make -/
def plansOf (id : W) : List (PlanRec c × Nat) := w.planL.filter (·.1.id == some id)
def madeBy (h : Head W) : List c.Note := ((plansOf w h.txid).flatMap fun r => madeAll c r.1.plan h.fee).eraseDups
def hostileKey (n : c.Note) : Bool := w.hkeys.contains (c.owner n) || (acctOf c E (c.owner n)).any fun a => w.bad.contains a.1
/-- Delivery to the coalition: plaintexts that honest plans address to its keys. -/
def owed (ts : List c.Tx) : List c.Note := ts.flatMap fun t => (madeBy w (c.head t)).filter (hostileKey E w)
/-- the bytes of a released proof: an opaque word -/
def relW (t : Nat) : Doc W := .w (E.memo (2 * t + 1) 0)
def docSigs (s : List (W × W)) : Doc W := .bag (s.map fun x => .ws [x.1, x.2])
def verOf (t : c.Tx) : Option Nat := (w.packL.find? fun k => k.1.plan.isSome && (c.packTxs k.1.pack).any (c.docTx · == c.docTx t)).map (·.2)
def coinsOk (oks : List W) (ts : List c.Tx) : Bool := ts.all fun t => (c.head t).ext.coin % 2 == 0 || oks.contains (c.head t).txid
/-- an approval travels only with its transaction -/
def oksIn (k : c.Pack) (l : List W) : List W := l.filter fun i => (c.packTxs k).any fun t => (c.head t).txid == i
def approval (x : PlanRec c) : List W := if coinOwner x.req.ext.coin == x.p then x.txid.toList else []
/-- honest code mixes an offer only with packs that the coalition has seen -/
def mixOk (vs : List Nat) : Bool := !vs.any w.taint.contains || vs.all fun v => w.taint.contains v || w.sent.contains v
def extOk (n : Node c) (hs : List (Head W)) : Bool :=
  let used := n.exec.map (·.head.ext.coin)
  hs.all (fun h => (h.ext.till == 0 || n.chain.length ≤ h.ext.till) &&
    (if h.ext.coin == 0 then h.pub + h.fee ≥ 0 else
      !used.contains h.ext.coin && (hs.filter (·.ext.coin == h.ext.coin)).length == 1 &&
      (h.ext.coin % 2 == 0 || w.presses.any fun x => x.1 == coinOwner h.ext.coin && x.2.txid == h.txid && x.2.ext == h.ext)))

/-- Extend block tip by b, if the validator accepts and all its demands are met. -/
def extend (tip : Nat) (b : c.Blk) (tab : Tab c) (held : List (W × W)) : Option (Node c × Tab c × List (W × W)) := do
  let n ← w.nodes[tip]?
  let (st, fs, ss) ← c.apply n.st b
  let tb ← restrict tab fs
  guard (ss.all (sigOk E w held) && extOk w n ((c.txs b).map c.head))
  let id := w.nodes.length
  let xs := (c.txs b).map fun t => (⟨c.head t, c.moves b (look tb) t, id, nextEpoch c n, (planOf w (c.head t).txid).isSome⟩ : Exec c)
  pure (⟨id :: n.path, b :: n.chain, st, n.exec ++ xs, xs.all (·.planned)⟩, tb, ss)

def addBlock (tip : Nat) (b : c.Blk) (tab : Tab c) (held : List (W × W)) (packs : List Nat) (hon : Bool) : World c :=
  match if coinsOk (if hon then (packs.filterMap w.pack?).flatMap (·.oks) else w.KC) (c.txs b) then extend E w tip b tab held else none with
  | none => w.emit (.block 0 tip (((w.nodes[tip]?).map (nextEpoch c)).getD 0) packs [] hon false) (if hon then .n 0 else .list [.n tip, c.docBlk b])
  | some (n, tb, ss) =>
    let id := w.nodes.length
    let xs := n.exec.filter (·.node == id)
    let mail := xs.flatMap fun x => (madeBy w x.head).filterMap fun m => (acctOf c E (c.owner m)).map fun a => (a, m, id)
    let w := w.nameChg (xs.flatMap fun x => x.mv.ins.map sv ++ x.mv.outs ++ x.mv.chg)
    let w := (w.name (xs.flatMap (·.mv.ins) ++ mail.map (·.2.1))).nameS
      (xs.flatMap fun x => (x.mv.outs ++ x.mv.chg).map fun s => ⟨s.1, none, none, none⟩)
    let fm := (xs.zip (c.txs b)).zipIdx.map fun ((x, t), i) =>
      let r := planOf w x.head.txid
      let f (l : List INote) := if r.isSome then [] else l
      let e := c.tagOf n.chain.tail b t
      (⟨r, verOf w t, e, x.head.fee, x.head.pub, f (x.mv.ins.map (nm E w)), f (x.mv.outs.map (nmS E w)), f (x.mv.chg.map (nmS E w)), x.head.ext,
        if !hon || packs.any w.taint.contains then i else 0⟩ : IForm)
    let w := { w with nodes := w.nodes ++ [n], inbox := w.inbox ++ mail }
    let w := { w with KF := tb ++ w.KF, KS := ss ++ w.KS, KC := xs.map (fun (x : Exec c) => x.head.txid) ++ w.KC }
    w.emit (.block id tip (epochAt c n) packs (fm.mergeSort fun a b => (a.plan.map (· + 1)).getD 0 ≤ (b.plan.map (· + 1)).getD 0) hon true)
      (.list [.n tip, .list (packs.filterMap fun v => (w.pack? v).map fun k => relW E k.rel), c.docBlk b, .bag ((owed E w (c.txs b)).map c.docNote)])

def payee : Payee W → Option W
  | .acct a => if E.accts.contains a then some (pkOf c E a) else none
  | .word x => if E.knows w.K x then some x else none
def shown (to : List Role) (d : Doc W) : Doc W := if sees E to then .cons (.list ((to.filter E.roles.contains).map Role.doc)) d else .nil

/-- number of inputs and outputs in the plan events of the plans rs; in joinOk, co-payers need a core that supports them, and a hostile part joins only parts that the coalition has seen -/
def acts (rs : List Nat) : Nat := (w.ev.map fun | .plan r _ _ i o .. => rs.count r * (i.length + o.length) | _ => 0).sum
def joinOk (r : Nat) (hon : List Nat) (k : Nat) (order : List Nat) : Bool := (List.range order.length).all order.contains &&
  (order.isEmpty || order.length == acts w (r :: hon) || k > 0 && order.length > acts w (r :: hon)) && (c.joint || hon.isEmpty && k == 0) && (r :: hon).eraseDups == r :: hon &&
  (k == 0 || (r :: hon).all fun i => w.ev.any fun | .part j to => j == i && sees E to | _ => false)
def revOk : Rev → Bool
  | .pk a | .pak a | .host a => E.accts.contains a | .seed p | .disk p _ => E.accts.any (·.1 == p) | _ => true
/-- One move. none: the move is not admissible. -/
def step : Move c → Option (World c)
  | .plan p d tip q tape => do
    let n ← w.nodes[tip]?
    guard (tape ≤ w.t && q.coinOk c.joint p && E.accts.any (·.1 == p) && q.ins.all fun x => x.1.1 == p)
    let co := E.coin (if tape = 0 then w.t else tape - 1)
    let outs ← q.outs.zipIdx.mapM fun (x, i) => (payee E w x.1).map fun k =>
      (k, x.2.1, if x.2.2 = 0 then co (2 * i + 1) else E.nseed (x.2.2 - 1))
    let chg ← payee E w q.chg
    let r := w.plans.length
    let ks := outs.map Prod.fst ++ [chg]
    let w := { w with hkeys := (w.hkeys ++ ks.filter fun k => (acctOf c E k).isNone).eraseDups }
    let hk := ks.map fun k => if (acctOf c E k).isSome then 0 else w.hkeys.idxOf k + 1
    let ev (ok : Bool) : Ev := .plan r p tip q.ins ((outs.zip q.outs).map fun x => (acctOf c E x.1.1, x.2.2))
      q.pub q.cap (acctOf c E chg) q.memo q.len q.ext hk tape ok
    match q.ins.mapM fun x => ((noteAt w x.2).filter (credited w n x.1)).map fun m => (x.1, m) with
    | none => pure ({ w with plans := w.plans ++ [none] }.emit (ev false))
    | some ins =>
      let rq : Req c.Note W := ⟨ins, outs, q.pub, q.cap, chg, (List.range q.len).map (E.memo (2 * q.memo)), q.ext⟩
      let (dk, tab) := diskOf w p d
      match c.part (keys c E p) dk n.chain rq (fun i => co (2 * i)) with
      | none => pure ({ w with plans := w.plans ++ [none], refused := (tip, rq) :: w.refused }.emit (ev false))
      | some (pl, pt, dk) =>
        let os := align (c.made pl 0).1 outs
        let y : PlanRec c := ⟨p, tip, rq, pl, pt, os, (q.outs.map (·.2.2)).filter (· != 0), false, true, false, none, [], none⟩
        let w := os.zipIdx.foldl (fun w x => w.name x.1.toList (some r) (some (.out r x.2))) w
        pure ({ (w.name (c.made pl 0).1 (some r)).save p dk tab with plans := w.plans ++ [some y] }.emit (ev true))
  | .part r to => if !c.joint then none else some (w.emit (.part r to) (shown E to (((w.plan? r).map fun x => c.docPart x.part).getD (.n 0))))
  | .join r hon hos order => do
    guard (r < w.plans.length && joinOk E w r hon hos.length order && hos.all (fun h => can E w.K (c.docPart h)) && w.ev.all fun | .join r' .. => r' != r | _ => true)
    let order := if order.isEmpty then List.range (acts w (r :: hon)) else order
    let alone := hon.isEmpty && hos.isEmpty
    let y : Option (PlanRec c) := do
      let x ← w.plan? r
      let pl ← c.join x.plan ((← hon.mapM fun i => (w.plan? i).map (·.part)) ++ hos) order
      pure { x with plan := pl, outs := x.outs.map (·.map (c.closeOut pl)), closed := true, alone, mixed := !hos.isEmpty,
                    id := (c.sign (E.seed x.p) (c.sreq pl x.p)).map (·.1.txid) }
    let w := (y.toList.flatMap (·.outs.zipIdx)).foldl (fun w x => w.name x.1.toList (some r) (some (.out r x.2))) w
    let no := if alone && y.isNone then (w.plan? r).toList.map fun x => (x.tip, x.req) else []
    let w := { w with plans := w.plans.set r y, refused := no ++ w.refused }
    pure ((w.name (noteAt w (.chg r 0)).toList (some r) (some (.chg r 0))).emit (.join r hon hos.length order y.isSome)
      (.list (hos.map c.docPart)))
  | .press r to => if r ≥ w.plans.length || w.ev.any (fun | .press r' .. => r' == r | _ => false) then none else some <| match (w.plan? r).filter (·.closed) with
    | none => w.emit (.press r to false) (shown E to (.n 0))
    | some x =>
      let s := c.sreq x.plan x.p
      match device c E x.p s with
      | none => w.emit (.press r to false) (shown E to (c.docSReq s))
      | some (D, ss) => { w with log := ss ++ w.log, presses := (x.p, D) :: w.presses, plans := w.plans.set r (some { x with txid := some D.txid, sigs := ss }) }.emit (.press r to true) (shown E to (c.docSReq s))
  | .pressX p s => do
    guard (can E w.K (c.docSReq s) && E.accts.any (·.1 == p))
    match device c E p s with
    | none => pure (w.emit (.pressX p) (.cons (c.docSReq s) (.n 0)))
    | some (D, ss) =>
      let w := { w with log := ss ++ w.log, presses := (p, D) :: w.presses, KS := ss ++ w.KS, KC := (if coinOwner D.ext.coin == p then [D.txid] else []) ++ w.KC }
      pure (w.emit (.pressX p) (.cons (c.docSReq s) (docSigs ss)))
  | .prove r d tip fee depth help => do
    let n ← w.nodes[tip]?
    let an ← n.path[depth]?
    let na ← w.nodes[an]?
    guard (c.joint || help.isEmpty)
    let res : Option (World c × PackRec c) := do
      let x ← (w.plan? r).filter (·.txid.isSome)
      let hs : List (PackRec c) ← help.mapM w.pack?
      let (dk, tab) := diskOf w x.p d
      let (k, st, dk) ← c.prove (keys c E x.p) dk n.chain x.plan x.sigs (hs.map (·.pack)) fee depth (E.coin w.t)
      let tb ← runSteps E w none (x.sigs ++ hs.flatMap fun k => (c.claims k.pack).2.filter w.log.contains) (tab ++ hs.flatMap (·.tab)) st
      let cl ← restrict tb (c.claims k).1
      pure ((w.name (c.made x.plan fee).2 (some r) (some (.chg r fee))).save x.p dk tb, ⟨k, cl, some r, tip, an, true, [], approval x ++ (hs.flatMap (·.oks)).filter (x.txid == some ·), w.t⟩)
    pure ({ (res.map Prod.fst).getD w with packs := w.packs ++ [res.map Prod.snd] }.emit
      (.prove w.packs.length r fee tip an (tagEpoch c na) help res.isSome))
  | .job r tip fee depth to => do
    let n ← w.nodes[tip]?
    let an ← n.path[depth]?
    let (d, ss) := (((w.plan? r).filter (·.closed)).map fun x => c.job (keys c E x.p) n.chain x.plan x.sigs fee depth).getD (.n 0, [])
    let w := if sees E to then { w with KS := ss.filter w.log.contains ++ w.KS, paks := (((w.plan? r).filter (·.closed)).toList.flatMap fun x => x.req.ins.map Prod.fst) ++ w.paks } else w
    pure (w.emit (.job r tip fee an to) (shown E to (.cons d (docSigs ss))))
  | .send v to => let w := { w with sent := (if sees E to then [v] else []) ++ w.sent }; if v ≥ w.packs.length then none else some <| match w.pack? v with
    | none => w.emit (.send v to) (shown E to (.n 0))
    | some k =>
      let d : Doc W := .list [.n (if coinsOk k.oks (c.packTxs k.pack) then 1 else 0), relW E k.rel, c.docPack k.pack, .bag ((owed E w (c.packTxs k.pack)).map c.docNote)]
      let w := if sees E to then { w with KF := k.tab ++ w.KF, KS := (c.claims k.pack).2.filter w.log.contains ++ w.KS, KC := ((c.packTxs k.pack).map fun t => (c.head t).txid).filter k.oks.contains ++ w.KC } else w
      w.emit (.send v to) (shown E to d)
  | .agg a tip op args => do
    let n ← w.nodes[tip]?
    guard (mixOk w args)
    let w := { w with taint := (if args.any w.taint.contains then [w.packs.length] else []) ++ w.taint }
    let res : Option (PackRec c) := do
      let ks : List (PackRec c) ← args.mapM w.pack?
      let an ← match op with | .lift dp => n.path[dp]? | _ => ks.head?.map (·.anchor)
      let pub := pruned c n ++ ks.flatMap (fun k => (c.docPack k.pack).words) ++
        (List.range (16 + (ks.map fun k => (c.docPack k.pack).size).sum)).map (E.coin w.t)
      let (k, st) ← c.agg n.chain op (ks.map (·.pack)) (E.coin w.t)
      guard (can E pub (c.docPack k))
      let cl ← (runSteps E w (some pub) [] (ks.flatMap (·.tab)) st).bind (restrict · (c.claims k).1)
      pure ⟨k, cl, none, tip, an, ks.all (·.hon), ks.flatMap (fun x => x.anchor :: x.was), oksIn k ((if op == .merge then ks else ks.take 1).flatMap (·.oks)), ((ks.find? fun x => c.docPack x.pack == c.docPack k).map (·.rel)).getD w.t⟩
    pure ({ w with packs := w.packs ++ [res] }.emit (.agg w.packs.length a tip op args res.isSome))
  | .ask a i d tip pol to => do
    let n ← w.nodes[tip]?
    guard (pol.mode ≤ 2)
    let (dk, tab) := diskOf w a.1 d
    let res : Option (c.Ask × c.Disk) := ((noteAt w i).filter (credited w n a)).bind fun m =>
      c.ask (keys c E a.1) dk n.chain (a, m) pol (pol.extend.bind fun j => (w.asks[j]?).bind (·.2)) (E.coin w.t)
    pure (({ w with asks := w.asks ++ [(a.1, res.map Prod.fst)], heard := (if sees E to then [(w.t, w.asks.length)] else []) ++ w.heard }.save a.1 ((res.map Prod.snd).getD dk) tab).emit
      (.ask w.asks.length a tip i pol to res.isSome) (shown E to ((res.map (c.docAsk ∘ Prod.fst)).getD (.n 0))))
  | .serve s d tip => do
    let (p, q) ← w.asks[s]?
    let n ← w.nodes[tip]?
    let pub := n.chain.flatMap (fun b => (c.docBlk b).words) ++ q.toList.flatMap (fun q => (c.docAsk q).words) ++ (List.range (16 + (q.toList.map fun q => (c.docAsk q).size).sum)).map (E.coin w.t)
    let (st, post) := (q.map fun q => c.serve n.chain q (E.coin w.t)).getD ([], none)
    let db : Tab c := (runSteps E w (some pub) [] [] (c.store n.chain)).getD []
    let tb : Tab c := (runSteps E w (some pub) [] [] st).getD [] ++ q.toList.flatMap fun q => ((c.want q).take (c.docAsk q).size).filterMap fun y =>
      db.find? fun x => (c.rowKey x.1).any fun k => k.1 == y.1 && (k.2.1 == some y.2 || k.2.1.all (E.lt · y.2) && k.2.2.all (E.lt y.2 ·))
    let (dk, tab) := diskOf w p d
    let k := post.bind fun k => (restrict tb (c.claims k).1).map fun cl => (⟨k, cl, none, tip, tip, false, [], [], w.t⟩ : PackRec c)
    pure (({ w with packs := w.packs ++ [k] }.save p (c.absorb (keys c E p) dk n.chain (tb.map Prod.fst)) (tb ++ tab)).emit
      (.absorb s tip w.packs.length true))
  | .answer t d tip st fs => do
    let s ← w.heard.lookup t
    guard (fs.all fun f => can E w.K (c.docFact f))
    let (p, _) ← w.asks[s]?
    let n ← w.nodes[tip]?
    let tb ← (runSteps E w (some w.K) w.KS w.KF st).bind (restrict · fs)
    let (dk, tab) := diskOf w p d
    pure ((w.save p (c.absorb (keys c E p) dk n.chain fs) (tb ++ tab)).emit (.absorb s tip 0 false) (.list (fs.map c.docFact)))
  | .mine tip vs => do
    let n ← w.nodes[tip]?
    guard (mixOk w vs)
    match (vs.mapM w.pack? : Option (List (PackRec c))) with
    | none => pure (w.emit (.block 0 tip (nextEpoch c n) vs [] true false) (.n 0))
    | some ks => pure (addBlock E w tip (c.mkBlk n.chain (ks.map (·.pack))) (ks.flatMap (·.tab)) (ks.flatMap fun k => (c.claims k.pack).2.filter w.log.contains) vs true)
  | .forge tip b st => do
    guard (can E w.K (c.docBlk b))
    let tb ← runSteps E w (some w.K) w.KS w.KF st
    pure (addBlock E w tip b tb w.KS [] false)
  | .offer k st => do
    guard (can E w.K (c.docPack k) && (c.claims k).2.all (sigOk E w w.KS))
    let cl ← (runSteps E w (some w.K) w.KS w.KF st).bind (restrict · (c.claims k).1)
    pure ({ w with packs := w.packs ++ [some (⟨k, cl, none, 0, 0, false, [], oksIn k w.KC, w.t⟩ : PackRec c)], KF := cl ++ w.KF, taint := w.packs.length :: w.taint }.emit (.offer w.packs.length
      ((c.packTxs k).filterMap fun t => (planOf w (c.head t).txid).map fun r => (r, (c.head t).fee, verOf w t))) (.cons (relW E w.t) (c.docPack k)))
  | .deliver a m tip => do
    guard (can E w.K (c.docNote m) && E.accts.contains a && tip + 1 == w.nodes.length)
    let w := (w.nameChg [sv m]).name [m] none (some (.got w.got.length))
    pure ({ w with inbox := w.inbox ++ [(a, m, tip)], got := w.got ++ [m] }.emit (.deliver a (nm E w m) tip) (c.docNote m))
  | .credit a i d tip => do
    let n ← w.nodes[tip]?
    let box := inboxAt w a.1 n
    let (dk, tab) := diskOf w a.1 d
    let m := (noteAt w i).filter fun m => box.contains (a, m)
    let (ok, dk) := (m.map fun m => c.accept (keys c E a.1) dk n.chain box (a, m)).getD (false, dk)
    let told := (match i with | .got _ => true | _ => false) && !m.any (credited w n a)
    let w := if ok then { w with credits := m.toList.map (a, ·, tip) ++ w.credits } else w
    pure ((w.save a.1 dk tab).emit (.credit a i tip ok) (if told then .n (if ok then 1 else 0) else .nil))
  | .reveal x => if !revOk E x then none else match x with
    | .pk a => some (w.emit (.reveal x) (.w (pkOf c E a)))
    | .pak a => some ({ w with paks := a :: w.paks }.emit (.reveal x) (c.docPak (keys c E a.1 a)))
    | .host a => some ({ w with paks := a :: w.paks }.emit (.reveal x) (c.docPK (keys c E a.1 a)))
    | .seed p => some ({ w with bad := p :: w.bad }.emit (.reveal x)
        (.cons (.w (E.seed p)) (.bag ((w.inbox.filterMap fun (y : Acct × c.Note × Nat) => if y.1.1 == p then some y.2.1 else none).eraseDups.map c.docNote))))
    | .note i => some (w.emit (.reveal x) (((noteAt w i).map c.docNote).getD (.n 0)))
    | .nseed k => some (w.emit (.reveal x) (.w (E.nseed k)))
    | .disk p d => some ({ w with KF := (diskOf w p d).2 ++ w.KF, paks := E.accts.filter (fun (a : Acct) => a.1 == p) ++ w.paks }.emit (.reveal x)
        (.cons (c.docDisk (diskOf w p d).1) (.bag ((diskOf w p d).2.map (c.docFact ∘ Prod.fst)))))
    | .plan r => some <| match (w.plan? r).filter (·.closed) with
      | none => w.emit (.reveal x) (.n 0)
      | some y => { w with KS := y.sigs ++ w.KS, KC := approval y ++ w.KC }.emit (.reveal x)
          (.list [.n (if y.txid.isSome then 1 else 0), c.docPlan y.plan, docSigs y.sigs])
  | .nop => some (w.emit .nop)

def run (ms : List (Move c)) : Option (World c) := ms.foldlM (step E) w
end

/-- The symbolic environment: seeds, coins, memos and note seeds are atoms; the coalition writes what it can derive. -/
def symEnv (accts : List Acct) (roles : List Role) (lt : Term → Term → Bool := Term.lt) : Env Term :=
  { seed := .seed, coin := fun t i => .coin (3 * t) i, memo := fun m i => .coin (3 * m + 1) i,
    nseed := fun k => .coin (3 * k + 2) 0, accts, roles, knows := Term.known, lt,
    pub := fun x => .h 0 (.ofList [x]) }
end LedgerRules
