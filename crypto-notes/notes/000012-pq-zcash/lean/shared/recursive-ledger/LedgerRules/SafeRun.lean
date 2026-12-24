import LedgerRules.GameRun
/-! Core-generic invariant of the game machine.
Collectors (explicit, linear): `wits w` = all tables held in the final world (every table that a block used is among
them); `ghost E ms` = requests of closed plans and of hostile hosts (Q) and births of plans (B) along the moves.
`Good`: the relation holds and its signatures are in the log or under no honest key, read in the world at hand.
`Wch E w ls i n`: node n, number i, is the end of the witnessed chain ls (newest first); each suffix is a node too.
`Inv E w G`: node, log, press, good, orig, ks, inbox, credit, plan, name, pack, refused, born, rise, joins, evs, noActs, taint. `Le w v`: what only grows.
`Then E w G i n`: the world u just after block i meets Inv, lies below w and has the mail of that block.
Results: step_ok, run_ok, run_inv, run_then, run_le, run_split. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
variable {W : Type} [DecidableEq W] {c : Core W}

structure Link (c : Core W) where
  blk : c.Blk
  tab : Tab c
  id : Nat
  ep : Nat
  pl : W → Bool      -- ids of closed plans when the block was mined

def Link.exec (l : Link c) : List (Exec c) :=
  (c.txs l.blk).map fun t => ⟨c.head t, c.moves l.blk (look l.tab) t, l.id, l.ep, l.pl (c.head t).txid⟩

def wits (w : World c) : Tab c := w.KF ++ ((w.packs.filterMap id).flatMap (·.tab) ++ w.disks.flatMap (·.2.2))

/-- how plan number r was born: its first record, the time, the tape and the request in names -/
structure Birth (c : Core W) where
  r : Nat
  x : PlanRec c
  t : Nat
  tape : Nat
  q : IReq W

/-- what the world does not keep: requests put to devices, births of plans -/
structure Ghost (c : Core W) where
  Q : List (Nat × c.SReq) := []
  B : List (Birth c) := []

def Ghost.step (G : Ghost c) (w v : World c) : Move c → Ghost c
  | .press r _ => { G with Q := ((w.plan? r).map fun x => (x.p, c.sreq x.plan x.p)).toList ++ G.Q }
  | .join r .. => { G with Q := ((v.plan? r).map fun x => (x.p, c.sreq x.plan x.p)).toList ++ G.Q }
  | .pressX p s => { G with Q := (p, s) :: G.Q }
  | .plan _ _ _ q tape => { G with B := G.B ++ (v.plan? w.plans.length).toList.map fun x => ⟨w.plans.length, x, w.t, tape, q⟩ }
  | _ => G

def Ev.tape : Ev → Nat
  | .plan (tape := k) .. => k
  | _ => 0

def Ev.joins : Ev → Option Nat
  | .join r .. => some r
  | _ => none
def Ev.uses : Ev → Option Nat
  | .join r .. => some r
  | .press r .. => some r
  | _ => none
def Ev.opens : Ev → Option (Nat × Nat)
  | .plan r _ _ i o .. => some (r, i.length + o.length)
  | _ => none
def Ev.proves : Ev → Option (Nat × Nat)
  | .prove _ r f .. => some (r, f)
  | _ => none
/-- the event records the sizes of request q -/
def Ev.Of (q : Req c.Note W) : Ev → Prop
  | .plan _ _ _ i o pub cap _ _ len x .. => i.length = q.ins.length ∧ o.map (·.2.1) = q.outs.map (·.2.1) ∧
      pub = q.pub ∧ cap = q.cap ∧ len = q.memo.length ∧ x = q.ext
  | _ => False

variable (E : Env W)

def Ghost.run (G : Ghost c) : World c → List (Move c) → Ghost c
  | _, [] => G
  | w, m :: r => match LedgerRules.step E w m with
    | some v => (G.step w v m).run v r
    | none => G
def ghost (ms : List (Move c)) : Ghost c := Ghost.run E {} (World.start c) ms

def Birth.co (b : Birth c) : Nat → W := E.coin (if b.tape = 0 then b.t else b.tape - 1)

def SigOk (w : World c) (s : W × W) : Prop := sigOk E w w.log s = true
def Good (w : World c) (y : c.Fact × c.Wit) : Prop := ∃ s, c.R y.1 y.2 = some s ∧ ∀ x ∈ s, SigOk E w x
/-- the table answers exactly the facts fs -/
def Covers (tab : Tab c) (fs : List c.Fact) : Prop :=
  tab.map Prod.fst = fs ∧ ∀ y ∈ tab, look tab y.1 = some y.2

inductive Wch (w : World c) : List (Link c) → Nat → Node c → Prop
  | nil : w.nodes[0]? = some ⟨[0], [], c.init, [], true⟩ → Wch w [] 0 ⟨[0], [], c.init, [], true⟩
  | cons {ls i n} {l : Link c} {st fs ss cl} : Wch w ls i n → i < l.id → l.ep = nextEpoch c n →
      c.apply n.st l.blk = some (st, fs, ss) → Covers l.tab fs →
      (∀ y ∈ l.tab, y ∈ wits w ∧ Good E w y) → (∀ x ∈ ss, SigOk E w x) →
      extOk w n ((c.txs l.blk).map c.head) = true →
      (cl = l.exec.all (·.planned) ∧ ∀ id, l.pl id = true → ∃ r x, w.plan? r = some x ∧ x.closed = true ∧ x.id = some id) →
      w.nodes[l.id]? = some ⟨l.id :: n.path, l.blk :: n.chain, st, n.exec ++ l.exec, cl⟩ →
      Wch w (l :: ls) l.id ⟨l.id :: n.path, l.blk :: n.chain, st, n.exec ++ l.exec, cl⟩

/-- party p's device answered request s with display D and signatures ss; s is a plan's or the coalition wrote it -/
structure Pressed (w : World c) (G : Ghost c) (p : Nat) (s : c.SReq) (D : Display c.Note W)
    (ss : List (W × W)) : Prop where
  req : (p, s) ∈ G.Q
  sign : device c E p s = some (D, ss)
  press : (p, D) ∈ w.presses
  log : ∀ x ∈ ss, x ∈ w.log
  party : ∃ a ∈ E.accts, a.1 = p
  src : (∃ r x, w.plan? r = some x ∧ x.p = p ∧ c.sreq x.plan x.p = s ∧ x.txid = some D.txid) ∨
    ∃ Kn, Kn <:+ w.K ∧ can E Kn (c.docSReq s) = true

def CreditOk (w : World c) (y : Acct × c.Note × Nat) : Prop :=
  y.1 ∈ E.accts ∧ ∃ n dk box, w.nodes[y.2.2]? = some n ∧ (y.1, y.2.1) ∈ box ∧
    (c.accept (keys c E y.1.1) dk n.chain box (y.1, y.2.1)).1 = true ∧ (∃ j ∈ n.path, (y.1, y.2.1, j) ∈ w.inbox) ∧
    ∃ pre, pre <+: w.inbox ∧ box = inboxAt { w with inbox := pre } y.1.1 n

/-- the inputs of request q are party p's and credited on the branch of n -/
def Funded (w : World c) (n : Node c) (p : Nat) (q : Req c.Note W) : Prop :=
  ∀ y ∈ q.ins, y.1.1 = p ∧ ∃ j ∈ n.path, (y.1, y.2, j) ∈ w.credits

/-- the order lists each action of request q once -/
def Shuffled (q : Req c.Note W) (order : List Nat) : Prop :=
  order.length = q.ins.length + q.outs.length ∧ ∀ j < order.length, j ∈ order

structure BirthOk (w : World c) (b : Birth c) : Prop where
  t : b.t < w.t
  r : b.r < w.plans.length
  tape : b.tape ≤ b.t ∧ ∃ e ∈ w.ev, e.tape = b.tape
  made : ∃ n dk dk', w.nodes[b.x.tip]? = some n ∧ Funded w n b.x.p b.x.req ∧
    c.part (keys c E b.x.p) dk n.chain b.x.req (fun i => b.co E (2 * i)) = some (b.x.plan, b.x.part, dk')
  outs : b.x.req.outs.map (·.2) =
    b.q.outs.zipIdx.map fun (o, i) => (o.2.1, if o.2.2 = 0 then b.co E (2 * i + 1) else E.nseed (o.2.2 - 1))
  seeds : b.x.seeds = (b.q.outs.map (·.2.2)).filter (· != 0)
  align : b.x.outs = align (c.made b.x.plan 0).1 b.x.req.outs
  opn : b.x.closed = false ∧ b.x.alone = true ∧ b.x.mixed = false
  party : ∃ a ∈ E.accts, a.1 = b.x.p
  coin : c.joint = true ∨ b.x.req.ext.coin % 2 = 0 ∨ coinOwner b.x.req.ext.coin = b.x.p
  acts : acts w [b.r] = b.x.req.ins.length + b.x.req.outs.length
  ev : ∃ e ∈ w.ev, e.Of b.x.req

structure PlanOk (w : World c) (G : Ghost c) (x : PlanRec c) (b : Birth c) : Prop where
  same : x.p = b.x.p ∧ x.tip = b.x.tip ∧ x.req = b.x.req ∧ x.part = b.x.part ∧
    (x.closed = true → x.outs = b.x.outs.map (·.map (c.closeOut x.plan))) ∧ x.seeds = b.x.seeds
  opn : x.closed = false → x = b.x
  join : x.closed = true → ∃ (ps hos : List c.Part) (order : List Nat), c.join b.x.plan (ps ++ hos) order = some x.plan ∧
      (∀ a ∈ ps, ∃ z ∈ G.B, z.x.part = a) ∧ x.alone = (ps.isEmpty && hos.isEmpty) ∧ x.mixed = !hos.isEmpty ∧
      (x.alone = true → Shuffled x.req order) ∧ (c.joint = false → x.alone = true)
  ev : x.closed = true → ∃ e ∈ w.ev, e.joins = some b.r
  req : x.closed = true → (x.p, c.sreq x.plan x.p) ∈ G.Q
  id : x.id = if x.closed then (c.sign (E.seed x.p) (c.sreq x.plan x.p)).map (·.1.txid) else none
  idle : x.txid = none → x.sigs = []
  press : ∀ id, x.txid = some id → x.closed = true ∧
    ∃ D, Pressed E w G x.p (c.sreq x.plan x.p) D x.sigs ∧ D.txid = id

/-- note m is an output of plan r when it was built, its change at some fee once closed, or an output once closed -/
def Src (w : World c) (G : Ghost c) (r : Nat) (m : c.Note) : Prop :=
  (∃ b ∈ G.B, b.r = r ∧ m ∈ (c.made b.x.plan 0).1) ∨
  (∃ x f, w.plan? r = some x ∧ x.closed = true ∧ m ∈ (c.made x.plan f).2) ∨
  ∃ x, w.plan? r = some x ∧ x.closed = true ∧ some m ∈ x.outs

structure NameOk (w : World c) (G : Ghost c) (y : Name c) : Prop where
  nid : ∀ m, y.note = some m → c.nid m = y.nid
  src : ∀ r, y.src = some r → ∃ m, y.note = some m ∧ Src w G r m

/-- a refused request: the host built nothing, or could not close what it built -/
def RefOk (w : World c) (y : Nat × Req c.Note W) : Prop :=
  ∃ n p dk co, w.nodes[y.1]? = some n ∧ Funded w n p y.2 ∧ (∃ a ∈ E.accts, a.1 = p) ∧
    (∃ e ∈ w.ev, e.Of y.2) ∧
    ∀ z, c.part (keys c E p) dk n.chain y.2 co = some z → ∃ order, Shuffled y.2 order ∧ c.join z.1 [] order = none

/-- honest packs: a plan's, or made from honest packs by the stranger's code -/
inductive Hon (w : World c) : PackRec c → Prop
  | plan {k r} : k.plan = some r → Hon w k
  | agg {k n op t st} {ks : List (PackRec c)} : (∀ h ∈ ks, some h ∈ w.packs) → (∀ h ∈ ks, Hon w h) → w.nodes[k.tip]? = some n →
      c.agg n.chain op (ks.map (·.pack)) (E.coin t) = some (k.pack, st) →
      (match op with | .lift dp => n.path[dp]? | _ => ks.head?.map (·.anchor)) = some k.anchor →
      k.was = ks.flatMap (fun x => x.anchor :: x.was) ∧ k.oks = oksIn k.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) → Hon w k

structure PackOk (w : World c) (k : PackRec c) : Prop where
  cov : Covers k.tab (c.claims k.pack).1
  hon : k.hon = true → Hon E w k
  oks : ∀ r, k.plan = some r → k.was = [] ∧ ∃ x, w.plan? r = some x ∧ x.txid.isSome = true ∧ approval x ⊆ k.oks
  made : ∀ r, k.plan = some r → ∃ x n dk fee depth t st dk', ∃ hs : List (PackRec c),
    w.plan? r = some x ∧ x.txid.isSome = true ∧ w.nodes[k.tip]? = some n ∧ n.path[depth]? = some k.anchor ∧
    (∀ h ∈ hs, some h ∈ w.packs) ∧
    c.prove (keys c E x.p) dk n.chain x.plan x.sigs (hs.map (·.pack)) fee depth (E.coin t) = some (k.pack, st, dk') ∧
    ∀ f y, .own f y ∈ st → (f, y) ∈ wits w

/-- who may have written the steps st with knowledge Kn: the coalition, a host on its pressed plan, a service or stranger -/
inductive By (w : World c) : Option (List W) → Steps c → Prop
  | adv {Kn st} : Kn <:+ w.K → By w (some Kn) st
  | host {r x dk ch hs fee dp t z e} : w.plan? r = some x → x.txid.isSome = true →
      c.prove (keys c E x.p) dk ch x.plan x.sigs hs fee dp (E.coin t) = some z → e ∈ w.ev → e.proves = some (r, fee) → (∃ n ∈ w.nodes, n.chain = ch) →
      By w none z.2.1
  | serve {Kn ch q co} : By w Kn (c.serve ch q co).1
  | store {Kn ch} : By w Kn (c.store ch)
  | agg {Kn ch op ks co z} : c.agg ch op ks co = some z → By w Kn z.2
/-- the origin of a table entry -/
inductive From (w : World c) : c.Fact × c.Wit → Prop
  | own {Kn st f y} : By E w Kn st → .own f y ∈ st → (∀ k, Kn = some k → can E k (c.docWit y) = true) → From w (f, y)
  | via {Kn st op ps prem y} : By E w Kn st → .via op ps ∈ st → (∀ k, Kn = some k → can E k (c.docOp op) = true) → (∀ z ∈ prem, From w z) → c.post op prem = some y → From w y

/-- what stands behind the record of an honest block and of a service's post -/
def EvOk (w : World c) : Ev → Prop
  | .block b _ _ vs _ hon ok => hon = true → ok = true → ∃ n ks, w.nodes[b]? = some n ∧ vs.mapM w.pack? = some ks ∧
      n.chain.head? = some (c.mkBlk n.chain.tail (ks.map (·.pack)))
  | .absorb _ _ u hon => hon = true → u < w.packs.length ∧ ∀ k, w.pack? u = some k →
      ∃ ch q t, (c.serve ch q (E.coin t)).2 = some k.pack
  | _ => True

structure Inv (w : World c) (G : Ghost c) : Prop where
  node : ∀ i n, w.nodes[i]? = some n → ∃ ls, Wch E w ls i n
  log : ∀ x ∈ w.log, ∃ p s D ss, Pressed E w G p s D ss ∧ x ∈ ss
  press : ∀ y ∈ w.presses, ∃ s ss, Pressed E w G y.1 s y.2 ss
  good : ∀ y ∈ wits w, Good E w y
  orig : ∀ y ∈ wits w, From E w y
  ks : ∀ x ∈ w.KS, SigOk E w x
  inbox : ∀ y ∈ w.inbox, y.1 ∈ E.accts
  credit : ∀ y ∈ w.credits, CreditOk E w y
  plan : ∀ r x, w.plan? r = some x → ∃ b ∈ G.B, b.r = r ∧ PlanOk E w G x b
  name : ∀ y ∈ w.names, NameOk w G y
  pack : ∀ k, some k ∈ w.packs → PackOk E w k
  refused : ∀ y ∈ w.refused, RefOk E w y
  born : ∀ b ∈ G.B, BirthOk E w b
  rise : G.B.Pairwise fun a b => a.t < b.t ∧ a.r < b.r
  joins : ∀ e ∈ w.ev, ∀ r, e.uses = some r → r < w.plans.length
  evs : ∀ e ∈ w.ev, EvOk E w e
  noActs : ∀ r, w.plans.length ≤ r → acts w [r] = 0
  taint : ∀ j ∈ w.taint, j < w.packs.length ∧ ∀ k, w.pack? j = some k → k.hon = false

structure Le (w v : World c) : Prop where
  t : w.t ≤ v.t := by exact Nat.le_refl _
  nodes : w.nodes <+: v.nodes := by exact List.prefix_refl _
  log : w.log <:+ v.log := by exact List.suffix_refl _
  presses : w.presses <:+ v.presses := by exact List.suffix_refl _
  K : w.K <:+ v.K := by exact List.suffix_refl _
  KF : w.KF <:+ v.KF := by exact List.suffix_refl _
  KS : w.KS <:+ v.KS := by exact List.suffix_refl _
  ev : w.ev <:+ v.ev := by exact List.suffix_refl _
  plen : w.plans.length ≤ v.plans.length := by exact Nat.le_refl _
  acts : ∀ r < w.plans.length, acts v [r] = acts w [r] := by exact fun _ _ => rfl
  pressed : ∀ r x, w.plan? r = some x → x.txid.isSome = true → v.plan? r = some x := by exact fun _ _ h _ => h
  closed : ∀ r x, w.plan? r = some x → x.closed = true → ∃ id ss, v.plan? r = some { x with txid := id, sigs := ss } := by
    exact fun _ x h _ => ⟨x.txid, x.sigs, h⟩
  packs : w.packs <+: v.packs := by exact List.prefix_refl _
  asks : w.asks <+: v.asks := by exact List.prefix_refl _
  disks : w.disks <+: v.disks := by exact List.prefix_refl _
  inbox : w.inbox <+: v.inbox := by exact List.prefix_refl _
  credits : w.credits <:+ v.credits := by exact List.suffix_refl _
  bad : w.bad <:+ v.bad := by exact List.suffix_refl _
  paks : w.paks <:+ v.paks := by exact List.suffix_refl _
  got : w.got <+: v.got := by exact List.prefix_refl _
  refused : w.refused <:+ v.refused := by exact List.suffix_refl _

structure GLe (G G' : Ghost c) : Prop where
  Q : G.Q ⊆ G'.Q
  B : G.B <+: G'.B

/-- what pressed plans address to accounts in block i has been delivered -/
def Mail (u : World c) (i : Nat) (n : Node c) : Prop :=
  ∀ x ∈ n.exec, x.node = i → x.planned = (planOf u x.head.txid).isSome ∧
    ∀ m ∈ madeBy u x.head, ∀ a, acctOf c E (c.owner m) = some a → (a, m, i) ∈ u.inbox

def Then (w : World c) (G : Ghost c) (i : Nat) (n : Node c) : Prop :=
  ∃ u G0, Inv E u G0 ∧ Le u w ∧ GLe G0 G ∧ u.nodes.length = i + 1 ∧ u.nodes[i]? = some n ∧ Mail E u i n

/-! ### monotonicity -/
variable {E}
theorem pre_get {α} {a b : List α} (h : a <+: b) {i : Nat} {x} (g : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  have := (List.getElem?_eq_some_iff.1 g).1
  rw [List.getElem?_append_left this]; exact g

theorem Le.refl (w : World c) : Le w w := {}
theorem Le.trans {u v w : World c} (a : Le u v) (b : Le v w) : Le u w where
  t := Nat.le_trans a.t b.t
  nodes := a.nodes.trans b.nodes
  log := a.log.trans b.log
  presses := a.presses.trans b.presses
  K := a.K.trans b.K
  KF := a.KF.trans b.KF
  KS := a.KS.trans b.KS
  ev := a.ev.trans b.ev
  plen := Nat.le_trans a.plen b.plen
  acts r h := (b.acts r (Nat.lt_of_lt_of_le h a.plen)).trans (a.acts r h)
  pressed r x h g := b.pressed r x (a.pressed r x h g) g
  closed r x h g := let ⟨_, _, p⟩ := a.closed r x h g; (b.closed r _ p g :)
  packs := a.packs.trans b.packs
  asks := a.asks.trans b.asks
  disks := a.disks.trans b.disks
  inbox := a.inbox.trans b.inbox
  credits := a.credits.trans b.credits
  bad := a.bad.trans b.bad
  paks := a.paks.trans b.paks
  got := a.got.trans b.got
  refused := a.refused.trans b.refused

theorem GLe.refl (G : Ghost c) : GLe G G := ⟨fun _ => id, List.prefix_refl _⟩
theorem GLe.trans {a b d : Ghost c} (x : GLe a b) (y : GLe b d) : GLe a d := ⟨fun _ h => y.Q (x.Q h), x.B.trans y.B⟩

variable {w v : World c} {G G' : Ghost c}

theorem plan?_iff {r x} : w.plan? r = some x ↔ w.plans[r]? = some (some x) := Option.join_eq_some_iff
theorem pack?_iff {r x} : w.pack? r = some x ↔ w.packs[r]? = some (some x) := Option.join_eq_some_iff
theorem pack?_mem {r x} (h : w.pack? r = some x) : some x ∈ w.packs := List.mem_of_getElem? (pack?_iff.1 h)
theorem mem_plans {x} : some x ∈ w.plans ↔ ∃ r, w.plan? r = some x := by simp only [plan?_iff, List.mem_iff_getElem?]
theorem mem_planL {r x} : (x, r) ∈ w.planL ↔ w.plan? r = some x := by
  simp [World.planL, plan?_iff, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨_, _, a, _, b, d, e⟩ => by subst b d e; exact a, fun a => ⟨_, _, a, _, rfl, rfl, rfl⟩⟩
theorem mem_packL {r x} : (x, r) ∈ w.packL ↔ w.pack? r = some x := by
  simp [World.packL, pack?_iff, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨_, _, a, _, b, d, e⟩ => by subst b d e; exact a, fun a => ⟨_, _, a, _, rfl, rfl, rfl⟩⟩

theorem mem_plansOf {id x r} : (x, r) ∈ plansOf w id ↔ w.plan? r = some x ∧ x.id = some id := by
  simp only [plansOf, List.mem_filter, mem_planL, beq_iff_eq]
theorem mem_madeBy {h : Head W} {m} : m ∈ madeBy w h ↔ ∃ r x, w.plan? r = some x ∧ x.id = some h.txid ∧
    m ∈ madeAll c x.plan h.fee := by
  simp only [madeBy, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨fun ⟨⟨x, r⟩, a, b⟩ => ⟨r, x, (mem_plansOf.1 a).1, (mem_plansOf.1 a).2, b⟩,
    fun ⟨r, x, a, b, d⟩ => ⟨(x, r), mem_plansOf.2 ⟨a, b⟩, d⟩⟩

theorem mem_wits {y} : y ∈ wits w ↔ y ∈ w.KF ∨ (∃ k, some k ∈ w.packs ∧ y ∈ k.tab) ∨ ∃ d ∈ w.disks, y ∈ d.2.2 := by
  simp only [wits, List.mem_append, List.mem_flatMap, List.mem_filterMap, id, exists_eq_right]

theorem Le.wits (le : Le w v) {y} (h : y ∈ wits w) : y ∈ wits v := by
  rcases mem_wits.1 h with h | ⟨k, a, b⟩ | ⟨d, a, b⟩
  · exact mem_wits.2 (.inl (le.KF.subset h))
  · exact mem_wits.2 (.inr (.inl ⟨k, le.packs.subset a, b⟩))
  · exact mem_wits.2 (.inr (.inr ⟨d, le.disks.subset a, b⟩))

theorem Le.honest (le : Le w v) {x} (h : honestKey E v x = true) : honestKey E w x = true := by
  simp only [honestKey, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h ⊢
  obtain ⟨a, p, q, r⟩ := h
  exact ⟨a, p, fun g => q (le.bad.subset g), r⟩

theorem sigOk_iff {held : List (W × W)} {s} : sigOk E w held s = true ↔ s ∈ held ∨ honestKey E w s.1 = false := by
  simp only [sigOk, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true']

theorem SigOk.of_log {s} (h : s ∈ w.log) : SigOk E w s := sigOk_iff.2 (.inl h)
/-- a signature under an honest key is in the log -/
theorem SigOk.log {s} (h : SigOk E w s) (k : honestKey E w s.1 = true) : s ∈ w.log :=
  (sigOk_iff.1 h).resolve_right (by simp [k])
theorem SigOk.mono (le : Le w v) {s} (h : SigOk E w s) : SigOk E v s := by
  rcases sigOk_iff.1 h with h | h
  · exact .of_log (le.log.subset h)
  · refine sigOk_iff.2 (.inr ?_)
    cases g : honestKey E v s.1 with
    | false => rfl
    | true => rw [le.honest g] at h; cases h
theorem SigOk.held {held : List (W × W)} (hh : ∀ x ∈ held, SigOk E w x) {s} (h : sigOk E w held s = true) :
    SigOk E w s := (sigOk_iff.1 h).elim (hh s) fun g => sigOk_iff.2 (.inr g)

theorem Good.mono (le : Le w v) {y} (h : Good E w y) : Good E v y :=
  let ⟨s, a, b⟩ := h; ⟨s, a, fun x hx => (b x hx).mono le⟩

theorem By.mono (le : Le w v) {Kn st} (h : By E w Kn st) : By E v Kn st := by
  cases h with
  | adv a => exact .adv (a.trans le.K)
  | host a b d e f g => exact .host (le.pressed _ _ a b) b d (le.ev.subset e) f (let ⟨n, p, q⟩ := g; ⟨n, le.nodes.subset p, q⟩)
  | serve => exact .serve
  | store => exact .store
  | agg a => exact .agg a
theorem From.mono (le : Le w v) {y} (h : From E w y) : From E v y := by
  induction h with
  | own a b d => exact .own (a.mono le) b d
  | via a m k _ b ih => exact .via (a.mono le) m k ih b
variable (E) in
def Fine (w : World c) (y : c.Fact × c.Wit) : Prop := Good E w y ∧ From E w y
theorem Fine.mono (le : Le w v) {y} (h : Fine E w y) : Fine E v y := ⟨h.1.mono le, h.2.mono le⟩

theorem extOk_mono (le : Le w v) {n hs} (h : extOk w n hs = true) : extOk v n hs = true := by
  simp only [extOk, List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro x hx
  obtain ⟨a, b⟩ := h x hx
  refine ⟨a, ?_⟩
  split
  · rename_i g; simpa only [g, ite_true] using b
  · rename_i g
    simp only [g, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at b ⊢
    exact ⟨b.1, b.2.imp id fun ⟨y, q, r⟩ => ⟨y, le.presses.subset q, r⟩⟩

theorem Wch.mono (le : Le w v) {ls i n} (h : Wch E w ls i n) : Wch E v ls i n := by
  induction h with
  | nil h => exact .nil (pre_get le.nodes h)
  | cons _ lt ep ap cov gd ss ex cl nd ih =>
    refine .cons ih lt ep ap cov (fun y hy => ⟨le.wits (gd y hy).1, (gd y hy).2.mono le⟩)
      (fun x hx => (ss x hx).mono le) (extOk_mono le ex) ⟨cl.1, fun id h => ?_⟩ (pre_get le.nodes nd)
    obtain ⟨r, x, a, b⟩ := cl.2 id h
    obtain ⟨_, _, d⟩ := le.closed r x a b.1
    exact ⟨r, _, d, b⟩

theorem device_some {p s D ss} (h : device c E p s = some (D, ss)) : ∃ ss', c.sign (E.seed p) s = some (D, ss') ∧
    ∀ y, y ∈ ss ↔ y ∈ ss' ∧ ((∀ a ∈ E.accts, vkOf c E a ≠ y.1) ∨ ∃ a ∈ E.accts, a.1 = p ∧ vkOf c E a = y.1) := by
  obtain ⟨⟨D', ss'⟩, a, b⟩ := Option.map_eq_some_iff.1 h
  cases b
  exact ⟨ss', a, fun y => by simp only [List.mem_filter, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, bne_iff_ne, beq_iff_eq]⟩

theorem Then.mono (le : Le w v) (hG : GLe G G') {i n} (h : Then E w G i n) : Then E v G' i n :=
  let ⟨u, G0, a, b, d, e⟩ := h; ⟨u, G0, a, b.trans le, d.trans hG, e⟩

theorem Pressed.mono (le : Le w v) (hG : GLe G G') {p s D ss} (h : Pressed E w G p s D ss) : Pressed E v G' p s D ss := by
  refine ⟨hG.Q h.req, h.sign, le.presses.subset h.press, fun x hx => le.log.subset (h.log x hx), h.party, ?_⟩
  rcases h.src with ⟨r, x, a, b, d, e⟩ | ⟨Kn, a, b⟩
  · exact .inl ⟨r, x, le.pressed r x a (by simp [e]), b, d, e⟩
  · exact .inr ⟨Kn, a.trans le.K, b⟩

theorem CreditOk.mono (le : Le w v) {y} (h : CreditOk E w y) : CreditOk E v y :=
  let ⟨a, n, dk, box, p, q, r, ⟨j, s, t⟩, z, x, y⟩ := h; ⟨a, n, dk, box, pre_get le.nodes p, q, r, ⟨j, s, le.inbox.subset t⟩, z, x.trans le.inbox, y⟩

theorem Funded.mono (le : Le w v) {n p q} (h : Funded w n p q) : Funded v n p q :=
  fun y hy => let ⟨p, j, q, r⟩ := h y hy; ⟨p, j, q, le.credits.subset r⟩

theorem BirthOk.mono (le : Le w v) {b} (h : BirthOk E w b) : BirthOk E v b :=
  { h with
    t := Nat.lt_of_lt_of_le h.t le.t
    r := Nat.lt_of_lt_of_le h.r le.plen
    tape := let ⟨a, e, p, q⟩ := h.tape; ⟨a, e, le.ev.subset p, q⟩
    ev := let ⟨e, p, q⟩ := h.ev; ⟨e, le.ev.subset p, q⟩
    acts := (le.acts _ h.r).trans h.acts
    made := let ⟨n, dk, dk', a, b, d⟩ := h.made; ⟨n, dk, dk', pre_get le.nodes a, b.mono le, d⟩ }

theorem PlanOk.mono (le : Le w v) (hG : GLe G G') {x b} (h : PlanOk E w G x b) : PlanOk E v G' x b :=
  { h with
    join := fun g => let ⟨ps, hos, o, p, q, r⟩ := h.join g
      ⟨ps, hos, o, p, fun a ha => let ⟨z, s, t⟩ := q a ha; ⟨z, hG.B.subset s, t⟩, r⟩
    ev := fun g => let ⟨e, p, q⟩ := h.ev g; ⟨e, le.ev.subset p, q⟩
    req := fun g => hG.Q (h.req g)
    press := fun id g => let ⟨a, D, p, q⟩ := h.press id g; ⟨a, D, p.mono le hG, q⟩ }

/-- a plan with an id is closed and its device would show that id -/
theorem PlanOk.of_id {x b id} (h : PlanOk E w G x b) (e : x.id = some id) : x.closed = true ∧
    ∃ D ss, c.sign (E.seed x.p) (c.sreq x.plan x.p) = some (D, ss) ∧ D.txid = id := by
  rw [h.id] at e
  split at e
  · obtain ⟨z, p, q⟩ := Option.map_eq_some_iff.1 e; exact ⟨‹_›, z.1, z.2, p, q⟩
  · cases e
theorem PlanOk.id_of {x b id} (h : PlanOk E w G x b) (e : x.txid = some id) : x.id = some id := by
  obtain ⟨a, D, p, q⟩ := h.press id e
  obtain ⟨_, s, _⟩ := device_some p.sign
  simp [h.id, a, s, q]

theorem Src.mono (le : Le w v) (hG : GLe G G') {r m} (h : Src w G r m) : Src v G' r m :=
  h.imp (fun ⟨b, p, q⟩ => ⟨b, hG.B.subset p, q⟩) (.imp (fun ⟨x, f, p, q, s⟩ => let ⟨_, _, t⟩ := le.closed r x p q; ⟨_, f, t, q, s⟩)
    fun ⟨x, p, q, s⟩ => let ⟨_, _, t⟩ := le.closed r x p q; ⟨_, t, q, s⟩)

theorem NameOk.mono (le : Le w v) (hG : GLe G G') {y} (h : NameOk w G y) : NameOk v G' y :=
  ⟨h.nid, fun r g => let ⟨m, p, q⟩ := h.src r g; ⟨m, p, q.mono le hG⟩⟩

theorem RefOk.mono (le : Le w v) {y} (h : RefOk E w y) : RefOk E v y :=
  let ⟨n, p, dk, co, a, b, d, ⟨e, g, j⟩, k⟩ := h
  ⟨n, p, dk, co, pre_get le.nodes a, b.mono le, d, ⟨e, le.ev.subset g, j⟩, k⟩

theorem Hon.mono (le : Le w v) {k} (h : Hon E w k) : Hon E v k := by
  induction h with
  | plan e => exact .plan e
  | agg a _ b d e f ih => exact .agg (fun h hh => le.packs.subset (a h hh)) ih (pre_get le.nodes b) d e f

theorem PackOk.mono (le : Le w v) {k} (h : PackOk E w k) : PackOk E v k where
  cov := h.cov
  hon g := (h.hon g).mono le
  oks r g := let ⟨a, x, b, d, e⟩ := h.oks r g; ⟨a, x, le.pressed r x b d, d, e⟩
  made r g := by
    obtain ⟨x, n, dk, fee, dp, t, st, dk', hs, a, b, d, e, f, g⟩ := h.made r g
    exact ⟨x, n, dk, fee, dp, t, st, dk', hs, le.pressed r x a b, b, pre_get le.nodes d, e,
      fun h hh => le.packs.subset (f h hh), g.1, fun f y a => le.wits (g.2 f y a)⟩

variable (E) in
/-- every record of v is old or justified -/
structure Nx (w : World c) (G : Ghost c) (v : World c) (G' : Ghost c) : Prop where
  le : Le w v := by exact {}
  gle : GLe G G' := by exact .refl _
  node : ∀ i n, v.nodes[i]? = some n → w.nodes[i]? = some n ∨ ∃ ls, Wch E v ls i n := by exact fun _ _ h => .inl h
  log : ∀ x ∈ v.log, x ∈ w.log ∨ ∃ p s D ss, Pressed E v G' p s D ss ∧ x ∈ ss := by exact fun _ h => .inl h
  press : ∀ y ∈ v.presses, y ∈ w.presses ∨ ∃ s ss, Pressed E v G' y.1 s y.2 ss := by exact fun _ h => .inl h
  good : ∀ y ∈ wits v, y ∈ wits w ∨ Fine E v y := by exact fun _ h => .inl h
  ks : ∀ x ∈ v.KS, x ∈ w.KS ∨ SigOk E v x := by exact fun _ h => .inl h
  inbox : ∀ y ∈ v.inbox, y ∈ w.inbox ∨ y.1 ∈ E.accts := by exact fun _ h => .inl h
  credit : ∀ y ∈ v.credits, y ∈ w.credits ∨ CreditOk E v y := by exact fun _ h => .inl h
  plan : ∀ r x, v.plan? r = some x → w.plan? r = some x ∨ ∃ b ∈ G'.B, b.r = r ∧ PlanOk E v G' x b := by
    exact fun _ _ h => .inl h
  name : ∀ y ∈ v.names, y ∈ w.names ∨ NameOk v G' y := by exact fun _ h => .inl h
  pack : ∀ k, some k ∈ v.packs → some k ∈ w.packs ∨ PackOk E v k := by exact fun _ h => .inl h
  refused : ∀ y ∈ v.refused, y ∈ w.refused ∨ RefOk E v y := by exact fun _ h => .inl h
  born : ∀ b ∈ G'.B, b ∈ G.B ∨ BirthOk E v b := by exact fun _ h => .inl h
  rise : (G.B.Pairwise fun a b => a.t < b.t ∧ a.r < b.r) → G'.B.Pairwise fun a b => a.t < b.t ∧ a.r < b.r := by exact id
  joins : ∀ e ∈ v.ev, e ∈ w.ev ∨ ∀ r, e.uses = some r → r < v.plans.length := by exact fun _ h => .inl h
  evs : ∀ e ∈ v.ev, e ∈ w.ev ∨ EvOk E v e := by exact fun _ h => .inl h
  noActs : ∀ r, v.plans.length ≤ r → acts v [r] = acts w [r] := by exact fun _ _ => rfl
  taint : ∀ j ∈ v.taint, j ∈ w.taint ∨ j < v.packs.length ∧ ∀ k, v.pack? j = some k → k.hon = false := by
    exact fun _ h => .inl h

theorem Le.pack? (le : Le w v) {j} (h : j < w.packs.length) : v.pack? j = w.pack? j := by
  obtain ⟨t, e⟩ := le.packs
  rw [World.pack?, ← e, List.getElem?_append_left h, World.pack?]

theorem mapM_mono {α β} {f g : α → Option β} (h : ∀ x y, f x = some y → g x = some y) :
    ∀ {l : List α} {r}, l.mapM f = some r → l.mapM g = some r
  | [], _, e => e
  | a :: l, r, e => by
    rw [List.mapM_cons] at e ⊢
    cases p : f a with
    | none => simp [p] at e
    | some b =>
      cases q : l.mapM f with
      | none => simp [p, q] at e
      | some t => rw [h a b p, mapM_mono h q, ← e, p, q]

theorem EvOk.mono (le : Le w v) {e} (h : EvOk E w e) : EvOk E v e := by
  cases e with
  | block => exact fun a b => let ⟨n, ks, p, q, s⟩ := h a b; ⟨n, ks, pre_get le.nodes p,
      mapM_mono (fun _ _ x => pack?_iff.2 (pre_get le.packs (pack?_iff.1 x))) q, s⟩
  | absorb => exact fun a => let ⟨p, q⟩ := h a; ⟨Nat.lt_of_lt_of_le p le.packs.length_le, fun k x => q k (le.pack? p ▸ x)⟩
  | _ => trivial

theorem Inv.next (h : Inv E w G) (x : Nx E w G v G') : Inv E v G' where
  node i n g := (x.node i n g).elim (fun g => let ⟨ls, a⟩ := h.node i n g; ⟨ls, a.mono x.le⟩) id
  log y g := (x.log y g).elim
    (fun g => let ⟨p, s, D, ss, a, b⟩ := h.log y g; ⟨p, s, D, ss, a.mono x.le x.gle, b⟩) id
  press y g := (x.press y g).elim (fun g => let ⟨s, ss, a⟩ := h.press y g; ⟨s, ss, a.mono x.le x.gle⟩) id
  good y g := (x.good y g).elim (fun g => (h.good y g).mono x.le) (·.1)
  orig y g := (x.good y g).elim (fun g => (h.orig y g).mono x.le) (·.2)
  ks y g := (x.ks y g).elim (fun g => (h.ks y g).mono x.le) id
  inbox y g := (x.inbox y g).elim (h.inbox y) id
  credit y g := (x.credit y g).elim (fun g => (h.credit y g).mono x.le) id
  plan r y g := (x.plan r y g).elim
    (fun g => let ⟨b, p, q, s⟩ := h.plan r y g; ⟨b, x.gle.B.subset p, q, s.mono x.le x.gle⟩) id
  name y g := (x.name y g).elim (fun g => (h.name y g).mono x.le x.gle) id
  pack y g := (x.pack y g).elim (fun g => (h.pack y g).mono x.le) id
  refused y g := (x.refused y g).elim (fun g => (h.refused y g).mono x.le) id
  born b g := (x.born b g).elim (fun g => (h.born b g).mono x.le) id
  rise := x.rise h.rise
  joins e g := (x.joins e g).elim (fun g r a => Nat.lt_of_lt_of_le (h.joins e g r a) x.le.plen) id
  noActs r g := (x.noActs r g).trans (h.noActs r (Nat.le_trans x.le.plen g))
  taint j g := (x.taint j g).elim (fun g => let ⟨a, b⟩ := h.taint j g
    ⟨Nat.lt_of_lt_of_le a x.le.packs.length_le, fun k e => b k (x.le.pack? a ▸ e)⟩) id
  evs e g := (x.evs e g).elim (fun g => (h.evs e g).mono x.le) id

/-! ### tables -/
theorem mapM_cons_some {α β} {f : α → Option β} {a l r} (h : (a :: l).mapM f = some r) :
    ∃ b t, f a = some b ∧ l.mapM f = some t ∧ r = b :: t := by
  rw [List.mapM_cons] at h
  cases p : f a with
  | none => simp [p] at h
  | some b =>
    cases q : l.mapM f with
    | none => simp [p, q] at h
    | some t => simp [p, q] at h; exact ⟨b, t, rfl, rfl, h.symm⟩

theorem mapM_mem {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by simp at h; subst h; cases hy
  | a :: l, r, h, y, hy => by
    obtain ⟨b, t, p, q, rfl⟩ := mapM_cons_some h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, p⟩
    · obtain ⟨x, u, v⟩ := mapM_mem q y hy; exact ⟨x, List.mem_cons_of_mem _ u, v⟩

theorem mapM_isEmpty {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → l.isEmpty = r.isEmpty
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by obtain ⟨b, t, _, _, rfl⟩ := mapM_cons_some h; rfl

theorem mapM_length {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by obtain ⟨b, t, _, q, rfl⟩ := mapM_cons_some h; exact congrArg (· + 1) (mapM_length q)

theorem mapM_all {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → ∀ x ∈ l, ∃ y ∈ r, f x = some y
  | [], _, _, _, hx => nomatch hx
  | a :: l, r, h, x, hx => by
    obtain ⟨b, t, p, q, rfl⟩ := mapM_cons_some h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, p⟩
    · obtain ⟨y, u, v⟩ := mapM_all q x hx; exact ⟨y, List.mem_cons_of_mem _ u, v⟩

theorem mapM_pack {is : List Nat} {r} (h : is.mapM w.pack? = some r) : ∀ y ∈ r, some y ∈ w.packs :=
  fun y hy => let ⟨_, _, g⟩ := mapM_mem h y hy; pack?_mem g

theorem look_mem {tab : Tab c} {f x} (h : look tab f = some x) : (f, x) ∈ tab := by
  simp only [look, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, y⟩, a, rfl⟩ := h
  have := List.find?_some a
  simp only [beq_iff_eq] at this
  subst this
  exact List.mem_of_find?_eq_some a

theorem look_of_mem {tab : Tab c} {y} (h : y ∈ tab) : ∃ x, look tab y.1 = some x := by
  cases g : tab.find? (·.1 == y.1) with
  | some z => exact ⟨z.2, by simp [look, g]⟩
  | none => exact absurd (List.find?_eq_none.1 g y h) (by simp)

theorem restrict_fst {tab : Tab c} : ∀ {fs tb}, restrict tab fs = some tb → tb.map Prod.fst = fs
  | [], tb, h => by simp [restrict] at h; subst h; rfl
  | f :: fs, tb, h => by
    obtain ⟨b, t, p, q, rfl⟩ := mapM_cons_some h
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 p
    simp [restrict_fst q]

theorem restrict_look {tab tb : Tab c} {fs} (h : restrict tab fs = some tb) : ∀ y ∈ tb, look tab y.1 = some y.2 := by
  intro y hy
  obtain ⟨f, _, p⟩ := mapM_mem h y hy
  obtain ⟨x, q, rfl⟩ := Option.map_eq_some_iff.1 p
  exact q

theorem restrict_sub {tab tb : Tab c} {fs} (h : restrict tab fs = some tb) : ∀ y ∈ tb, y ∈ tab :=
  fun y hy => look_mem (restrict_look h y hy)

theorem restrict_cov {tab tb : Tab c} {fs} (h : restrict tab fs = some tb) : Covers tb fs := by
  refine ⟨restrict_fst h, fun y hy => ?_⟩
  obtain ⟨x, p⟩ := look_of_mem hy
  have := (restrict_look h _ (look_mem p)).symm.trans (restrict_look h y hy)
  rw [p]; exact this

/-- each demanded fact has its witness in the table -/
theorem Covers.look {tab : Tab c} {fs f} (h : Covers tab fs) (hf : f ∈ fs) : ∃ x, look tab f = some x ∧ (f, x) ∈ tab := by
  rw [← h.1] at hf
  obtain ⟨y, a, rfl⟩ := List.mem_map.1 hf
  exact ⟨y.2, h.2 y a, a⟩

theorem guard_some {p : Prop} [Decidable p] {u} : (guard p : Option Unit) = some u ↔ p := by
  unfold guard; split <;> simp_all

theorem bind_some {α β} {a : Option α} {f : α → Option β} {y} (h : (a >>= f) = some y) : ∃ x, a = some x ∧ f x = some y := by
  cases a with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem ite_none {α} {b : Bool} {o : Option α} {y} (h : (if b then none else o) = some y) : b = false ∧ o = some y := by
  cases b
  · exact ⟨rfl, h⟩
  · cases h

theorem ite_none' {α} {p : Prop} [Decidable p] {o : Option α} {y} (h : (if p then none else o) = some y) : o = some y := by
  split at h
  · cases h
  · exact h

theorem ite_some {α} {b : Bool} {o : Option α} {y} (h : (if b then o else none) = some y) : b = true ∧ o = some y := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

theorem runSteps_good {Kn} {held : List (W × W)} (hh : ∀ x ∈ held, SigOk E w x) :
    ∀ {st : Steps c} {tab tb : Tab c}, runSteps E w Kn held tab st = some tb → (∀ y ∈ tab, Good E w y) → ∀ y ∈ tb, Good E w y
  | [], tab, tb, h, g => by simp only [runSteps, Option.some.injEq] at h; exact h ▸ g
  | .own f x :: r, tab, tb, h, g => by
    rw [runSteps] at h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨s, a, h⟩ := bind_some h
    obtain ⟨_, b, h⟩ := bind_some h
    refine runSteps_good hh h fun y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨s, a, fun z hz => .held hh (List.all_eq_true.1 (guard_some.1 b) z hz)⟩
    · exact g y hy
  | .via op ps :: r, tab, tb, h, g => by
    rw [runSteps] at h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨prem, hp, h⟩ := bind_some h
    obtain ⟨⟨f, x⟩, -, h⟩ := bind_some h
    obtain ⟨s, a, h⟩ := bind_some h
    obtain ⟨_, b, h⟩ := bind_some h
    refine runSteps_good hh h fun y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · refine ⟨s, a, fun z hz => ?_⟩
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (guard_some.1 b)).2 z hz
      obtain ⟨y, hy, m⟩ := List.mem_flatMap.1 (List.contains_iff_mem.1 this)
      obtain ⟨s', p, q⟩ := g y (restrict_sub hp y hy)
      exact q z (by simpa [p] using m)
    · exact g y hy

theorem runSteps_from {Kn held all} (b : By E v Kn all) : ∀ {st : Steps c} {tab tb : Tab c}, st ⊆ all →
    runSteps E w Kn held tab st = some tb → (∀ y ∈ tab, From E v y) → ∀ y ∈ tb, From E v y
  | [], _, _, _, h, g => by cases h; exact g
  | .own f x :: r, tab, tb, s, h, g => by
    rw [runSteps] at h
    obtain ⟨_, a, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    refine runSteps_from b (List.cons_subset.1 s).2 h (List.forall_mem_cons.2 ⟨.own b (s List.mem_cons_self) ?_, g⟩)
    rintro k rfl; exact (Bool.and_eq_true_iff.1 (guard_some.1 a)).1
  | .via op ps :: r, tab, tb, s, h, g => by
    rw [runSteps] at h
    obtain ⟨_, a, h⟩ := bind_some h
    obtain ⟨prem, hp, h⟩ := bind_some h
    obtain ⟨⟨f, x⟩, po, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    exact runSteps_from b (List.cons_subset.1 s).2 h
      (List.forall_mem_cons.2 ⟨.via b (s List.mem_cons_self) (by rintro k rfl; exact (Bool.and_eq_true_iff.1 (guard_some.1 a)).1) (fun z hz => g z (restrict_sub hp z hz)) po, g⟩)

theorem runSteps_fine {Kn held st tab tb} (le : Le w v) (b : By E v Kn st) (hh : ∀ x ∈ held, SigOk E w x)
    (h : runSteps E w Kn held tab st = some tb) (g : ∀ y ∈ tab, Fine E w y) : ∀ y ∈ tb, Fine E v y := fun y hy =>
  ⟨(runSteps_good hh h (fun y hy => (g y hy).1) y hy).mono le,
    runSteps_from b (fun _ => id) h (fun y hy => (g y hy).2.mono le) y hy⟩

theorem sigOk_congr (hb : v.bad = w.bad) : sigOk E v = sigOk E w := by
  funext held s; simp only [sigOk, honestKey, hb]
theorem runSteps_bad (hb : v.bad = w.bad) {Kn held} :
    ∀ (st : Steps c) (tab : Tab c), runSteps E v Kn held tab st = runSteps E w Kn held tab st
  | [], _ => rfl
  | .own f x :: r, tab => by simp only [runSteps, sigOk_congr hb, runSteps_bad hb r]
  | .via op ps :: r, tab => by simp only [runSteps, runSteps_bad hb r]

theorem runSteps_own {Kn held} : ∀ {st : Steps c} {tab tb : Tab c}, runSteps E w Kn held tab st = some tb →
    (∀ y ∈ tab, y ∈ tb) ∧ ∀ f y, .own f y ∈ st → (f, y) ∈ tb
  | [], _, _, h => by cases h; exact ⟨fun _ => id, nofun⟩
  | .own f x :: r, tab, tb, h => by
    rw [runSteps] at h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨a, b⟩ := runSteps_own h
    refine ⟨fun y hy => a y (List.mem_cons_of_mem _ hy), fun g y hy => ?_⟩
    rcases List.mem_cons.1 hy with e | e
    · cases e; exact a _ List.mem_cons_self
    · exact b g y e
  | .via op ps :: r, tab, tb, h => by
    rw [runSteps] at h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨⟨f, x⟩, -, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨_, -, h⟩ := bind_some h
    obtain ⟨a, b⟩ := runSteps_own h
    exact ⟨fun y hy => a y (List.mem_cons_of_mem _ hy), fun g y hy => b g y ((List.mem_cons.1 hy).resolve_left nofun)⟩

theorem diskOf_wits {p d} : ∀ y ∈ (diskOf w p d).2, y ∈ wits w := by
  intro y hy
  unfold diskOf at hy
  split at hy
  · cases hy
  · cases g : (w.disks.filter (·.1 == p))[d - 1]? with
    | none => simp [g] at hy
    | some z =>
      simp only [g, Option.map_some, Option.getD_some] at hy
      exact mem_wits.2 (.inr (.inr ⟨z, (List.mem_filter.1 (List.mem_of_getElem? g)).1, hy⟩))

theorem packs_wits {ks : List (PackRec c)} (h : ∀ k ∈ ks, some k ∈ w.packs) : ∀ y ∈ ks.flatMap (·.tab), y ∈ wits w :=
  fun _ hy => let ⟨k, a, b⟩ := List.mem_flatMap.1 hy; mem_wits.2 (.inr (.inl ⟨k, h k a, b⟩))

/-! ### primitive updates -/
variable (E) in
structure Ok (u w : World c) (G : Ghost c) : Prop where
  le : Le u w
  inv : Inv E w G
  past : ∀ i n, w.nodes[i]? = some n → u.nodes[i]? = some n ∨ Then E w G i n

variable {u : World c}
theorem Inv.ok (h : Inv E w G) : Ok E w w G := ⟨.refl w, h, fun _ _ => .inl⟩
theorem Ok.trans (h : Ok E u w G) (hG : GLe G G') (g : Ok E w v G') : Ok E u v G' :=
  ⟨h.le.trans g.le, g.inv, fun i n a => (g.past i n a).elim (fun a => (h.past i n a).imp id (Then.mono g.le hG)) .inr⟩
theorem Ok.next (h : Ok E u w G) (x : Nx E w G v G') (e : v.nodes = w.nodes := by rfl) : Ok E u v G' :=
  h.trans x.gle ⟨x.le, h.inv.next x, fun _ _ a => .inl (e ▸ a)⟩
theorem Inv.goods (h : Inv E w G) {tab : Tab c} (g : ∀ y ∈ tab, y ∈ wits w) : ∀ y ∈ tab, Fine E w y :=
  fun y hy => ⟨h.good y (g y hy), h.orig y (g y hy)⟩
theorem Inv.kf (h : Inv E w G) : ∀ y ∈ w.KF, Fine E w y := h.goods fun _ a => mem_wits.2 (.inl a)

theorem fold_inv {α β} {P : β → Prop} {f : β → α → β} :
    ∀ (xs : List α) (b : β), (∀ b, ∀ x ∈ xs, P b → P (f b x)) → P b → P (xs.foldl f b)
  | [], _, _, h => h
  | x :: xs, b, hf, h => fold_inv xs _ (fun b y hy => hf b y (List.mem_cons_of_mem _ hy)) (hf b x List.mem_cons_self h)

theorem emit_K (e d) : w.K <:+ (w.emit e d).K :=
  fold_inv (P := (w.K <:+ ·)) _ _ (fun l x _ h => by split; exact h; exact h.trans (List.suffix_cons ..)) (List.suffix_refl _)

theorem acts_emit (e d r) : acts (w.emit e d) [r] = ((e.opens.filter (·.1 == r)).map (·.2)).getD 0 + acts w [r] := by
  cases e with
  | plan r' =>
    by_cases q : r' = r
    · simp [acts, World.emit, Ev.opens, q, Option.filter_some]
    · simp [acts, World.emit, Ev.opens, q, Option.filter_some, List.count_singleton, Ne.symm q]
  | _ => simp [acts, World.emit, Ev.opens]

theorem Ok.emit (h : Ok E u w G) (e d) (he : ∀ r, e.uses = some r → r < w.plans.length := by exact nofun)
    (ho : e.opens = none := by rfl) (hx : EvOk E w e := by first | exact trivial | exact nofun | exact fun _ => nofun) :
    Ok E u (w.emit e d) G :=
  have a : ∀ r, acts (w.emit e d) [r] = acts w [r] := fun r => by rw [acts_emit, ho]; exact Nat.zero_add _
  have le : Le w (w.emit e d) := { t := Nat.le_succ _, ev := List.suffix_cons .., K := emit_K e d, acts := fun r _ => a r }
  h.next { le
           evs := fun _ hy => (List.mem_cons.1 hy).elim (fun a => .inr (by cases a; exact hx.mono le)) .inl
           noActs := fun r _ => a r
           joins := fun _ hy => (List.mem_cons.1 hy).elim (fun a => .inr (a ▸ he)) .inl }

theorem all_doc {e d} (h : ∀ d, Ok E u (w.emit e d) G) : Ok E u (w.emit e d) G := h d

theorem Ok.req (h : Ok E u w G) (l) : Ok E u w { G with Q := l ++ G.Q } :=
  h.next { gle := ⟨fun _ => List.mem_append_right _, List.prefix_refl _⟩ }

theorem nameS_ok {P : Name c → Prop}
    (hP : ∀ y x, P y → P x → y.nid = x.nid → P { y with note := y.note <|> x.note, ref := y.ref <|> x.ref }) :
    ∀ (xs : List (Name c)) (w : World c), (∀ x ∈ xs, P x) → (∀ y ∈ w.names, P y) → ∀ y ∈ (w.nameS xs).names, P y
  | [], _, _, h => h
  | x :: xs, w, g, h => by
    have gx := g x List.mem_cons_self
    refine nameS_ok hP xs (w.nameS [x]) (fun z hz => g z (List.mem_cons_of_mem _ hz)) fun y hy => ?_
    simp only [World.nameS, List.foldl_cons, List.foldl_nil] at hy
    split at hy
    · obtain ⟨z, a, rfl⟩ := List.mem_map.1 hy
      split
      · rename_i b
        exact hP z _ (h z a) gx (by simpa using b)
      · exact h z a
    · rcases List.mem_append.1 hy with a | a
      · exact h y a
      · cases List.mem_singleton.1 a; exact gx

theorem Ok.nameS (h : Ok E u w G) {xs} (g : ∀ x ∈ xs, NameOk w G x) : Ok E u (w.nameS xs) G := by
  have le : Le w (w.nameS xs) := {}
  refine h.next { le, name := fun y hy => .inr ((nameS_ok (fun y x a b d => ⟨fun m t => ?_, fun r t => ?_⟩)
    xs w g h.inv.name y hy).mono le (.refl _)) }
  · cases e : y.note with
    | none => rw [e] at t; exact (b.nid m t).trans d.symm
    | some k => rw [e] at t; cases t; exact a.nid _ e
  · obtain ⟨m, p, q⟩ := a.src r t
    exact ⟨m, by rw [p]; rfl, q⟩

theorem Ok.name (h : Ok E u w G) {ns src} (ref) (g : ∀ r, src = some r → ∀ m ∈ ns, Src w G r m) :
    Ok E u (w.name ns src ref) G := by
  refine h.nameS fun x hx => ?_
  obtain ⟨m, a, rfl⟩ := List.mem_map.1 hx
  exact ⟨fun _ e => by cases e; rfl, fun r e => ⟨m, rfl, g r e m a⟩⟩

theorem Ok.name0 (h : Ok E u w G) (ns ref) : Ok E u (w.name ns none ref) G := h.name ref nofun

theorem Ok.save (h : Ok E u w G) (p d) {tab} (g : ∀ y ∈ tab, Fine E u y) : Ok E u (w.save p d tab) G := by
  have le : Le w (w.save p d tab) := { disks := List.prefix_append .. }
  refine h.next { le, good := fun y hy => ?_ }
  rcases mem_wits.1 hy with a | a | ⟨z, a, b⟩
  · exact .inl (mem_wits.2 (.inl a))
  · exact .inl (mem_wits.2 (.inr (.inl a)))
  · rcases List.mem_append.1 a with a | a
    · exact .inl (mem_wits.2 (.inr (.inr ⟨z, a, b⟩)))
    · cases List.mem_singleton.1 a; exact .inr ((g y b).mono (h.le.trans le))

theorem Ok.kf (h : Ok E u w G) {tab} (g : ∀ y ∈ tab, Fine E u y) : Ok E u { w with KF := tab ++ w.KF } G := by
  have le : Le w { w with KF := tab ++ w.KF } := { KF := List.suffix_append .. }
  refine h.next { le, good := fun y hy => ?_ }
  rcases mem_wits.1 hy with a | a
  · rcases List.mem_append.1 a with a | a
    · exact .inr ((g y a).mono (h.le.trans le))
    · exact .inl (mem_wits.2 (.inl a))
  · exact .inl (mem_wits.2 (.inr a))

theorem Ok.ks (h : Ok E u w G) {ss} (g : ∀ y ∈ ss, SigOk E u y) : Ok E u { w with KS := ss ++ w.KS } G :=
  have le : Le w { w with KS := ss ++ w.KS } := { KS := List.suffix_append .. }
  h.next { le, ks := fun y hy => (List.mem_append.1 hy).elim (fun a => .inr ((g y a).mono (h.le.trans le))) .inl }

theorem Ok.pack (h : Ok E u w G) {ks} (g : ∀ k, some k ∈ ks → PackOk E w k ∧ ∀ y ∈ k.tab, Fine E u y) :
    Ok E u { w with packs := w.packs ++ ks } G := by
  have le : Le w { w with packs := w.packs ++ ks } := { packs := List.prefix_append .. }
  refine h.next { le, pack := fun y hy => ?_, good := fun y hy => ?_ }
  · rcases mem_wits.1 hy with a | ⟨z, a, b⟩ | a
    · exact .inl (mem_wits.2 (.inl a))
    · rcases List.mem_append.1 a with a | a
      · exact .inl (mem_wits.2 (.inr (.inl ⟨z, a, b⟩)))
      · exact .inr (((g z a).2 y b).mono (h.le.trans le))
    · exact .inl (mem_wits.2 (.inr (.inr a)))
  · exact (List.mem_append.1 hy).imp id fun a => (g y a).1.mono le

theorem Ok.ask (h : Ok E u w G) (a b) : Ok E u { w with asks := w.asks ++ a, heard := b } G :=
  h.next { le := { asks := List.prefix_append .. } }

theorem Ok.mail (h : Ok E u w G) {a} (g : ∀ y ∈ a, y.1 ∈ E.accts) : Ok E u { w with inbox := w.inbox ++ a } G :=
  h.next { le := { inbox := List.prefix_append .. }, inbox := fun y hy => (List.mem_append.1 hy).imp id (g y) }

theorem Ok.credit (h : Ok E u w G) {ys} (g : ∀ y ∈ ys, CreditOk E w y) : Ok E u { w with credits := ys ++ w.credits } G :=
  have le : Le w { w with credits := ys ++ w.credits } := { credits := List.suffix_append .. }
  h.next { le, credit := fun y hy => (List.mem_append.1 hy).elim (fun a => .inr ((g y a).mono le)) .inl }

theorem Ok.refuse (h : Ok E u w G) {ys} (g : ∀ y ∈ ys, RefOk E w y) : Ok E u { w with refused := ys ++ w.refused } G :=
  have le : Le w { w with refused := ys ++ w.refused } := { refused := List.suffix_append .. }
  h.next { le, refused := fun y hy => (List.mem_append.1 hy).elim (fun a => .inr ((g y a).mono le)) .inl }

theorem Ok.got (h : Ok E u w G) (a) : Ok E u { w with got := w.got ++ a } G :=
  h.next { le := { got := List.prefix_append .. } }

theorem Ok.pak (h : Ok E u w G) (a) : Ok E u { w with paks := a ++ w.paks } G :=
  h.next { le := { paks := List.suffix_append .. } }

theorem Ok.hkeys (h : Ok E u w G) (a) : Ok E u { w with hkeys := a } G := h.next {}

theorem Ok.kc (h : Ok E u w G) (a) : Ok E u { w with KC := a } G := h.next {}
theorem Ok.sent (h : Ok E u w G) (a) : Ok E u { w with sent := a } G := h.next {}
theorem Ok.taint (h : Ok E u w G) {l} (g : ∀ j ∈ l, j < w.packs.length ∧ ∀ k, w.pack? j = some k → k.hon = false) :
    Ok E u { w with taint := l ++ w.taint } G :=
  h.next { taint := fun j hj => (List.mem_append.1 hj).elim (fun a => .inr (g j a)) .inl }

theorem Ok.tick (h : Ok E u w G) : Ok E u { w with t := w.t + 1 } G := h.next { le := { t := Nat.le_succ _ } }

theorem Ok.bad (h : Ok E u w G) (p) : Ok E u { w with bad := p :: w.bad } G :=
  h.next { le := { bad := List.suffix_cons .. } }

theorem get_snoc {α} {l : List α} {a x} {i : Nat} (h : (l ++ [a])[i]? = some x) : l[i]? = some x ∨ i = l.length ∧ x = a := by
  by_cases g : i < l.length
  · rw [List.getElem?_append_left g] at h; exact .inl h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt g)] at h
    have := (List.getElem?_eq_some_iff.1 h).1
    have e : i - l.length = 0 := by simpa using this
    rw [e] at h
    exact .inr ⟨by omega, (Option.some.inj h).symm⟩

/-- a plan number is given out, with or without a plan -/
theorem Ok.plan (h : Ok E u w G) (o : Option (Birth c)) (e d) {k} (ho : e.opens = some (w.plans.length, k)) (hu : e.uses = none)
    (g : ∀ b, o = some b → b.r = w.plans.length ∧ b.t = w.t ∧ b.x.txid = none ∧ (b.x.sigs = [] ∧ b.x.id = none) ∧
      (acts (w.emit e d) [b.r] = k → BirthOk E (World.emit { w with plans := w.plans ++ [some b.x] } e d) b)) :
    Ok E u (World.emit { w with plans := w.plans ++ [o.map (·.x)] } e d) { G with B := G.B ++ o.toList } := by
  have kp : ∀ r x, w.plan? r = some x → World.plan? { w with plans := w.plans ++ [o.map (·.x)] } r = some x :=
    fun _ _ a => plan?_iff.2 (pre_get (List.prefix_append ..) (plan?_iff.1 a))
  have ac : ∀ r, r ≠ w.plans.length → acts (w.emit e d) [r] = acts w [r] := fun r a => by
    simp [acts_emit, ho, Option.filter_some, Ne.symm a]
  have bo : ∀ b, o = some b → BirthOk E (World.emit { w with plans := w.plans ++ [o.map (·.x)] } e d) b := by
    rintro b rfl
    obtain ⟨a, _, _, _, f⟩ := g b rfl
    exact f (by simp [acts_emit, ho, a, Option.filter_some, h.inv.noActs])
  refine h.next
    { le := { t := Nat.le_succ _, ev := List.suffix_cons .., K := emit_K (w := w) e d, plen := by simp [World.emit]
              acts := fun r a => ac r (Nat.ne_of_lt a), pressed := fun r x a _ => kp r x a
              closed := fun r x a _ => ⟨_, _, kp r x a⟩ }
      gle := ⟨fun _ => id, List.prefix_append ..⟩
      noActs := fun r a => ac r (by simp [World.emit] at a; omega)
      joins := fun _ hy => (List.mem_cons.1 hy).elim (fun a => .inr (by simp [a, hu])) .inl
      evs := fun _ hy => (List.mem_cons.1 hy).elim (fun a => .inr (by cases a; cases e <;> first | trivial | cases ho)) .inl
      born := fun z hz => (List.mem_append.1 hz).imp id fun a => bo z (Option.mem_toList.1 a)
      plan := fun r y hy => ?_, rise := fun a => ?_ }
  · refine (get_snoc (plan?_iff.1 hy)).imp plan?_iff.2 fun ⟨p, q⟩ => ?_
    obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.1 q.symm
    obtain ⟨hr, _, h1, h2, _⟩ := g b rfl
    have := (bo b rfl).opn.1
    exact ⟨b, by simp, hr.trans p.symm, ⟨rfl, rfl, rfl, rfl, by simp [this], rfl⟩, fun _ => rfl, by simp [this], by simp [this],
      by simp [this], by simp [this, h2.2], fun _ => h2.1, by simp [h1]⟩
  · refine List.pairwise_append.2 ⟨a, by cases o <;> simp, fun z hz y hy => ?_⟩
    obtain ⟨hr, ht, _⟩ := g y (Option.mem_toList.1 hy)
    exact ⟨ht ▸ (h.inv.born z hz).t, hr ▸ (h.inv.born z hz).r⟩

theorem plan?_set_ne {r i o} (e : r ≠ i) : World.plan? { w with plans := w.plans.set r o } i = w.plan? i := by
  simp only [World.plan?, List.getElem?_set_ne e]
theorem plan?_set_self {r x o} (a : w.plan? r = some x) : World.plan? { w with plans := w.plans.set r o } r = o := by
  simp only [World.plan?, List.getElem?_set_self (List.getElem?_eq_some_iff.1 (plan?_iff.1 a)).1, Option.join_some]

theorem le_set {r o} (p : ∀ x, w.plan? r = some x → x.txid.isSome = true → o = some x)
    (q : ∀ x, w.plan? r = some x → x.closed = true → ∃ id ss, o = some { x with txid := id, sigs := ss }) :
    Le w { w with plans := w.plans.set r o } where
  plen := by simp
  pressed i x a g := by
    by_cases e : r = i
    · subst e; rw [plan?_set_self a]; exact p x a g
    · rw [plan?_set_ne e]; exact a
  closed i x a g := by
    by_cases e : r = i
    · subst e; rw [plan?_set_self a]; exact q x a g
    · rw [plan?_set_ne e]; exact ⟨_, _, a⟩

theorem get_set {α} {l : List α} {r i : Nat} {y z} (h : (l.set r y)[i]? = some z) : l[i]? = some z ∨ i = r ∧ z = y := by
  by_cases e : r = i
  · subst e
    have := (List.getElem?_eq_some_iff.1 h).1
    rw [List.getElem?_set_self (by simpa using this)] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne e] at h; exact .inl h

/-- an open plan is replaced or dropped -/
theorem Ok.setPlan (h : Ok E u w G) {r : Nat} {o} (a : ∀ x, w.plan? r = some x → x.closed = false)
    (g : ∀ y, o = some y → ∃ b ∈ G.B, b.r = r ∧ PlanOk E w G y b) : Ok E u { w with plans := w.plans.set r o } G := by
  have le : Le w { w with plans := w.plans.set r o } := by
    refine le_set (fun x p q => ?_) fun x p q => by simp [a x p] at q
    obtain ⟨id, e⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨_, _, _, po⟩ := h.inv.plan r x p
    exact absurd (po.press id e).1 (by simp [a x p])
  refine h.next { le, plan := fun i y hy => (get_set (plan?_iff.1 hy)).imp plan?_iff.2 fun ⟨p, q⟩ => ?_ }
  obtain ⟨b, s, t, po⟩ := g y q.symm
  exact ⟨b, s, t.trans p.symm, po.mono le (.refl _)⟩

theorem Ok.ite {b : Bool} (h : b = true → Ok E u w G) (g : b = false → Ok E u v G) : Ok E u (if b then w else v) G := by
  cases b
  · exact g rfl
  · exact h rfl

/-! ### blocks -/
theorem Wch.at {ls i n} (h : Wch E w ls i n) : w.nodes[i]? = some n := by cases h <;> assumption

theorem planOf_some {id r} (h : planOf w id = some r) : ∃ x, w.plan? r = some x ∧ x.id = some id := by
  obtain ⟨lt, a, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  obtain ⟨x, p, q⟩ := (Option.any_eq_true _ _).1 a
  exact ⟨x, plan?_iff.2 (p ▸ List.getElem?_eq_getElem lt), by simpa using q⟩

theorem Inv.closed (i : Inv E w G) {r x id} (a : w.plan? r = some x) (e : x.id = some id) : x.closed = true :=
  let ⟨_, _, _, po⟩ := i.plan r x a; (po.of_id e).1
theorem Inv.id_of (i : Inv E w G) {r x id} (a : w.plan? r = some x) (e : x.txid = some id) : x.id = some id :=
  let ⟨_, _, _, po⟩ := i.plan r x a; po.id_of e

theorem acctOf_mem {x a} (h : acctOf c E x = some a) : a ∈ E.accts := List.mem_of_find?_eq_some h

theorem Wch.node_le {ls i n} (h : Wch E w ls i n) : ∀ x ∈ n.exec, x.node ≤ i := by
  induction h with
  | nil => nofun
  | cons _ lt _ _ _ _ _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.1 hx with a | a
    · exact Nat.le_trans (ih x a) (Nat.le_of_lt lt)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 a; exact Nat.le_refl _

theorem extend_planned (i : Inv E w G) {tip b tab held n tb ss} (x : extend E w tip b tab held = some (n, tb, ss)) :
    ∀ y ∈ n.exec, y.node = w.nodes.length → y.planned = (planOf w y.head.txid).isSome := by
  obtain ⟨n0, a, x⟩ := bind_some x
  obtain ⟨⟨st, fs, ss'⟩, -, x⟩ := bind_some x
  obtain ⟨tb', -, x⟩ := bind_some x
  obtain ⟨_, -, x⟩ := bind_some x
  cases x
  intro y hy e
  rcases List.mem_append.1 hy with g | g
  · obtain ⟨ls, wc⟩ := i.node tip n0 a
    have := wc.node_le y g
    have := (List.getElem?_eq_some_iff.1 a).1
    omega
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 g; rfl

theorem Ok.node (h : Ok E u w G) (hn : w.nodes = u.nodes) (i : Inv E u G) {tip b tab held n tb ss}
    (x : extend E u tip b tab held = some (n, tb, ss)) (g : ∀ y ∈ tab, Fine E u y) (hh : ∀ y ∈ held, SigOk E u y)
    (hm : Mail E w w.nodes.length n) : Ok E u { w with nodes := w.nodes ++ [n], KF := tb ++ w.KF, KS := ss ++ w.KS } G := by
  unfold extend at x
  obtain ⟨n0, a, x⟩ := bind_some x
  obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := bind_some x
  obtain ⟨tb', re, x⟩ := bind_some x
  obtain ⟨_, gd, x⟩ := bind_some x
  have gd := guard_some.1 gd
  rw [Bool.and_eq_true, List.all_eq_true] at gd
  cases x
  have gt : ∀ y ∈ tb, Fine E u y := fun y hy => g y (restrict_sub re y hy)
  have gs : ∀ y ∈ ss, SigOk E u y := fun y hy => .held hh (gd.1 y hy)
  have h1 := (h.kf gt).ks gs
  suffices i1 : Inv E _ G from h1.trans (.refl _) ⟨{ nodes := List.prefix_append .. }, i1, fun j m hj =>
    (get_snoc hj).imp id fun ⟨p, q⟩ => ⟨_, G, i1, .refl _, .refl _, by simp [p], hj, by subst p q; exact hm⟩⟩
  refine h1.inv.next { le := { nodes := List.prefix_append .. }, node := fun j m hj => ?_ }
  refine (get_snoc hj).imp id fun ⟨p, q⟩ => ?_
  obtain ⟨ls, wc⟩ := i.node tip n0 a
  generalize hv : ({ w with nodes := _, KF := tb ++ w.KF, KS := ss ++ w.KS } : World c) = v at hj ⊢
  have le : Le u v := h1.le.trans (hv ▸ { nodes := List.prefix_append .. })
  have p : j = u.nodes.length := hn ▸ p
  subst p q
  refine ⟨_ :: ls, .cons (l := ⟨b, tb, u.nodes.length, nextEpoch c n0, fun id => (planOf u id).isSome⟩) (wc.mono le)
    (List.getElem?_eq_some_iff.1 a).1 rfl ap (restrict_cov re) (fun y hy => ⟨?_, (gt y hy).1.mono le⟩)
    (fun y hy => (gs y hy).mono le) (extOk_mono le gd.2) ⟨rfl, fun id cl => ?_⟩ hj⟩
  · exact mem_wits.2 (.inl (hv ▸ List.mem_append_left _ hy))
  · obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 cl
    obtain ⟨x, p, q⟩ := planOf_some e
    obtain ⟨_, _, d⟩ := le.closed r x p (i.closed p q)
    exact ⟨r, _, d, (i.closed p q :), q⟩

theorem src_chg {r x f} (a : w.plan? r = some x) (t : x.closed = true) {ns : List c.Note} (s : ∀ m ∈ ns, m ∈ (c.made x.plan f).2) :
    ∀ r', some r = some r' → ∀ m ∈ ns, Src w G r' m :=
  fun _ e m hm => by cases e; exact .inr (.inl ⟨x, f, a, t, s m hm⟩)

/-- naming notes one list at a time -/
theorem Ok.names {u : World c} {α} {r : Nat} {ref : α → Option NRef} {f : α → List c.Note} {xs : List α}
    (e : (xs.foldl (fun w x => w.name (f x) (some r) (ref x)) w).names = v.names)
    (h : Ok E u { v with names := w.names } G) (g : ∀ x ∈ xs, ∀ m ∈ f x, Src v G r m) : Ok E u v G := by
  have := fold_inv (P := fun w : World c => Ok E u { v with names := w.names } G)
    (f := fun w x => w.name (f x) (some r) (ref x)) xs w
    (fun _ x hx h => h.name (src := some r) (ref x) fun _ e => by cases e; exact g x hx) h
  rwa [e] at this

theorem fold_names {α} {f : World c → α → World c} (hf : ∀ w x, ∃ ns, f w x = { w with names := ns }) (xs : List α)
    (w : World c) : ∃ ns, xs.foldl f w = { w with names := ns } :=
  fold_inv (P := fun v => ∃ ns, v = { w with names := ns }) xs w
    (fun v x _ ⟨_, e⟩ => let ⟨b, q⟩ := hf v x; ⟨b, by rw [q, e]⟩) ⟨_, rfl⟩

theorem noteAt_chg {r f m} (h : noteAt w (.chg r f) = some m) : Src w G r m := by
  obtain ⟨x, p, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · exact .inr (.inl ⟨x, f, p, ‹_›, List.mem_of_head? h⟩)
  · cases h
theorem Ok.nameChg {u : World c} (h : Ok E u w G) (ss) : Ok E u (w.nameChg ss) G ∧ (w.nameChg ss).nodes = w.nodes ∧ (w.nameChg ss).plans = w.plans := by
  refine fold_inv (P := fun v => Ok E u v G ∧ v.nodes = w.nodes ∧ v.plans = w.plans) _ w (fun v r _ h => ?_) ⟨h, rfl, rfl⟩
  refine fold_inv (P := fun v => Ok E u v G ∧ v.nodes = w.nodes ∧ v.plans = w.plans) _ v (fun v' s e h' => ?_) h
  refine ⟨h'.1.name _ fun _ e m hm => ?_, h'.2⟩
  cases e; exact noteAt_chg (Option.filter_eq_some_iff.1 (Option.mem_toList.1 hm)).1
theorem Ok.nameEmit {u : World c} {e d r ref} (h : Ok E u (w.emit e d) G) : Ok E u ((w.name (noteAt w (.chg r 0)).toList (some r) ref).emit e d) G :=
  h.name (src := some r) (ns := (noteAt w (.chg r 0)).toList) ref fun _ e m hm => by cases e; exact noteAt_chg (f := 0) (Option.mem_toList.1 hm)
theorem nameChg_eq (w : World c) (ss) : ∃ ns, w.nameChg ss = { w with names := ns } :=
  fold_names (fun w _ => fold_names (fun _ _ => ⟨_, rfl⟩) _ w) _ w

theorem addBlock_ok (i : Inv E w G) {tip b tab held packs hon} (g : ∀ y ∈ tab, Fine E w y) (hh : ∀ y ∈ held, SigOk E w y)
    (hb : hon = true → ∃ n ks, w.nodes[tip]? = some n ∧ packs.mapM w.pack? = some ks ∧ b = c.mkBlk n.chain (ks.map (·.pack))) :
    Ok E w (addBlock E w tip b tab held packs hon) G := by
  unfold addBlock
  split
  · exact i.ok.emit _ _
  · rename_i n tb ss x
    replace x := (ite_some x).2
    extract_lets id xs mail w1 w2 fm w3 w4
    have h1 : Ok E w w1 G ∧ w1.nodes = w.nodes ∧ w1.plans = w.plans :=
      i.ok.nameChg (xs.flatMap fun x => x.mv.ins.map sv ++ x.mv.outs ++ x.mv.chg)
    have h2 : Ok E w w2 G := (h1.1.name0 _ _).nameS fun x hx => by
      obtain ⟨_, _, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨nofun, nofun⟩
    have hm : ∀ y ∈ mail, y.1 ∈ E.accts := fun y hy => by
      obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, _, hy⟩ := List.mem_filterMap.1 hy
      obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact acctOf_mem a
    have e1 : w1.nodes.length = id := congrArg List.length h1.2.1
    refine (((h2.mail hm).node h1.2.1 i x g hh fun z hx e => ⟨?_, fun m hm a ha => List.mem_append_right _ ?_⟩).kc _).emit _ _
      nofun rfl fun a _ => ?_
    rotate_right
    · obtain ⟨n0, ks, p, q, rfl⟩ := hb a
      refine ⟨n, ks, e1 ▸ List.getElem?_concat_length,
        mapM_mono (fun _ _ x => pack?_iff.2 (pre_get h2.le.packs (pack?_iff.1 x))) q, ?_⟩
      obtain ⟨n1, a, x⟩ := bind_some x
      obtain ⟨⟨st, fs, ss'⟩, -, x⟩ := bind_some x
      obtain ⟨tb', -, x⟩ := bind_some x
      obtain ⟨_, -, x⟩ := bind_some x
      cases x; cases p.symm.trans a; rfl
    · rw [extend_planned i x z hx (e.trans e1)]; unfold planOf; rw [← h1.2.2]; rfl
    have hm : m ∈ madeBy w z.head := by unfold madeBy plansOf World.planL at hm ⊢; rw [← h1.2.2]; exact hm
    refine List.mem_flatMap.2 ⟨z, List.mem_filter.2 ⟨hx, beq_iff_eq.2 (e.trans e1)⟩, ?_⟩
    exact List.mem_filterMap.2 ⟨m, hm, by rw [ha, ← e1]; rfl⟩

/-! ### moves -/
theorem outs_snd {co : Nat → W} : ∀ {l : List ((Payee W × Nat × Nat) × Nat)} {r},
    l.mapM (fun (x, i) => (payee E w x.1).map fun k =>
      (k, x.2.1, if x.2.2 = 0 then co (2 * i + 1) else E.nseed (x.2.2 - 1))) = some r →
    r.map (·.2) = l.map fun (o, i) => (o.2.1, if o.2.2 = 0 then co (2 * i + 1) else E.nseed (o.2.2 - 1))
  | [], r, h => by simp at h; subst h; rfl
  | (x, i) :: l, r, h => by
    obtain ⟨b, t, p, q, rfl⟩ := mapM_cons_some h
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 p
    rw [List.map_cons, List.map_cons, outs_snd q]

theorem align_mem {m} : ∀ {xs : List (W × Nat × W)} {l : List c.Note}, some m ∈ align l xs → m ∈ l
  | [], _, h => by simp [align] at h
  | x :: r, l, h => by
    rw [align] at h
    split at h
    · rename_i k e
      rcases List.mem_cons.1 h with h | h
      · cases h; exact List.mem_of_find?_eq_some e
      · exact List.mem_of_mem_erase (align_mem h)
    · exact align_mem ((List.mem_cons.1 h).resolve_left nofun)

theorem credited_iff {n a m} : credited w n a m = true ↔ ∃ j ∈ n.path, (a, m, j) ∈ w.credits := by
  simp only [credited, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, _, j⟩, s, ⟨rfl, rfl⟩, t⟩ => ⟨j, t, s⟩, fun ⟨_, t, s⟩ => ⟨_, s, ⟨rfl, rfl⟩, t⟩⟩

theorem ok_plan (i : Inv E w G) {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) :
    Ok E w v (G.step w v (.plan p d tip q tape)) := by
  have e : ∀ o (v : World c), v.plans = w.plans ++ [o] → G.step w v (.plan p d tip q tape) =
      { G with B := G.B ++ o.toList.map fun x => ⟨w.plans.length, x, w.t, tape, q⟩ } := by
    intro o v hv; simp [Ghost.step, World.plan?, hv]
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, g1, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, -, h⟩ := h
  have g1 := guard_some.1 g1
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at g1
  dsimp only at h
  generalize List.eraseDups (w.hkeys ++ _) = hks at h
  have i0 := i.ok.hkeys hks
  split at h
  · cases h
    rw [e none _ rfl]
    exact i0.plan none _ _ rfl rfl nofun
  rename_i ins hi
  have fu : ∀ rq : Req c.Note W, rq.ins = ins → Funded w n p rq := by
    intro rq hq y hy
    obtain ⟨z, a, b⟩ := mapM_mem hi y (hq ▸ hy)
    obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
    exact ⟨g1.2 z a, credited_iff.1 (Option.filter_eq_some_iff.1 b').2⟩
  have sz : ((outs.zip q.outs).map fun x => (acctOf c E x.1.1, x.2.2)).map (·.2.1) = outs.map (·.2.1) := by
    have l : q.outs.length ≤ outs.length := by rw [mapM_length ho, List.length_zipIdx]; exact Nat.le_refl _
    have a := congrArg (List.map (·.2.1)) (List.map_snd_zip l)
    have b := congrArg (List.map (·.1)) (outs_snd ho)
    have d := congrArg (List.map (·.2.1)) (List.zipIdx_map_fst 0 q.outs)
    simp only [List.map_map] at a b d ⊢
    exact a.trans (d.symm.trans b.symm)
  split at h
  · rename_i hp
    cases h
    rw [e none _ rfl]
    refine all_doc fun said => (i0.plan none _ said (by exact rfl) (by exact rfl) nofun).refuse (ys := [_]) fun y hy => ?_
    cases List.mem_singleton.1 hy
    exact ⟨n, p, _, _, hn, fu _ rfl, g1.1.2,
      ⟨_, List.mem_cons_self, (mapM_length hi).symm, sz, rfl, rfl, by simp, rfl⟩, fun z hz => nomatch hp.symm.trans hz⟩
  rename_i pl pt dk hp
  generalize hx : (PlanRec.mk p tip .. : PlanRec c) = x at h
  generalize hev : Ev.plan .. = ev at h
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  let b : Birth c := ⟨w.plans.length, x, w.t, tape, q⟩
  have h0 := fun said => i0.plan (some b) ev said (k := ins.length + outs.length) (by
      subst hev; have := congrArg List.length sz
      simp only [List.length_map] at this
      simp only [Ev.opens, List.length_map, this, mapM_length hi]) (by subst hev; rfl) fun b' e => by
    cases e; subst hx hev
    exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, fun ac => ⟨Nat.lt_succ_self _, by simp [b, World.emit], ⟨g1.1.1.1, _, List.mem_cons_self, rfl⟩,
      ⟨n, _, dk, hn, fu _ rfl, hp⟩, outs_snd ho, rfl, rfl, ⟨rfl, rfl, rfl⟩, g1.1.2, by simpa [IReq.coinOk, or_assoc] using g1.1.1.2, ac,
      ⟨_, List.mem_cons_self, (mapM_length hi).symm, sz, rfl, rfl, by simp [b], rfl⟩⟩⟩
  have sr : ∀ (v : World c) (ns : List c.Note), (∀ m ∈ ns, m ∈ (c.made pl 0).1) →
      ∀ r, some w.plans.length = some r → ∀ m ∈ ns, Src v { G with B := G.B ++ [b] } r m :=
    fun v ns s r e m hm => by cases e; subst hx; exact .inl ⟨b, by simp, rfl, s m hm⟩
  obtain ⟨ns, rfl, h1⟩ : ∃ ns, w1 = { w with names := ns, hkeys := hks } ∧ ∀ said,
      Ok E w { (w.emit ev said) with plans := w.plans ++ [some x], names := ns, hkeys := hks } { G with B := G.B ++ [b] } := by
    subst hw
    refine fold_inv (P := fun v => ∃ ns, v = { w with names := ns, hkeys := hks } ∧ ∀ said,
      Ok E w { (w.emit ev said) with plans := w.plans ++ [some x], names := ns, hkeys := hks } { G with B := G.B ++ [b] }) _ _ ?_ ⟨_, rfl, h0⟩
    rintro _ ⟨o, j⟩ ho ⟨ns, rfl, h⟩
    refine ⟨_, rfl, fun said => (h said).name _ (sr _ _ fun m hm => align_mem (xs := outs) ?_)⟩
    exact Option.mem_toList.1 hm ▸ List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 ho)
  cases h
  rw [e (some x) _ rfl]
  exact all_doc fun said => ((h1 said).name none (sr _ _ fun _ => id)).save p dk (i.goods diskOf_wits)

theorem ok_join (i : Inv E w G) {r hon hos ord} (h : step E w (.join r hon hos ord) = some v) :
    Ok E w v (G.step w v (.join r hon hos ord)) := by
  have i1 := i.ok.req ((v.plan? r).map fun x => (x.p, c.sreq x.plan x.p)).toList
  show Ok E w v { G with Q := _ }
  have rq : ∀ x, v.plan? r = some x → (x.p, c.sreq x.plan x.p) ∈ ((v.plan? r).map fun x => (x.p, c.sreq x.plan x.p)).toList :=
    fun x e => by simp [e]
  generalize Option.toList _ = l at i1 rq ⊢
  replace h := bind_some h; obtain ⟨_, g, h⟩ := h
  have g := guard_some.1 g
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at g
  have op : ∀ x, w.plan? r = some x → x.closed = false := by
    intro x hx
    obtain ⟨b, _, rfl, po⟩ := i.plan r x hx
    refine Bool.eq_false_iff.2 fun cl => ?_
    obtain ⟨e, a, d⟩ := po.ev cl
    have := g.2 e a
    cases e <;> simp_all [Ev.joins]
  have jo := g.1.1.2
  simp only [joinOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, List.contains_eq_mem,
    decide_eq_true_eq, beq_iff_eq, List.length_eq_zero_iff, List.isEmpty_iff] at jo
  have sh : ∀ x, w.plan? r = some x → (hon.isEmpty && hos.isEmpty) = true →
      Shuffled x.req (if ord.isEmpty then List.range (acts w (r :: hon)) else ord) := by
    intro x hx a
    simp only [Bool.and_eq_true, List.isEmpty_iff] at a
    obtain ⟨rfl, rfl⟩ := a
    obtain ⟨b, hb, rfl, po⟩ := i.plan r x hx
    have ac := (i.born b hb).acts
    rw [← po.same.2.2.1] at ac
    split
    · exact ⟨by simp [ac], by simp⟩
    · exact ⟨by rcases jo.1.1.1.2 with (a | a) | a <;> simp_all, jo.1.1.1.1⟩
  dsimp only at h
  generalize hy : (w.plan? r >>= _ : Option (PlanRec c)) = y at h
  generalize hw : List.foldl _ w _ = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
  cases h
  refine all_doc fun d => Ok.nameEmit (Ok.names (congrArg World.names hw :) (((i1.refuse fun z hz => ?_).emit _ d
    (by intro _ e; cases e; exact g.1.1.1)).setPlan op fun z hz => ?_) fun z hz m hm => ?_)
  rotate_right
  · obtain ⟨x', a, b⟩ := List.mem_flatMap.1 hz
    cases Option.mem_toList.1 a
    have b := Option.mem_toList.1 hm ▸ List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 b)
    replace hy := bind_some hy; obtain ⟨x, hx, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨ps, -, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨pl, -, hy⟩ := hy
    exact .inr (.inr ⟨x', plan?_set_self hx, by cases hy; rfl, b⟩)
  rotate_left
  · subst hz
    replace hy := bind_some hy; obtain ⟨x, hx, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨ps, hp, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨pl, hj, hy⟩ := hy
    cases hy
    obtain ⟨b, hb, rfl, po⟩ := i.plan r x hx
    have nt : x.txid = none := by
      cases e : x.txid with
      | none => rfl
      | some id => exact absurd (po.press id e).1 (by simp [op x hx])
    obtain ⟨s1, s2, s3, s4, _, s6⟩ := po.same
    refine ⟨b, hb, rfl, ⟨s1, s2, s3, s4, fun _ => by rw [← po.opn (op x hx)], s6⟩, nofun, fun _ => ⟨ps, hos, _, po.opn (op x hx) ▸ hj, fun a ha => ?_,
      by rw [mapM_isEmpty hp], rfl, sh x hx, fun a => by simpa [a] using jo.1.1.2⟩, fun _ => ⟨_, List.mem_cons_self, rfl⟩,
      fun _ => List.mem_append_left _ (rq _ (plan?_set_self hx)), rfl, po.idle, fun _ e => by simp [nt] at e⟩
    obtain ⟨j, _, e⟩ := mapM_mem hp a ha
    obtain ⟨z, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨b', s, _, po'⟩ := i.plan j z e1
    exact ⟨b', s, po'.same.2.2.2.1 ▸ e2⟩
  · split at hz
    · rename_i k
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at k
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := k
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have hx : w.plan? r = some x := Option.mem_toList.1 hx
      obtain ⟨b, hb, _, po⟩ := i.plan r x hx
      cases po.opn (op x hx)
      obtain ⟨n, dk, dk', p, q, s⟩ := (i.born b hb).made
      refine ⟨n, _, dk, fun i => b.co E (2 * i), p, q, (i.born b hb).party, (i.born b hb).ev, fun z hz => ⟨_, sh _ hx rfl, ?_⟩⟩
      cases s.symm.trans hz
      generalize ite (ord.isEmpty = true) _ _ = od at hy ⊢
      cases e : c.join b.x.plan [] od with
      | none => rfl
      | some pl => simp [hx, e] at hy
    · cases hz

theorem ok_press (i : Inv E w G) {r to} (h : step E w (.press r to) = some v) : Ok E w v (G.step w v (.press r to)) := by
  have i1 := i.ok.req ((w.plan? r).map fun x => (x.p, c.sreq x.plan x.p)).toList
  obtain ⟨lt, h⟩ := ite_none h
  have lt : ∀ ok r', (Ev.press r to ok).uses = some r' → r' < w.plans.length := fun _ _ e => by cases e; simp at lt; exact lt.1
  cases h
  show Ok E w _ { G with Q := _ }
  split
  · exact i1.emit _ _ (lt _)
  rename_i x hx
  obtain ⟨hx, g⟩ := Option.filter_eq_some_iff.1 hx
  dsimp only
  split
  · exact i1.emit _ _ (lt _)
  rename_i D ss hs
  obtain ⟨b, hb, hr, po⟩ := i1.inv.plan r x hx
  refine Ok.emit ?_ _ _ fun r' e => Nat.lt_of_lt_of_eq (lt _ r' e) List.length_set.symm
  have l0 : Le w { w with plans := w.plans.set r (some { x with txid := some D.txid, sigs := ss }) } := by
    refine le_set (fun y a t => ?_) fun y a _ => by cases hx.symm.trans a; exact ⟨_, _, rfl⟩
    cases hx.symm.trans a
    obtain ⟨id, e⟩ := Option.isSome_iff_exists.1 t
    obtain ⟨_, D', p, q⟩ := po.press id e
    cases hs.symm.trans p.sign
    rw [q, ← e]
  generalize hv : ({ w with log := _, presses := _, plans := _ } : World c) = v
  have le : Le w v := hv ▸ l0.trans { log := List.suffix_append .., presses := List.suffix_cons .. }
  have pr : Pressed E v (G.step w v (.press r to)) x.p (c.sreq x.plan x.p) D ss := by
    subst hv
    exact ⟨List.mem_append_left _ (by simp [hx]), hs, List.mem_cons_self, fun _ => List.mem_append_left _,
      po.same.1 ▸ (i1.inv.born b hb).party, .inl ⟨r, _, plan?_set_self hx, rfl, rfl, rfl⟩⟩
  have po := po.mono le (.refl _)
  subst hv
  exact i1.next
    { le
      log := fun _ hy => (List.mem_append.1 hy).elim (fun a => .inr ⟨_, _, D, ss, pr, a⟩) .inl
      press := fun _ hy => (List.mem_cons.1 hy).elim (fun a => .inr (by cases a; exact ⟨_, ss, pr⟩)) .inl
      plan := fun _ _ hy => (get_set (plan?_iff.1 hy)).imp plan?_iff.2 fun ⟨p, q⟩ => ⟨b, hb, hr.trans p.symm, by
        cases q
        exact ⟨po.same, by simp [g], po.join, po.ev, po.req, po.id, nofun, fun _ e => ⟨g, D, pr, Option.some.inj e⟩⟩⟩ }

theorem ok_pressX (i : Inv E w G) {p s} (h : step E w (.pressX p s) = some v) : Ok E w v (G.step w v (.pressX p s)) := by
  replace h := bind_some h; obtain ⟨_, g, h⟩ := h
  have g := guard_some.1 g
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at g
  have i1 := i.ok.req [(p, s)]
  split at h
  · cases h; exact i1.emit _ _
  · rename_i D ss hs
    cases h
    refine Ok.emit ?_ _ _
    refine Ok.kc (w := { w with log := ss ++ w.log, presses := (p, D) :: w.presses, KS := ss ++ w.KS }) ?_ _
    have pr : Pressed E { w with log := ss ++ w.log, presses := (p, D) :: w.presses, KS := ss ++ w.KS }
        { G with Q := (p, s) :: G.Q } p s D ss :=
      ⟨List.mem_cons_self, hs, List.mem_cons_self, fun _ => List.mem_append_left _, g.2, .inr ⟨_, List.suffix_refl _, g.1⟩⟩
    exact i1.next
      { le := { log := List.suffix_append .., presses := List.suffix_cons .., KS := List.suffix_append .. }
        log := fun _ hy => (List.mem_append.1 hy).elim (fun a => .inr ⟨_, _, D, ss, pr, a⟩) .inl
        press := fun _ hy => (List.mem_cons.1 hy).elim (fun a => .inr (by cases a; exact ⟨_, ss, pr⟩)) .inl
        ks := fun y hy => (List.mem_append.1 hy).elim (fun a => .inr (.of_log (pr.log y a))) .inl }

theorem one_pack {o : Option (PackRec c)} {P : PackRec c → Prop} (h : ∀ k, o = some k → P k) : ∀ k, some k ∈ [o] → P k :=
  fun k hx => h k (List.mem_singleton.1 hx).symm
theorem log_ok : ∀ x ∈ w.log, SigOk E w x := fun _ => .of_log
theorem nil_ok : ∀ x ∈ ([] : List (W × W)), SigOk E w x := nofun
theorem filter_log {ss : List (W × W)} : ∀ x ∈ ss.filter w.log.contains, SigOk E w x :=
  fun _ hx => .of_log (by simpa using (List.mem_filter.1 hx).2)
theorem good_app {a b : Tab c} (x : ∀ y ∈ a, Fine E w y) (z : ∀ y ∈ b, Fine E w y) : ∀ y ∈ a ++ b, Fine E w y :=
  fun y hy => (List.mem_append.1 hy).elim (x y) (z y)

theorem Inv.sigs (i : Inv E w G) {r y} (hy : w.plan? r = some y) : ∀ s ∈ y.sigs, s ∈ w.log := by
  intro s hs
  obtain ⟨b, _, _, po⟩ := i.plan r y hy
  cases e : y.txid with
  | none => rw [po.idle e] at hs; cases hs
  | some id => obtain ⟨_, D, p, _⟩ := po.press id e; exact p.log s hs

theorem carried_ok {ks : List (PackRec c)} :
    ∀ x ∈ ks.flatMap fun k => (c.claims k.pack).2.filter w.log.contains, SigOk E w x :=
  fun x hx => let ⟨_, _, a⟩ := List.mem_flatMap.1 hx; filter_log x a

theorem ok_prove (i : Inv E w G) {r d tip fee depth help} (h : step E w (.prove r d tip fee depth help) = some v) :
    Ok E w v G := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨an, ha, h⟩ := h
  replace h := bind_some h; obtain ⟨na, -, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  generalize e : (Option.filter _ _ >>= _ : Option (World c × PackRec c)) = res at h
  cases h
  cases res with
  | none => exact (i.ok.pack (ks := [none]) (one_pack nofun)).emit _ _
  | some y =>
    replace e := bind_some e; obtain ⟨x, hx, e⟩ := e
    replace e := bind_some e; obtain ⟨hs, hh, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨k', st, dk'⟩, pr, e⟩ := e
    replace e := bind_some e; obtain ⟨tb', rs, e⟩ := e
    replace e := bind_some e; obtain ⟨cl', re, e⟩ := e
    obtain ⟨hx, g⟩ := Option.filter_eq_some_iff.1 hx
    cases e
    have i1 := i.ok.emit (.prove w.packs.length r fee tip an (tagEpoch c na) help true) .nil
    have gt := runSteps_fine i1.le (.host (by exact hx) g pr List.mem_cons_self rfl ⟨n, List.mem_of_getElem? hn, rfl⟩) (fun y hy => (List.mem_append.1 hy).elim (fun a => .of_log (i.sigs hx y a)) (carried_ok y)) rs
      (good_app (i.goods diskOf_wits) (i.goods (packs_wits (mapM_pack hh))))
    refine i1.trans (.refl _) <| ((i1.inv.ok.name _ (src_chg (by exact hx) (let ⟨_, e⟩ := Option.isSome_iff_exists.1 g; i.closed hx (i.id_of hx e)) fun _ => id)).save x.p _ gt).pack (one_pack fun k e => ?_)
    cases e
    refine ⟨⟨restrict_cov re, fun _ => .plan rfl,
      fun r' e => by cases e; exact ⟨rfl, x, hx, g, List.subset_append_left ..⟩, fun r' e => ?_⟩, fun y hy => gt y (restrict_sub re y hy)⟩
    cases e
    exact ⟨x, n, _, fee, depth, w.t, st, _, hs, hx, g, hn, ha, mapM_pack hh, pr, fun f y a =>
      mem_wits.2 (.inr (.inr ⟨_, List.mem_append_right _ List.mem_cons_self, (runSteps_own rs).2 f y a⟩))⟩

theorem ok_agg (i : Inv E w G) {a tip op args} (h : step E w (.agg a tip op args) = some v) : Ok E w v G := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  cases h
  refine ((i.ok.pack (one_pack fun k e => ?_)).taint fun j hj => ?_).emit _ _
  rotate_left
  · split at hj
    · rename_i t
      cases List.mem_singleton.1 hj
      refine ⟨by simp, fun k e => ?_⟩
      rw [World.pack?, List.getElem?_concat_length, Option.join_some] at e
      replace e := bind_some e; obtain ⟨ks, hh, e⟩ := e
      obtain ⟨j, a, b⟩ := List.any_eq_true.1 t
      obtain ⟨k', p, q⟩ := mapM_all hh j a
      have : ks.all (·.hon) = false := List.all_eq_false.2 ⟨k', p, by simp [(i.taint j (by simpa using b)).2 k' q]⟩
      cases op <;>
      · dsimp only at e
        replace e := bind_some e; obtain ⟨_, -, e⟩ := e
        replace e := bind_some e; obtain ⟨_, -, e⟩ := e
        replace e := bind_some e; obtain ⟨_, -, e⟩ := e
        replace e := bind_some e; obtain ⟨_, -, e⟩ := e
        cases e; exact this
    · cases hj
  replace e := bind_some e; obtain ⟨ks, hh, e⟩ := e
  replace hh : args.mapM w.pack? = some ks := hh
  cases op <;>
  · dsimp only at e
    replace e := bind_some e; obtain ⟨an, ha, e⟩ := e
    replace e := bind_some e; obtain ⟨⟨k', st⟩, pr, e⟩ := e
    replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
    obtain ⟨tb, rs, re⟩ := Option.bind_eq_some_iff.1 re
    cases e
    have gt := runSteps_fine (.refl _) (.agg pr) nil_ok ((runSteps_bad (w := w) (by rfl) _ _).symm.trans rs)
      (i.goods (packs_wits (mapM_pack hh)))
    exact ⟨⟨restrict_cov re, fun g => .agg (mapM_pack hh)
      (fun h m => (i.pack h (mapM_pack hh h m)).hon (List.all_eq_true.1 g h m)) hn pr ha ⟨rfl, rfl⟩, nofun, nofun⟩,
      fun y hy => gt y (restrict_sub re y hy)⟩

theorem ok_serve (i : Inv E w G) {s d tip} (h : step E w (.serve s d tip) = some v) : Ok E w v G := by
  replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
  replace h := bind_some h; obtain ⟨n, -, h⟩ := h
  dsimp only at h
  generalize e : Option.getD (runSteps E w _ _ _ _) [] ++ List.flatMap _ _ = tb at h
  have g0 : ∀ K st, st = [] ∨ By E w K st → ∀ y ∈ (runSteps E w K [] [] st).getD [], Fine E w y := fun K st b => by
    rcases b with rfl | b
    · nofun
    cases e : runSteps E w K [] [] st with
    | none => nofun
    | some tb => exact runSteps_fine (.refl _) b nil_ok e nofun
  have gt : ∀ y ∈ tb, Fine E w y := e ▸ good_app (g0 _ _ (by cases q; exact .inl rfl; exact .inr .serve)) fun y hy => by
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, _, hy⟩ := List.mem_filterMap.1 hy
    exact g0 _ _ (.inr .store) y (List.mem_of_find?_eq_some hy)
  cases h
  refine ((i.ok.pack (one_pack fun k hk => ?_)).save p _ (good_app gt (i.goods diskOf_wits))).emit _ _ nofun rfl
    fun _ => ⟨by simp [World.save], fun k hk => ?_⟩
  rotate_left
  · rw [World.pack?, World.save, List.getElem?_concat_length, Option.join_some] at hk
    obtain ⟨k', a, hk⟩ := Option.bind_eq_some_iff.1 hk
    obtain ⟨cl, -, rfl⟩ := Option.map_eq_some_iff.1 hk
    cases q with
    | none => cases a
    | some q => exact ⟨_, q, _, a⟩
  obtain ⟨k', _, hk⟩ := Option.bind_eq_some_iff.1 hk
  obtain ⟨cl, re, rfl⟩ := Option.map_eq_some_iff.1 hk
  exact ⟨⟨restrict_cov re, nofun, nofun, nofun⟩, fun y hy => gt y (restrict_sub re y hy)⟩

theorem ok_credit (i : Inv E w G) {a j d tip} (h : step E w (.credit a j d tip) = some v) : Ok E w v G := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  cases h
  refine ((Ok.ite (fun ok => i.ok.credit fun y hy => ?_) fun _ => i.ok).save _ _ (i.goods diskOf_wits)).emit _ _
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
  have hm := Option.mem_toList.1 hm
  rw [hm] at ok
  have g : (a, m) ∈ inboxAt w a.1 n := by simpa using (Option.filter_eq_some_iff.1 hm).2
  obtain ⟨⟨a', m', j⟩, s, e⟩ := List.mem_map.1 g
  cases e
  obtain ⟨s, t⟩ := List.mem_filter.1 s
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at t
  exact ⟨(i.inbox _ s :), n, _, _, hn, g, ok, ⟨j, t.2, s⟩, _, List.prefix_refl _, rfl⟩

theorem ok_reveal (i : Inv E w G) {x} (h : step E w (.reveal x) = some v) : Ok E w v G := by
  replace h := (ite_none h).2
  cases x with
  | seed p => cases h; exact (i.ok.bad p).emit _ _
  | pak a => cases h; exact (i.ok.pak [a]).emit _ _
  | host a => cases h; exact (i.ok.pak [a]).emit _ _
  | disk p d => cases h; exact ((i.ok.kf (i.goods diskOf_wits)).pak _).emit _ _
  | plan r =>
    cases h
    split
    · exact i.ok.emit _ _
    · exact ((i.ok.ks fun s hs => .of_log (i.sigs (Option.filter_eq_some_iff.1 ‹_›).1 s hs)).kc _).emit _ _
  | _ => cases h; exact i.ok.emit _ _

/-- one move keeps the invariant -/
theorem step_ok (i : Inv E w G) {m} (h : step E w m = some v) : Ok E w v (G.step w v m) := by
  cases m with
  | plan => exact ok_plan i h
  | join => exact ok_join i h
  | press => exact ok_press i h
  | pressX => exact ok_pressX i h
  | prove => exact ok_prove i h
  | agg => exact ok_agg i h
  | serve => exact ok_serve i h
  | credit => exact ok_credit i h
  | reveal => exact ok_reveal i h
  | nop => cases h; exact i.ok.emit _ _
  | part => cases (ite_none h).2; exact i.ok.emit _ _
  | job =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact (Ok.ite (fun _ => (i.ok.ks filter_log).pak _) fun _ => i.ok).emit _ _
  | send j to =>
    have i1 := i.ok.sent ((if sees E to then [j] else []) ++ w.sent)
    cases ite_none' h
    show Ok E w _ G
    generalize (if sees E to then [j] else []) = l at i1 ⊢
    split
    · exact i1.emit _ _
    · rename_i k hk
      exact (Ok.ite (fun _ => ((i1.kf (i.goods fun y hy => mem_wits.2 (.inr (.inl ⟨k, (pack?_mem hk :), hy⟩)))).ks
        filter_log).kc _) fun _ => i1).emit _ _
  | ask =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact ((i.ok.ask _ _).save _ _ (i.goods diskOf_wits)).emit _ _
  | answer =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, e, h⟩ := h
    obtain ⟨tb', rs, re⟩ := Option.bind_eq_some_iff.1 e
    cases h
    exact (i.ok.save _ _ (good_app (fun y hy => runSteps_fine (.refl _) (.adv (List.suffix_refl _)) i.ks rs i.kf y (restrict_sub re y hy))
      (i.goods diskOf_wits))).emit _ _
  | mine =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact i.ok.emit _ _
    · exact addBlock_ok i (i.goods (packs_wits (mapM_pack ‹_›))) carried_ok fun _ => ⟨n, _, hn, ‹_›, rfl⟩
  | forge =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, rs, h⟩ := h
    cases h
    exact addBlock_ok i (runSteps_fine (.refl _) (.adv (List.suffix_refl _)) i.ks rs i.kf) i.ks nofun
  | offer =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, h⟩ := h
    obtain ⟨tb', rs, re⟩ := Option.bind_eq_some_iff.1 e
    cases h
    have gt := fun y hy => runSteps_fine (.refl _) (.adv (List.suffix_refl _)) i.ks rs i.kf y (restrict_sub re y hy)
    refine (((i.ok.pack (one_pack fun k e => ?_)).kf gt).taint (l := [_]) fun j hj => ?_).emit _ _
    rotate_left
    · cases List.mem_singleton.1 hj
      refine ⟨by simp, fun k e => ?_⟩
      rw [World.pack?, List.getElem?_concat_length] at e
      cases e; rfl
    cases e
    exact ⟨⟨restrict_cov re, nofun, nofun, nofun⟩, gt⟩
  | deliver =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at g
    cases h
    exact ((((i.ok.nameChg _).1.name0 _ _).mail fun y hy => List.mem_singleton.1 hy ▸ g.1.2).got _).emit _ _

theorem step_gle (G : Ghost c) (w v : World c) (m) : GLe G (G.step w v m) := by
  cases m <;> first
    | exact .refl _
    | exact ⟨fun _ => id, List.prefix_append ..⟩
    | exact ⟨fun _ => List.mem_append_right _, List.prefix_refl _⟩
    | exact ⟨fun _ => List.mem_cons_of_mem _, List.prefix_refl _⟩

theorem run_cons {m ms} (h : run E w (m :: ms) = some v) : ∃ u, step E w m = some u ∧ run E u ms = some v :=
  bind_some (by rwa [run, List.foldlM_cons] at h)

theorem run_ok : ∀ {ms : List (Move c)} {w G}, Inv E w G → run E w ms = some v →
    Ok E w v (G.run E w ms) ∧ GLe G (G.run E w ms)
  | [], _, _, i, h => by cases h; exact ⟨i.ok, .refl _⟩
  | m :: ms, w, G, i, h => by
    obtain ⟨u, a, b⟩ := run_cons h
    have s := step_ok i a
    obtain ⟨p, q⟩ := run_ok s.inv b
    rw [Ghost.run, a]
    exact ⟨s.trans q p, (step_gle ..).trans q⟩

theorem inv_start : Inv E (World.start c) {} where
  node i n h := by
    cases i with
    | zero => cases h; exact ⟨[], .nil rfl⟩
    | succ i => cases h
  log := nofun
  press := nofun
  good := nofun
  orig := nofun
  ks := nofun
  inbox := nofun
  credit := nofun
  plan := nofun
  name := nofun
  pack := nofun
  refused := nofun
  born := nofun
  rise := .nil
  joins := nofun
  evs := nofun
  noActs _ _ := rfl
  taint := nofun

/-- every reachable world meets the invariant -/
theorem run_inv {ms : List (Move c)} (h : run E (World.start c) ms = some w) : Inv E w (ghost E ms) :=
  (run_ok inv_start h).1.inv

/-- every block was accepted in a world that met the invariant at that time -/
theorem run_then {ms : List (Move c)} (h : run E (World.start c) ms = some w) {i n} (a : w.nodes[i]? = some n) :
    Then E w (ghost E ms) i n := by
  obtain ⟨p, q⟩ := run_ok inv_start h
  refine (p.past i n a).elim (fun a => ?_) id
  cases i with
  | zero => cases a; exact ⟨_, _, inv_start, p.le, q, rfl, rfl, nofun⟩
  | succ i => cases a

theorem run_split {ms ms' : List (Move c)} (h : run E w (ms ++ ms') = some v) :
    ∃ u, run E w ms = some u ∧ run E u ms' = some v :=
  bind_some (by rwa [run, List.foldlM_append] at h)

/-- an earlier world of the same run lies below -/
theorem run_le {ms ms' : List (Move c)} (h : run E (World.start c) (ms ++ ms') = some v) :
    ∃ u, run E (World.start c) ms = some u ∧ Le u v :=
  let ⟨u, a, b⟩ := run_split h; ⟨u, a, (run_ok (run_inv a) b).1.le⟩

end LedgerRules
