import LedgerRules.ChangeFoldAnyLayout
import LedgerRules.SkeletonInvariant
import LedgerRules.PrivacyVocabulary
/-! Interface for the simulation proof: a passive play of the recursive design against its executable leak. Sim: the machine's world follows CoreLeakView.run;
    Show: a view entry is the document of the resolved event; Obey: the world-level conditions, one clause a move. -/
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable (lt : Term → Term → Bool) (P : Par) (two : Bool) (Kc : Nat)
abbrev cD : Core Term := cK lt P (hGap P two Kc) fun _ => 0
variable {lt P two Kc} (E : Env Term) (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) (s : CoreLeakView.S)
structure DialOk (P : Par) : Prop where
  ok : P.Ok
  lay : P.own = g.own ∧ P.win.toNat = g.win ∧ P.vt = .empty
  dial : g.MAX = P.MAX.toNat ∧ g.leaf = false ∧ g.ord = true ∧ g.E = P.E ∧ g.C = P.C ∧ ∀ i, g.has i = true
  mx : g.MAX < 2 ^ 64
/-- no object of the coalition but payee keys -/
def pasv (x : List Ev) : Bool := x.all fun
  | .pressX _ | .offer .. | .deliver .. | .part .. | .reveal (.disk ..) | .block _ _ _ _ _ false _ | .absorb _ _ _ false => false
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ tape _ => tape == 0 | _ => true
/-- a name and the note it names; bags of them -/
def NM (n : Nt) (m : Note Term) : Prop := ∃ i, CoreLeakView.ref s i = (n, true) ∧ noteAt w i = some m
def NB (ns : List Nt) (ms : List (Note Term)) : Prop := ∃ l, All2 (NM w s) ns l ∧ l.Perm ms
def Cl (r : Nat) (x : PlanRec (cD lt P two Kc)) : Prop := w.plan? r = some x ∧ x.closed = true
/-- chain length and word of the anchor at block a -/
def anc (a : Nat) : Option (Nat × Term) := (w.nodes[a]?).bind fun n =>
  ((arch (symOps lt) P (hGap P two Kc) n.chain).ancs[n.chain.length]?).map fun y => (n.chain.length, y.word (symOps lt) P)
def Prv (x : PlanRec (cD lt P two Kc)) (e fee : Nat) (b : Body Term) (st : List (Stp Term)) : Prop := ∃ an find hist live,
  proveWith (symOps lt) P (hGap P two Kc) an find hist live (keyT x.p 2) x.plan [] fee = some ([(b, an.n, an.word (symOps lt) P)], st) ∧
  P.x an.n = e ∧ e + 1 < 2 ^ 64 ∧ fee ≤ x.req.cap
def FM (y : Form × Nat) (e : Body Term × Nat × Term) : Prop := ∃ r x st, Cl w r x ∧ x.txid.isSome ∧
  y.1 = CoreLeakView.formOf s r y.1.e y.1.fee ∧ Prv x y.1.e y.1.fee e.1 st ∧ anc w y.2 = some e.2
def PM (l : List (Form × Nat)) (k : Pack Term) : Prop := ∃ k', All2 (FM w s) l k' ∧ k'.Perm k
/-- a stamp, its forms with anchors; the time of its bytes, the pack. τ: the step that made each pack -/
def SM (τ : List Nat) (a : Stamp × List (Form × Nat)) (b : Nat × Pack Term) : Prop := a.1.forms = a.2.map (·.1) ∧
  a.1.anchor = (a.2.map (·.2)).headD 0 ∧ a.1.own = [] ∧ τ[a.1.rel]? = some b.1 ∧ PM w s a.2 b.2
def tagS (a : Stamp × List (Form × Nat)) : Stamp := { a.1 with forms := a.2.map (CoreLeakView.tagF g) }
def bagN (ms : List (Note Term)) : Doc Term := .bag (ms.map dNote)
def askD (P : Par) (two : Bool) (Kc : Nat) (birth : Bool) (lo hi b cnt : Nat) : Doc Term := dl (fun j : Nat => .n j)
  (((if birth then [b] else []) ++ List.range' lo (hi - lo) ++
    (List.replicate cnt ((hGap P two Kc).asks (if birth then lo else lo + 2 - (hGap P two Kc).kept) hi)).flatten).mergeSort)
inductive Show (τ : List Nat) : LEv → CoreLeakView.Ex → Doc Term → Prop
  | hid : Show τ .hid .nil .nil
  | no1 (to) : Show τ (.no to) (.why 1) (shown E to (.cons .nil (docSigs [])))
  | no2 (to) : Show τ (.no to) (.why 2) (shown E to (.n 0))
  | no3 (to) : Show τ (.no to) (.why 3) (shown E to (.cons (.n 0) (docSigs [])))
  | no4 : Show τ (.no [.chain]) (.why 4) (.n 0)
  | press {r x} (to) : Cl w r x → Show τ (.plan .press to (s.t.plan r).q) (.opened .press r) (shown E to (dSReq x.plan.q))
  | plan {r x b ss} : Cl w r x → (if b then ∃ D, device (cD lt P two Kc) E x.p x.plan.q = some (D, ss) else ss = []) →
      Show τ (.plan .plan [.chain] (s.t.plan r).q b) (.opened .plan r) (.list [.n (if b then 1 else 0), dPlan x.plan, docSigs ss])
  | job {r x fee a b st} (to) : Cl w r x → a < w.nodes.length → Prv x (P.x (CoreLeakView.ht s a)) fee b st →
      Show τ (.job to ⟨(s.t.plan r).q, 0, fee, (s.t.plan r).q.chg, [], [], true⟩ a) (.opened .job r) (shown E to (.cons (dl (jobD lt) st) (docSigs [])))
  | send {a b ns ms} (to) : SM w s τ a b → NB w s ns ms →
      Show τ (.both (.send to (tagS g a)) (.notes ns)) .nil (shown E to (.list [.n 1, relW E b.1, dPack b.2, bagN ms]))
  | block {as bs ns ms} {bk : Blk Term} (par e : Nat) : All2 (SM w s τ) as bs → NB w s ns ms → bk.Perm (bs.map (·.2)) →
      Show τ (.both (.block 0 par e (as.map (tagS g))) (.both (.held []) (.notes ns))) .nil
        (.list [.n par, .list (bs.map fun b => relW E b.1), dBlk bk, bagN ms])
  | ask (to srv sess xs birth lo hi b cnt) : (∀ q ∈ xs, ∀ n ∈ q.2.notes, ∃ i, CoreLeakView.ref s i = (n, true)) → Show τ (.read to srv sess false xs) (.ask birth lo hi b cnt) (shown E to (askD P two Kc birth lo hi b cnt))
  | credit : Show τ (.credit false) .nil (.n 0)
  | pk {a} : a ∈ E.accts → Show τ (.pk a) .nil (.w (pkOf (cD lt P two Kc) E a))
  | pak {a} : a ∈ E.accts → Show τ (.pak a) .nil ((cD lt P two Kc).docPak (keys (cD lt P two Kc) E a.1 a))
  | host {a} : a ∈ E.accts → Show τ (.pak a) (.host a.1) ((cD lt P two Kc).docPK (keys (cD lt P two Kc) E a.1 a))
  | seed {ns ms} (p) : NB w s ns ms → Show τ (.both (.party p) (.notes ns)) .nil (.cons (.w (E.seed p)) (bagN ms))
  | note {n m} : NM w s n m → Show τ (.notes [n]) .nil (dNote m)
  | nseed (k) : Show τ (.seed (4 * (k + 1))) .nil (.w (E.nseed k))
/-- plan r of the machine and of the ledger -/
structure PlanM (r : Nat) (x : PlanRec (cD lt P two Kc)) : Prop where
  st : let y := s.t.plan r; y.no = 0 ∧ y.p = x.p ∧ y.closed = x.closed ∧ (y.signed > 0 ↔ x.txid.isSome) ∧ y.q.acts = y.part.acts
  sg : match x.txid with
    | none => x.sigs = [] | some m => x.closed = true ∧ m = x.plan.q.hd.m (symOps lt) P ∧ ∃ D, device (cD lt P two Kc) E x.p x.plan.q = some (D, x.sigs)
  id : x.id = if x.closed then some (x.plan.q.hd.m (symOps lt) P) else none
  hd : let q := (s.t.plan r).q; q.f = 2 * r ∧ q.me = 2 * r ∧ q.pub = x.req.pub ∧ x.req.cap ≤ q.cap ∧ q.ext = x.req.ext ∧
    (s.aux.getD r default).cap = x.req.cap ∧ x.req.memo = (List.range q.len).map (E.memo (2 * q.memo)) ∧
    x.plan.q.hd.coin = x.req.ext.coin ∧ (x.req.ext.coin % 2 = 0 ∨ coinOwner x.req.ext.coin = x.p)
def KeyM (n : Nt) (k : Term) : Prop := acctOf (cD lt P two Kc) E k = n.key ∧ (n.key = none → k ∈ w.hkeys ∧ n.hk = w.hkeys.idxOf k + 1)
def SeedM (n : Nt) (sd : Term) : Prop := (∃ k, sd = .coin (3 * k + 2) 0 ∧ (n, k + 1) ∈ s.seeds) ∨ ∃ t j, sd = .coin (3 * t) (2 * j + 1)
/-- the request behind the names -/
structure PlanN (r : Nat) (x : PlanRec (cD lt P two Kc)) : Prop where
  frm : ∃ t d, PlanLayout.From x t d (PassiveNames.ordK s r)
  len : (PassiveNames.ax s r).ins = x.req.ins.length ∧ (s.t.plan r).q.acts.length = x.req.ins.length + x.req.outs.length
  ins : ∀ (i : Nat) y a, x.req.ins[i]? = some y → (s.t.plan r).q.acts[i]? = some a → NM w s a.n y.2
  outs : ∀ (i : Nat) y a, x.req.outs[i]? = some y → (s.t.plan r).q.acts[x.req.ins.length + i]? = some a →
    a.n.v = y.2.1 ∧ KeyM E w a.n y.1 ∧ SeedM s a.n y.2.2
  chg : KeyM E w (s.t.plan r).q.chg x.req.chg
  x1 : x.plan.dr.x1 = PassiveNames.x1K s P.win.toNat r
/-- the draft behind plan r, closed in the order o -/
structure Lk (r : Nat) (x : PlanRec (cD lt P two Kc)) (t : Nat) (d : Draft Term) (o : List Nat) : Prop where
  f : PlanLayout.From x t d o
  ord : PassiveNames.ordK s r = o.filterMap (PassiveNames.sl (PassiveNames.ax s r))
  fold : ∀ i : Nat, (PassiveNames.sl (PassiveNames.ax s r) i).isSome = (d.acts[i]?.join).isSome
/-- PlanN for any layout -/
structure PlanO (r : Nat) (x : PlanRec (cD lt P two Kc)) : Prop where
  frm : ∃ t d o, Lk s r x t d o
  len : (PassiveNames.ax s r).ins = x.req.ins.length ∧ (PassiveNames.ax s r).slot.length = x.req.ins.length + x.req.outs.length
  ins : ∀ (i : Nat) y a, x.req.ins[i]? = some y → (s.t.plan r).q.acts[i]? = some a → NM w s a.n y.2
  outs : ∀ (i : Nat) y (j : Nat) a, x.req.outs[i]? = some y → PassiveNames.sl (PassiveNames.ax s r) (x.req.ins.length + i) = some j → (s.t.plan r).q.acts[j]? = some a →
    a.n.v = y.2.1 ∧ KeyM E w a.n y.1 ∧ SeedM s a.n y.2.2
  chg : KeyM E w (s.t.plan r).q.chg x.req.chg
  x1 : x.plan.dr.x1 = PassiveNames.x1K s P.win.toNat r
  cap : ((s.t.plan r).q.cap : Int) = wR P x.req
structure SimN : Prop where
  plan : ∀ r x, w.plan? r = some x → PlanO E w s r x
  hk : w.hkeys.Nodup ∧ ∀ k ∈ w.hkeys, acctOf (cD lt P two Kc) E k = none
  seeds : ∀ y ∈ s.seeds, ∃ (r i : Nat) (x : _) (o : _), w.plan? r = some x ∧ CoreLeakView.ref s (.out r i) = (y.1, true) ∧ x.req.outs[i]? = some o ∧
    0 < y.2 ∧ o.2.2 = .coin (3 * (y.2 - 1) + 2) 0
/-- no delivered note is in the class of a note that an honest plan makes -/
def Apart : Prop := ∀ m : Note Term, m ∈ w.got → ∀ r x, w.plan? r = some x → ∀ n : Note Term, n ∈ madeAll (cD lt P two Kc) x.plan 0 →
  ¬(n.pk = m.pk ∧ n.rcm = m.rcm ∧ n.psi = m.psi)
structure GotM : Prop where
  m : All2 (fun (y : INote × Nt) (m : Note Term) => acctOf (cD lt P two Kc) E m.pk = y.2.key ∧ m.v = uu y.2.v) s.t.got w.got
  cls : ∀ (i j : Nat) y (m : Note Term) z (n : Note Term), s.t.got[i]? = some y → w.got[i]? = some m → s.t.got[j]? = some z → w.got[j]? = some n →
    (y.2.cls = z.2.cls ↔ (m.pk, m.rcm, m.psi) = (n.pk, n.rcm, n.psi))
  apart : Apart w
structure SimP : Prop where
  len : s.t.plans.length = w.plans.length ∧ s.aux.length = w.plans.length
  yes : ∀ r x, w.plan? r = some x → PlanM E s r x
  no : ∀ r, w.plan? r = none → (s.t.plan r).no ≠ 0
  ref : ∀ i, (CoreLeakView.ref s i).2 = (noteAt w i).isSome
  got : GotM E w s
  bad : s.t.bad = w.bad
  ok : PassiveNames.SOk s
  more : SimN E w s
abbrev ar (n : LedgerRules.Node (cD lt P two Kc)) := arch (symOps lt) P (hGap P two Kc) n.chain
structure NodeOk (n : LedgerRules.Node (cD lt P two Kc)) : Prop where
  st : n.st = (ar n).st ∧ (ar n).st.n = n.chain.length
  len : (ar n).ancs.length = n.chain.length + 1 ∧ (ar n).views.length = n.chain.length ∧ n.path.length = n.chain.length + 1
  idx : ∀ (j : Nat) y, (ar n).ancs[j]? = some y → y.n = j
  up : ∀ (d a : Nat), n.path[d]? = some a → a < w.nodes.length ∧
    anc w a = ((ar n).ancs[n.chain.length - d]?).map fun y => (n.chain.length - d, y.word (symOps lt) P)
structure SimK (τ : List Nat) : Prop where
  t : w.t = s.t.out.length + 1 ∧ w.taint = []
  tau : τ.length = w.packs.length ∧ τ.Pairwise (· < ·) ∧ ∀ t ∈ τ, t < w.t
  len : s.t.packs.length = w.packs.length ∧ s.anc.length = w.packs.length ∧ s.t.nodes.length = w.nodes.length
  own : ∀ v, (s.t.pack v).1.own = []
  yes : ∀ v k, w.pack? v = some k → (s.t.pack v).2 = 0 ∧ SM w s τ ((s.t.pack v).1, CoreLeakView.ents s v) (k.rel, k.pack) ∧
    coinsOk k.oks ((cD lt P two Kc).packTxs k.pack) = true
  no : ∀ v, w.pack? v = none → (s.t.pack v).2 ≠ 0
  node : ∀ a n, w.nodes[a]? = some n → (s.t.node a).path = n.path ∧ NodeOk w n ∧
    CoreLeakView.cls s a < w.nodes.length ∧ anc w (CoreLeakView.cls s a) = anc w a
  box : ∃ l, All2 (fun (y : Acct × Nt × Nat) (z : Acct × Note Term × Nat) => y.1 = z.1 ∧ NM w s y.2.1 z.2.1) s.t.inbox l ∧ l.Perm w.inbox
structure Sim (τ : List Nat) : Prop where
  p : SimP E w s
  k : SimK w s τ
  ex : s.ex.length = s.t.out.length
  view : All2 (fun (z : LEv × CoreLeakView.Ex) d => Show E g w s τ z.1 z.2 d) (s.t.out.zip s.ex) w.view
/-- what injectivity of the design's words gives (from SimP and Inv, through WF and val_inj) -/
structure Uq : Prop where
  as : ∀ r x r' x', Cl w r x → Cl w r' x' → x.plan.q.hd.As = x'.plan.q.hd.As ∨ x.id = x'.id → r = r'
  body : ∀ r x e f b st b' st', Cl w r x → Prv x e f b st → Prv x e f b' st' → b = b'
  nm : ∀ n m n' m', NM w s n m → NM w s n' m' → (n = n' ↔ m = m')
  made : ∀ r x e f, Cl w r x → NB w s (made (CoreLeakView.formOf s r e f)) (madeAll (cD lt P two Kc) x.plan f) ∧ (madeAll (cD lt P two Kc) x.plan f).Nodup
  key : ∀ n m, NM w s n m → acctOf (cD lt P two Kc) E m.pk = n.key ∧ w.hkeys.contains m.pk = n.key.isNone
/-- what later moves keep -/
structure Ext (τ : List Nat) (w' : World (cD lt P two Kc)) (s' : CoreLeakView.S) (τ' : List Nat) : Prop where
  nm : ∀ n m, NM w s n m → NM w' s' n m
  cl : ∀ r x, Cl w r x → ∃ x', Cl w' r x' ∧ x'.plan = x.plan ∧ x'.p = x.p ∧ x'.req = x.req ∧ (x.txid.isSome → x'.txid.isSome) ∧
    (s'.t.plan r).q = (s.t.plan r).q
  node : ∀ a n, w.nodes[a]? = some n → w'.nodes[a]? = some n ∧ CoreLeakView.ht s' a = CoreLeakView.ht s a
  tau : ∀ (v t : Nat), τ[v]? = some t → τ'[v]? = some t
/-- The world-level conditions beyond CoreLeakView.agrees: before the move w, s; after it w', s'. Each clause is executable. -/
def Obey (w' : World (cD lt P two Kc)) (s' : CoreLeakView.S) : Move (cD lt P two Kc) → Prop
  | .job r tip fee d _ => ∀ n a x, w.nodes[tip]? = some n → n.path[d]? = some a → Cl w r x →
      (CoreLeakView.provable g s r fee tip a = 0 ↔ (prove (symOps lt) P (hGap P two Kc) (arch (symOps lt) P (hGap P two Kc) n.chain) (keyT x.p 2) x.plan [] fee (n.chain.length - d)).isSome)
  | .agg _ _ _ args => ∀ k, w'.pack? w.packs.length = some k → ∀ u ∈ args, ∀ k', w.pack? u = some k' →
      CoreLeakView.samePack (CoreLeakView.ents s u) (CoreLeakView.ents s' w.packs.length) = (dPack k'.pack == dPack k.pack)
  | .mine .. => anc w' (CoreLeakView.cls s' w.nodes.length) = anc w' w.nodes.length ∨ w'.nodes.length = w.nodes.length
  | .ask a i _ tip _ _ => ∀ n m, w.nodes[tip]? = some n → noteAt w i = some m → credited w n a m = true →
      (s.t.born tip (CoreLeakView.ref s i).1).headD 0 = (arch (symOps lt) P (hGap P two Kc) n.chain).born P (m.cm (symOps lt))
  | _ => True
/-- every move of the play obeys, and CoreLeakView.agrees holds -/
def Obeys (ms : List (Move (cD lt P two Kc))) : Prop := ∀ a m b u v, ms = a ++ m :: b → run E (World.start _) a = some u → step E u m = some v →
  Obey g u (CoreLeakView.run g u.ev.reverse) v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true
/-- the premises of one step -/
structure Pre (accts : List Acct) (roles : List LedgerRules.Role) (τ : List Nat) (m : Move (cD lt P two Kc)) (v : World (cD lt P two Kc)) : Prop where
  d : DialOk g P
  reach : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w
  eq : s = CoreLeakView.run g w.ev.reverse
  sim : Sim (symEnv accts roles lt) g w s τ
  uq : Uq (symEnv accts roles lt) w s
  step : step (symEnv accts roles lt) w m = some v
  pas : pasv v.ev = true ∧ fair .any v = true
  ob : Obey g w s v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true
/-- and its conclusion: the new state, what is kept, the new entry -/
def Post (τ : List Nat) (v : World (cD lt P two Kc)) : Prop := let s' := CoreLeakView.run g v.ev.reverse; ∃ τ' z e d,
  SimP E v s' ∧ SimK v s' τ' ∧ Ext w s τ v s' τ' ∧ s'.t.out = z :: s.t.out ∧ s'.ex = e :: s.ex ∧ v.view = d :: w.view ∧ Show E g v s' τ' z e d ∧
  (v.packs.length ≠ w.packs.length → τ' = τ ++ [w.t])
end LedgerRules.Priv.DeliverySim
