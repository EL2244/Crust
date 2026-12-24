import LedgerRules.OrderKeepingRelation
import DevicePrivacy.LedgerRules.TxidOrderDevice
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Plain runs of the recursive design: names of the words that honest code shows, their values, and when they are shown. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
/-- all that the four notions allow beside plain payments -/
def allowAll : Ev → Bool
  | .reveal (.note (.chg ..)) => false | .reveal (.note _) => true | .absorb .. => true
  | .ask _ _ _ _ pol _ ok => ok && pol == { lo := pol.lo, hi := pol.hi, sess := pol.sess } | e => hostileEv e
/-- plain, less three limits: strangers merge, lift and cut; blocks fork; anchors lie at any depth -/
def wide (allow : Ev → Bool) (x : List Ev) : Bool :=
  let ins := x.flatMap fun | .plan _ _ _ i .. => i.map (·.2) | _ => []
  let ps := x.filterMap fun | .prove _ r .. => some r | _ => none
  let gs := x.filterMap fun | .deliver _ n _ => some n.cls | _ => none
  let cs := x.filterMap fun | .credit _ n .. => some n | _ => none
  let asked := x.filterMap fun | .ask _ _ _ n .. => some n | _ => none
  ((ins ++ cs ++ asked).all fun | .chg r f => x.any (fun | .prove _ r' f' .. => r' == r && f' == f | _ => false) | _ => true) &&
  (x.zipIdx.all fun | (.reveal (.note (.out r _)), k) => (x.take k).any (fun | .join r' .. => r' == r | _ => false) | _ => true) &&
  ins.eraseDups == ins && ps.eraseDups == ps && gs.eraseDups == gs && cs.eraseDups == cs && x.all fun
    | .plan r p _ _ o _ _ _ m _ e _ _ ok => ok && (e.coin % 2 == 0 || coinOwner e.coin == p) && m == r && o.all (·.2.2 == 0)
    | .join _ h k _ ok => ok && h.isEmpty && k == 0 | .press _ to ok => ok && to.isEmpty
    | .prove _ _ _ _ _ _ h ok => ok && h.isEmpty | .send .. => true | .credit _ _ _ ok => ok | .nop => true
    | .agg _ _ _ _ _ ok => ok
    | e@(.deliver _ n _) => allow e && n.src.isNone && n.clsRef == n.ref
    | e@(.block _ _ _ _ _ hon ok) => if hon then ok else allow e | e => allow e
def inPlain : List Ev → Bool := wide allowAll
/-- packs that an event reads; packs that it makes public or makes from public ones -/
def argsE : Ev → List Nat | .agg _ _ _ _ a _ | .prove _ _ _ _ _ _ a _ => a | .block _ _ _ vs .. => if vs.length ≤ 1 then [] else vs | _ => []
def pubE (C : List Role) (v : Nat) : Ev → Bool
  | .send u to => u == v && to.any C.contains | .offer u _ | .agg u .. => u == v | _ => false
def argsA : Ev → List Nat | .block .. => [] | e => argsE e
/-- for a miner, a pack that was mined counts too -/
def pubMined (C : List Role) : Ev → Nat → Ev → Bool
  | .block .., v, .block _ _ _ vs _ hon ok => hon && ok && vs.contains v | _, v, f => pubE C v f
theorem pubMined_agg {C a b c d e g v f} : pubMined C (.agg a b c d e g) v f = pubE C v f := rfl
/-- strangers, helpers and miners of two or more stamps work on public packs only (newest event first) -/
def rigid (C : List Role) : List Ev → Bool | [] => true | e :: r => (argsE e).all (fun v => r.any (pubMined C e v)) && rigid C r

/-- t: place on the wire -/
inductive N | A (r j : Nat) | nf (r t e : Nat) | cm (r t : Nat) | pad (r t : Nat) | rcm (r t : Nat) | cmF (r f : Nat) | rcmF (r : Nat)
  | memo (r i : Nat) | rel (t : Nat) | pk (a : Acct) | pw (t : Nat)
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
abbrev KP (P two R accts roles) := Play (designQ P two R) accts roles
abbrev env (p : KP P two R accts roles) := symEnv accts roles p.lt
/-- actions of a closed plan in wire order, each with the key index of a spend -/
def wired (pl : Plan Term) : List (Act Term × Nat) := (pl.q.cells.flatMap (·.acts)).zip (pl.hx.flatten.map (·.2.1))
variable (p : KP P two R accts roles)
def Shut (r : Nat) (q : Nat) (pl : Plan Term) : Prop := ∃ x, p.w.plan? r = some x ∧ x.closed = true ∧ x.p = q ∧ x.plan = pl
def nfT (q j : Nat) (n : Note Term) (e : Nat) : Term :=
  nfOf P (val (symOps p.lt)) ((pak (symOps p.lt) box (.seed q) j).mkk (symOps p.lt) P n) (.ofNat e)
def OutAt (r t : Nat) (n : Note Term) : Prop := ∃ q pl a j, Shut p r q pl ∧ (wired pl)[t]? = some (a, j) ∧ a.sp = false ∧ a.nt = n
def ChgOf (r : Nat) (n : Note Term) : Prop := ∃ q pl, Shut p r q pl ∧ pl.q.chg (symOps p.lt) P = some n
inductive Val : N → Term → Prop
  | A {r q pl j a} : Shut p r q pl → pl.q.hd.As[j]? = some a → Val (.A r j) a
  | nf {r q pl t a j} (e) : Shut p r q pl → (wired pl)[t]? = some (a, j) → a.sp = true → Val (.nf r t e) (nfT p q j a.nt e)
  | cm {r t n} : OutAt p r t n → Val (.cm r t) (n.cm (symOps p.lt))
  | pad {r t n} : OutAt p r t n → Val (.pad r t) n.psi
  | rcm {r t n} : OutAt p r t n → Val (.rcm r t) n.rcm
  | cmF {r n} (f) : ChgOf p r n → Val (.cmF r f) ((atFee n f).cm (symOps p.lt))
  | rcmF {r n} : ChgOf p r n → Val (.rcmF r) n.rcm
  | memo (r i) : Val (.memo r i) ((env p).memo (2 * r) i)
  | rel (t) : Val (.rel t) ((env p).memo (2 * t + 1) 0)
  | pw (t) : Val (.pw t) ((env p).coin t 63)
  | pk (a) : Val (.pk a) (pkOf (designQ P two R Term (symOps p.lt)) (env p) a)

/-- event k shows pack v, as the j-th pack of its entry -/
def PackAt (k j v : Nat) : Prop := (∃ to, p.x[k]? = some (.send v to) ∧ to.any roles.contains = true ∧ j = 0) ∨
  ∃ b par e vs fs, p.x[k]? = some (.block b par e vs fs true true) ∧ vs[j]? = some v
/-- pack v is the version of plan r at a fee, an anchor and an index, proved in event k -/
def Ver (k v r f an e : Nat) : Prop := ∃ tip h, p.x[k]? = some (.prove v r f tip an e h true)
/-- event k shows pack v to the coalition as a pool pack -/
def Sent (k v : Nat) : Prop := ∃ to, p.x[k]? = some (.send v to) ∧ to.any roles.contains = true
theorem Sent.at {p : KP P two R accts roles} {k v} (s : Sent p k v) : PackAt p k 0 v := let ⟨t, a, b⟩ := s; .inl ⟨t, a, b, rfl⟩
/-- pack v is made by a stranger in event k -/
def Agg (k v tip : Nat) (op : AggOp) (args : List Nat) : Prop := ∃ a, p.x[k]? = some (.agg v a tip op args true)
/-- pack v is made in event k -/
def Made (k v : Nat) : Prop := (∃ r f an e, Ver p k v r f an e) ∨ (∃ l, p.x[k]? = some (.offer v l)) ∨ ∃ tip op args, Agg p k v tip op args
/-- block b is accepted before event k -/
def Before (k b : Nat) : Prop := b = 0 ∨ ∃ j < k, ∃ par ep vs fs hon, p.x[j]? = some (.block b par ep vs fs hon true)
def NoteAt (k r t : Nat) (n : Note Term) : Prop := ∃ i, p.x[k]? = some (.reveal (.note (.out r i))) ∧ noteAt p.w (.out r i) = some n ∧ OutAt p r t n
abbrev acct (x : Term) : Option Acct := acctOf (designQ P two R Term (symOps p.lt)) (env p) x
variable (h : Nat)   -- horizon: events below h
def Out (r f e : Nat) : Prop := ∃ k j v k' an, k < h ∧ PackAt p k j v ∧ Ver p k' v r f an e
def Shown : N → Prop
  | .A r _ | .cm r _ => ∃ f e, Out p h r f e
  | .memo r i => (∃ f e, Out p h r f e) ∧ ∃ q pl, Shut p r q pl ∧ i < pl.q.hd.memo.length
  | .nf r _ e => ∃ f x, Out p h r f x ∧ (e = x ∨ e = x + 1)
  | .pad r t => (∃ f e, Out p h r f e) ∨ ∃ k < h, ∃ n, NoteAt p k r t n
  | .rcm r t => (∃ f e n, Out p h r f e ∧ OutAt p r t n ∧ acct p n.pk = none) ∨ ∃ k < h, ∃ n, NoteAt p k r t n
  | .cmF r f => ∃ e, Out p h r f e
  | .rcmF r => ∃ f e n, Out p h r f e ∧ ChgOf p r n ∧ acct p n.pk = none
  | .rel t => ∃ k', t = k' + 1 ∧ ((∃ k < h, ∃ j v r f an e, PackAt p k j v ∧ Ver p k' v r f an e) ∨ (k' < h ∧ ∃ v l, p.x[k']? = some (.offer v l)) ∨
      (∃ v tip op args, Agg p k' v tip op args) ∧ ∃ k < h, ∃ j v y, PackAt p k j v ∧ p.w.pack? v = some y ∧ y.rel = k' + 1)
  | .pw t => ∃ k', t = k' + 1 ∧ ∃ k < h, ∃ v r f an e, Sent p k v ∧ Ver p k' v r f an e
  | .pk a => ∃ k < h, p.x[k]? = some (.reveal (.pk a)) ∨ ∃ r t n, NoteAt p k r t n ∧ acct p n.pk = some a
def Vals (a : Term) : Prop := ∃ ν, Shown p h ν ∧ Val p ν a
/-- what the coalition was shown in, and wrote for, event k -/
def ent (k : Nat) : Doc Term := p.w.view.reverse.getD k .nil
def inp (k : Nat) : Doc Term := (p.ms.map Move.input).getD k .nil
/-- One world: the coalition knows what the shown words give; these differ by name; only seals of opened notes are rebuilt. -/
structure Table : Prop where
  know : ∀ h k a, k < h ∧ a ∈ (ent p k).words ∨ k ≤ h ∧ a ∈ (inp p k).words → Der (Vals p h) a
  inj : ∀ h ν μ a, Shown p h ν → Shown p h μ → Val p ν a → Val p μ a → ν = μ
  opq : ∀ h ν a, Val p ν a → (∀ r t, ν = .cm r t → ¬ Shown p h (.rcm r t)) → (∀ r f, ν = .cmF r f → ¬ Shown p h (.rcmF r)) →
    Opaque (Vals p h) a
  credit : ∀ (k : Nat) a i tip ok, p.x[k]? = some (.credit a (.got i) tip ok) → ent p k = .n 1
  tree : ∀ h r q pl, Shut p r q pl → Der (Vals p h) (tree (symOps p.lt) DomainTagNumber.ta pl.q.hd.As) → ∃ f e, Out p h r f e
  /-- an A word or a payment key of an account that the coalition can write was shown -/
  seen : ∀ h ν a, Val p ν a → Der (Vals p h) a → (∃ r j, ν = .A r j) ∨ (∃ b ∈ accts, ν = .pk b) → Shown p h ν

def anchor (n : Node (designQ P two R Term (symOps p.lt))) : Term := ((n.st.ancs.head?).map (·.2)).getD (.num 0)
def pairOf (q e : Nat) (y : Act Term × Nat) : Term × Term :=
  if y.1.sp then (nfT p q y.2 y.1.nt e, nfT p q y.2 y.1.nt (e + 1)) else (y.1.nt.cm (symOps p.lt), y.1.nt.psi)
def KeyIs (k : Option Acct) (i : Option Nat) (x : Term) : Prop := acct p x = k ∧
  match k with | some a => Val p (.pk a) x ∧ i = some 0 | none => ∃ j, i = some (j + 1) ∧ p.w.hkeys[j]? = some x
/-- a closed plan and the events behind it -/
structure PlanIs (r q : Nat) (pl : Plan Term) (ins : List (Acct × NRef)) (outs : List (Option Acct × Nat × Nat)) (pub : Int) (cap : Nat)
    (chg : Option Acct) (len : Nat) (ext : Ext) (hk ord : List Nat) : Prop where
  ev : (∃ tip, .plan r q tip ins outs pub cap chg r len ext hk 0 true ∈ p.x) ∧ .join r [] 0 ord true ∈ p.x
  perm : ord.Perm (List.range (ins.length + outs.length)) ∧ (wired pl).length = ord.length ∧ 0 < ord.length
  hd : pl.q.hd = ⟨.ofNat ord.length, pl.q.hd.As, ofInt pub, P.branch, .ofNat ext.till, ext.coin, .num 0, (List.range len).map ((env p).memo (2 * r))⟩
  As : pl.q.hd.As.length = P.cells ord.length
  sp : ∀ (t i : Nat) (a : Act Term) (j : Nat), ord[t]? = some i → (wired pl)[t]? = some (a, j) → i < ins.length →
    a.sp = true ∧ ∃ m, ins[i]? = some ((q, j), m) ∧ noteAt p.w m = some a.nt
  out : ∀ (t i : Nat) (a : Act Term) (j : Nat), ord[t]? = some (ins.length + i) → (wired pl)[t]? = some (a, j) → a.sp = false ∧ noteAt p.w (.out r i) = some a.nt ∧
    ∃ y, outs[i]? = some y ∧ a.nt.v = .ofNat y.2.1 ∧ KeyIs p y.1 hk[i]? a.nt.pk
  none : ∀ i, outs.length ≤ i → noteAt p.w (.out r i) = none
  chg : ∃ n, pl.q.chg (symOps p.lt) P = some n ∧ n.v = .ofNat cap ∧ KeyIs p chg hk[outs.length]? n.pk ∧ pl.q.hd.As.getLast? = some n.psi
  made : ∀ (y : Head Term) n, y.txid = pl.q.hd.m (symOps p.lt) P → pl.q.chg (symOps p.lt) P = some n →
    madeBy p.w y = (((wired pl).filter (!·.1.sp)).map (·.1.nt) ++ [atFee n y.fee] : List (Note Term))
def okd (y : PackRec (designQ P two R Term (symOps p.lt))) : Bool := coinsOk y.oks ((designQ P two R Term (symOps p.lt)).packTxs y.pack)
def rolesD (to : List Role) : Doc Term := .list ((to.filter roles.contains).map Role.doc)
def owedD (b : Blk Term) : Doc Term := .bag ((owed (env p) p.w (b.flatten.map (·.1))).map dNote)
/-- the entry of an event; o stands for the bag of owed notes -/
def EntIs (o : Blk Term → Doc Term → Prop) (k : Nat) (d : Doc Term) : Ev → Prop
  | .send v to => if to.any roles.contains then match p.w.pack? v with
      | none => d = .cons (rolesD (roles := roles) to) (.n 0)
      | some y => ∃ s, o [y.pack.1] s ∧ d = .cons (rolesD (roles := roles) to)
          (.list [.n (if okd p y then 1 else 0), relW (env p) y.rel, dPP y.pack, s]) else d = .nil
  | .block _ par _ vs _ true _ => ∃ ks s, vs.mapM p.w.pack? = some ks ∧ o (Doc.sortOn p.lt (kP (symOps p.lt) P) (ks.map (·.pack.1))) s ∧
      d = .list [.n par, .list (ks.map fun y => relW (env p) y.rel), dBlk (Doc.sortOn p.lt (kP (symOps p.lt) P) (ks.map (·.pack.1))), s]
  | .block _ par _ _ _ false ok => ∃ b st, p.ms[k]? = some (.forge par b st) ∧
      if ok then ∃ s, o b s ∧ d = .list [.n par, .nil, dBlk b, s] else d = .list [.n par, dBlk b]
  | .offer v _ => ∃ y st, p.w.pack? v = some y ∧ p.ms[k]? = some (.offer y.pack st) ∧ y.rel = k + 1 ∧ d = .cons (relW (env p) (k + 1)) (dPP y.pack)
  | .deliver a _ tip => ∃ m, p.ms[k]? = some (.deliver a m tip) ∧ d = dNote m
  | .absorb _ tip _ false => ∃ t dk st fs, p.ms[k]? = some (.answer t dk tip st fs) ∧ d = dl dFact fs
  | .credit a (.got i) .. => d = .n 1 ∨ ∃ j < k, ∃ m tip n, p.x[j]? = some (.credit a m tip true) ∧ noteAt p.w m = some n ∧ p.w.got[i]? = some n
  | .reveal (.pk a) => ∃ x, Val p (.pk a) x ∧ d = .w x ∧ a ∈ accts
  | .reveal (.note (.out r i)) => (∃ q pl, Shut p r q pl) ∧ d = ((noteAt p.w (.out r i)).map dNote).getD (.n 0)
  | .reveal (.note (.got i)) => k + 1 = p.x.length → d = ((p.w.got[i]?).map dNote).getD (.n 0)
  | .ask _ _ _ _ pol to _ => d = if to.any roles.contains then .cons (rolesD (roles := roles) to) (dl (fun j : Nat => .n j)
      ((List.range' pol.lo (pol.hi - pol.lo) ++ reads two (pol.lo + 2 - (2 + two.toNat)) pol.hi).mergeSort)) else .nil
  | _ => d = .nil
/-- One world: plans, versions and entries in closed form. -/
structure Forms : Prop where
  len : p.x.length = p.ms.length ∧ p.w.view.length = p.ms.length
  plan : ∀ r q pl, Shut p r q pl → ∃ ins outs pub cap chg len ext hk ord, PlanIs p r q pl ins outs pub cap chg len ext hk ord
  one : ∀ e ∈ p.x, ∀ e' ∈ p.x, match e, e' with
    | .plan r .., .plan r' .. | .join r .., .join r' .. => r = r' → e = e'
    | .prove v r .., .prove v' r' .. => v = v' ∨ r = r' → e = e'
    | .prove v .., .offer v' _ => v ≠ v' | _, _ => True
  once : ∀ k k' v, Made p k v → Made p k' v → k = k'
  ver : ∀ k v r f an e, Ver p k v r f an e → ∃ y q pl n nd, p.w.pack? v = some y ∧ Shut p r q pl ∧ ChgOf p r n ∧ p.w.nodes[an]? = some nd ∧
    y.pack.1 = [(⟨pl.q.hd, .ofNat e, (wired pl).map (pairOf p q e), .ofNat f, (atFee n f).cm (symOps p.lt)⟩, nd.chain.length, anchor p nd)] ∧
    y.rel = k + 1 ∧ e = P.x nd.chain.length ∧ f < 2 ^ 64 ∧ okd p y = true ∧
    Before p k an ∧ (∀ i ∈ y.oks, i = pl.q.hd.m (symOps p.lt) P) ∧
    y.pack.2 = [⟨0, nd.chain.length, (env p).coin (k + 1) 63, [pl.q.hd.m (symOps p.lt) P], []⟩]
  agg : ∀ k v tip op args, Agg p k v tip op args → ∃ y ks nd l st, p.w.pack? v = some y ∧ args.mapM p.w.pack? = some ks ∧ p.w.nodes[tip]? = some nd ∧
    Before p k tip ∧ (∀ u ∈ args, ∃ k' < k, Made p k' u) ∧
    ChainCircuits.agg (symOps p.lt) P (arch (symOps p.lt) P (hGap P two R) nd.chain) op (ks.map (·.pack.1)) = some (l, st) ∧
    y.pack.1 = Doc.sortOn p.lt (kS (symOps p.lt) P) l ∧ y.oks = oksIn y.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧
    y.rel = ((ks.find? fun x => dPP x.pack == dPP y.pack).map (·.rel)).getD (k + 1) ∧ y.pack.2 = pT (symOps p.lt) P op (ks.map (·.pack)) y.pack.1
  /-- a pack that is shown was made before, by a prove, an offer or an aggregation -/
  pack : ∀ k j v y, PackAt p k j v → p.w.pack? v = some y → ∃ k' < k, Made p k' v
  kind : ∀ (k : Nat) (e : Ev) m, p.x[k]? = some e → p.ms[k]? = some m → match e with
    | .block _ _ _ _ _ false _ | .offer .. | .deliver .. | .absorb _ _ _ false => True
    | .plan .. => ∃ l, m.input = .ws l | _ => m.input = .nil
  ent : ∀ k e, p.x[k]? = some e → EntIs p (fun b s => k + 1 = p.x.length → s = owedD p b) k (ent p k) e
  free : ∀ y : Head Term, (∀ r q pl, Shut p r q pl → y.txid ≠ pl.q.hd.m (symOps p.lt) P) → madeBy p.w y = []
  hostile : ∀ n, (∃ r, ChgOf p r n ∨ ∃ t, OutAt p r t n) → ∀ f, hostileKey (env p) p.w (atFee n f) = (acct p n.pk).isNone ∧
    hostileKey (env p) p.w n = (acct p n.pk).isNone
  vis : ∀ h ν a, Shown p h ν → Val p ν a → ∃ k < h, a ∈ (Criterion.ent p k).words

/-- Two plays alike before the last answer: what is public corresponds. Q: related words. -/
structure Pub (q : KP P two R accts roles) (Q : Term → Term → Prop) : Prop where
  len : p.ms.length = q.ms.length
  inp : ∀ k, PR Q (inp p k) (inp q k)
  ent : ∀ k, k + 1 < p.ms.length → PR Q ((ent p k).wire p.lt) ((ent q k).wire q.lt)
  anc : ∀ an n n', (an = 0 ∨ ∃ j, j + 1 < p.ms.length ∧ ∃ par ep vs fs hon, p.x[j]? = some (.block an par ep vs fs hon true)) →
    p.w.nodes[an]? = some n → q.w.nodes[an]? = some n' → n.chain.length = n'.chain.length ∧ Q (anchor p n) (anchor q n')
  got : ∀ i : Nat, PR Q (((p.w.got[i]?).map dNote).getD (.n 0)) (((q.w.got[i]?).map dNote).getD (.n 0))
  hkeys : (∀ k a b, (a, b) ∈ (Criterion.inp p k).words.zip (Criterion.inp q k).words → (acct p a).isNone = (acct q b).isNone) →
    ∀ (i : Nat) a b, p.w.hkeys[i]? = some a → q.w.hkeys[i]? = some b → Q a b
  okd : ∀ (k : Nat) v l y v' l' y', p.x[k]? = some (.offer v l) → q.x[k]? = some (.offer v' l') → p.w.pack? v = some y → q.w.pack? v' = some y' →
    okd p y = okd q y'
  forge : ∀ (k : Nat) b par e vs fs ok b' par' e' vs' fs' ok', p.x[k]? = some (.block b par e vs fs false ok) →
    q.x[k]? = some (.block b' par' e' vs' fs' false ok') → ok = ok'
end DevicePrivacy.LedgerRules.Criterion
