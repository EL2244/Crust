import LedgerRules.DeliveredNoteNames
/-! Interface for the simulation proof with objects of the coalition: presses of a hostile host, answers, offers, forged blocks, blocks that hold offers. -/
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} (E : Env Term) (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) (s : CoreLeakView.S)
/-- honest code neither sends nor aggregates an offer; mined forms of honest plans keep to cap and range -/
def actE : Ev → Bool
  | .deliver .. | .part .. | .reveal (.disk ..) => false
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ tape _ => tape == 0
  | .send u _ => (s.t.pack u).1.own.isEmpty | .agg _ _ _ _ args _ => args.all fun u => (s.t.pack u).1.own.isEmpty
  | .block _ _ _ _ fs _ _ => fs.all fun f => f.plan.all fun r => f.fee ≤ (s.t.plan r).q.cap && f.tag + 1 < 2 ^ 64
  | _ => true
/-- newest first -/
def actv : List Ev → Bool | [] => true | e :: l => actE (CoreLeakView.run g l.reverse) e && actv l
/-- the same with deliveries -/
def actD : Ev → Bool | .deliver _ n _ => dlvOk s n | e => actE s e
def actd : List Ev → Bool | [] => true | e :: l => actD (CoreLeakView.run g l.reverse) e && actd l
def Off (u : Nat) (k : PackRec (cD lt P two Kc)) : Prop := (∃ h, .offer u h ∈ w.ev) ∧ w.pack? u = some k
def offS (u : Nat) : Stamp := ⟨0, [], u, [u + 1]⟩
def SA (τ : List Nat) (a : Stamp × List (Form × Nat)) (b : Nat × Pack Term) : Prop :=
  SM w s τ a b ∨ ∃ u k, Off w u k ∧ a = (offS u, []) ∧ b = (k.rel, k.pack) ∧ τ[u]? = some k.rel
/-- honest plans' forms in an object of the coalition -/
def HF (fs : List Form) : Prop := ∀ f ∈ fs, ∃ r x, Cl w r x ∧ (f = CoreLeakView.formOf s r f.e f.fee ∧ f.e + 1 < 2 ^ 64 ∧ f.fee ≤ (s.t.plan r).q.cap ∨
  f = { CoreLeakView.formOf s r 0 f.fee with skip := [(s.t.plan r).q.me] })
inductive Show (τ : List Nat) : LEv → CoreLeakView.Ex → Doc Term → Prop
  | carryOver {z e d} : DeliverySim.Show E g w s τ z e d → Show τ z e d
  | pressX (p) (q : SReq Term) : (∃ a ∈ E.accts, a.1 = p) →
      Show τ (.oracle p) (.host p) (.cons (dSReq q) (((device (cD lt P two Kc) E p q).map fun x => docSigs x.2).getD (.n 0)))
  | credit (b : Bool) : Show τ (.credit b) .nil (.n (if b then 1 else 0))
  | answer (d) : Show τ (.own 1) .nil d
  | offer {u k fs} : Off w u k → τ[u]? = some k.rel → HF w s fs → Show τ (.both (.send [.chain] (offS u)) (.held fs)) .nil (.cons (relW E k.rel) (dPack k.pack))
  | forgeNo (tip : Nat) (b : Blk Term) : Show τ (.both (.own 2) (.both (.held []) (.notes []))) .nil (.list [.n tip, dBlk b])
  | forge {fs ns ms} (tip : Nat) (b : Blk Term) : HF w s fs → NB w s ns ms →
      Show τ (.both (.own 2) (.both (.held fs) (.notes ns))) .nil (.list [.n tip, .nil, dBlk b, bagN ms])
  | mixed {as bs fs ns ms} {bk : Blk Term} (par e : Nat) : All2 (SA w s τ) as bs → HF w s fs → NB w s ns ms → bk.Perm (bs.map (·.2)) →
      Show τ (.both (.block 0 par e (as.map (tagS g))) (.both (.held fs) (.notes ns))) .nil
        (.list [.n par, .list (bs.map fun b => relW E b.1), dBlk bk, bagN ms])
/-- the part of an entry that echoes what the coalition wrote (with the verdict on a forged block) -/
def echo : LEv → Doc Term → Doc Term
  | .oracle _, .cons a _ => a | .own _, d => d | .both (.send ..) (.held _), .cons _ b => b
  | .both (.own _) _, .cons a (.cons b (.cons c _)) => .list [a, b, c] | .both (.own _) _, d => d | _, _ => .nil
/-- parent and verdict of forged blocks -/
def hbit : Ev → Option (Nat × Bool) | .block _ par _ _ _ false ok => some (par, ok) | _ => none
structure SimK (τ : List Nat) : Prop where
  t : w.t = s.t.out.length + 1 ∧ ∀ u, u ∉ w.taint ↔ (s.t.pack u).1.own = []
  tau : τ.length = w.packs.length ∧ τ.Pairwise (· < ·) ∧ ∀ t ∈ τ, t < w.t
  len : s.t.packs.length = w.packs.length ∧ s.anc.length = w.packs.length ∧ s.t.nodes.length = w.nodes.length
  off : ∀ u ∈ w.taint, ∃ k, Off w u k ∧ s.t.pack u = (offS u, 0) ∧ CoreLeakView.ents s u = [] ∧ τ[u]? = some k.rel
  yes : ∀ v k, w.pack? v = some k → (s.t.pack v).1.own = [] → (s.t.pack v).2 = 0 ∧ SM w s τ ((s.t.pack v).1, CoreLeakView.ents s v) (k.rel, k.pack) ∧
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
/-- Obey, and twin blocks of the coalition have one anchor -/
def Obey (w' : World (cD lt P two Kc)) (s' : CoreLeakView.S) : Move (cD lt P two Kc) → Prop
  | .forge .. => anc w' (CoreLeakView.cls s' w.nodes.length) = anc w' w.nodes.length ∨ w'.nodes.length = w.nodes.length
  | m => DeliverySim.Obey g w s w' s' m
def Obeys (ms : List (Move (cD lt P two Kc))) : Prop := ∀ a m b u v, ms = a ++ m :: b → run E (World.start _) a = some u → step E u m = some v →
  Obey g u (CoreLeakView.run g u.ev.reverse) v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true
/-- what deliveries add to Obey -/
def More (w' : World (cD lt P two Kc)) (m : Move (cD lt P two Kc)) : Prop := Apart w' ∧ ∀ a k d tip n, m = .credit a (.got k) d tip → w.nodes[tip]? = some n →
  s.t.credited tip a (CoreLeakView.ref s (.got k)) = ((noteAt w (.got k)).filter fun m => (inboxAt w a.1 n).contains (a, m)).any (credited w n a)
structure Pre (accts : List Acct) (roles : List LedgerRules.Role) (τ : List Nat) (m : Move (cD lt P two Kc)) (v : World (cD lt P two Kc)) : Prop where
  d : DialOk g P
  reach : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w
  eq : s = CoreLeakView.run g w.ev.reverse
  sim : Sim (symEnv accts roles lt) g w s τ
  uq : Uq (symEnv accts roles lt) w s
  step : step (symEnv accts roles lt) w m = some v
  pas : actd g v.ev = true ∧ fair .any v = true
  ob : Obey g w s v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true
  more : More w s v m
def Post (τ : List Nat) (v : World (cD lt P two Kc)) : Prop := let s' := CoreLeakView.run g v.ev.reverse; ∃ τ' z e d,
  SimP E v s' ∧ SimK v s' τ' ∧ Ext w s τ v s' τ' ∧ s'.t.out = z :: s.t.out ∧ s'.ex = e :: s.ex ∧ v.view = d :: w.view ∧ Show E g v s' τ' z e d ∧
  (v.packs.length ≠ w.packs.length → τ' = τ ++ [w.t])
structure Fol (accts : List Acct) (roles : List LedgerRules.Role) (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) : Prop where
  reach : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w
  pas : actv g w.ev = true
  agr : CoreLeakView.agrees g w.ev.reverse = true
  sim : Sim (symEnv accts roles lt) g w (CoreLeakView.run g w.ev.reverse) (tauOf g w.ev)
  t : w.t = w.ev.length + 1
structure FolD (accts : List Acct) (roles : List LedgerRules.Role) (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) : Prop where
  reach : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w
  pas : actd g w.ev = true
  agr : CoreLeakView.agrees g w.ev.reverse = true
  sim : Sim (symEnv accts roles lt) g w (CoreLeakView.run g w.ev.reverse) (tauOf g w.ev)
  t : w.t = w.ev.length + 1
theorem actv_d : ∀ {x : List Ev}, actv g x = true → actd g x = true
  | [], _ => rfl
  | e :: l, h => by
    have q := Bool.and_eq_true_iff.1 h
    exact Bool.and_eq_true_iff.2 ⟨by cases e <;> first | exact q.1 | exact absurd q.1 Bool.false_ne_true, actv_d q.2⟩
theorem Fol.toD {accts roles g} {w : World (cD lt P two Kc)} (h : Fol accts roles g w) : FolD accts roles g w := ⟨h.reach, actv_d g h.pas, h.agr, h.sim, h.t⟩
end LedgerRules.Priv.DeliverySim.PostAnswers
