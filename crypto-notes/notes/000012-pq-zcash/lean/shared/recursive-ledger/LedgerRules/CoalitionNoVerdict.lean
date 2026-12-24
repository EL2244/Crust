import LedgerRules.ProveMineVerdicts
import LedgerRules.PendingPackLift
/-! Active runs with objects of the coalition follow the ledger: the class reads no verdict of a wallet or a stranger. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
variable (g) in
/-- l: the events so far, s: their ledger. Every block: coins that the coalition cannot have used; accepted blocks: twins pure and exact (twinOk, apart), notes named (obN); the inputs of a proof or a job lie under its anchor; a lifted pack holds no body on two anchors. -/
def obW (l : List Ev) (s : CoreLeakView.S) : Ev → Bool
  | e@(.block _ par _ vs _ _ ok) => (vs.all fun u => (CoreLeakView.ents s u).all fun y => coinOk s l par y.1) && (!ok || (obN e && twinOk g l s e) && apart (CoreLeakView.lowerEv g s e))
  | e@(.agg ..) => once s e
  | .job r _ _ a _ | .prove _ r _ _ a .. => (s.t.plan r).q.acts.all fun y => !y.spend || s.t.born a y.n != []
  | _ => true
variable (g) in
def obw : List Ev → Bool | [] => true | e :: l => obW g l (CoreLeakView.run g l.reverse) e && obw l
variable (g) in
def inWild (x : List Ev) : Bool := PostAnswers.actv g x.reverse && obw g x.reverse
/-- a block event without its number, epoch, forms and verdict -/
def asked : Ev → Ev | .block _ p _ vs _ hon _ => .block 0 p 0 vs [] hon false | e => e
variable (accts roles g w s) in
structure More : Prop where
  blk : BlkFresh accts roles w s
  prs : Prs w
  box : Box w s
  idx : Idx g s
  apt : apart s = true
  tw : TwI g w s
theorem ob_blk {l b t ep vs fm hon e} (q : e = .block b t ep vs fm hon true) (h : obW g l s e = true) :
    obN e = true ∧ twinOk g l s e = true ∧ apart (CoreLeakView.lowerEv g s e) = true := by
  subst q; simp only [obW, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h; exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩
theorem more_start : More accts roles g (World.start (cD lt P two Kc)) {} :=
  ⟨fun a n e => by cases a <;> cases e; exact ⟨[], .nil, .nil⟩, nofun, box_start, (idx_start (lt := lt) (P := P) (two := two) (Kc := Kc)).1, rfl, twi_start⟩
theorem head_block {W} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {tip vs} (h : step E w (.mine tip vs) = some v) :
    ∃ b ep fm ok, v.ev.head? = some (.block b tip ep vs fm true ok) := by
  obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
  split at h <;> cases h
  · exact ⟨_, _, _, _, rfl⟩
  · unfold addBlock; split <;> exact ⟨_, _, _, _, rfl⟩
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
theorem said_mine {E m b p x vs f ok} (h : step E w m = some v) (ev : v.ev = .block b p x vs f true ok :: w.ev) : ∃ t l, m = .mine t l := by
  replace ev := congrArg List.head? ev
  cases m with
  | mine => exact ⟨_, _, rfl⟩
  | forge => steps h; cases h; unfold addBlock at ev; split at ev <;> cases ev
  | prove => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; cases ev
  | agg => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; cases ev
  | serve => obtain ⟨⟨_, q⟩, -, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h; cases h; cases ev
  | _ => steps h <;> cases h <;> cases ev
theorem said_blk {E m b p x vs f hon ok} (h : step E w m = some v) (ev : v.ev = .block b p x vs f hon ok :: w.ev) : (∃ t l, m = .mine t l) ∨ ∃ t b l, m = .forge t b l := by
  replace ev := congrArg List.head? ev
  cases m with
  | mine => exact .inl ⟨_, _, rfl⟩
  | forge => exact .inr ⟨_, _, _, rfl⟩
  | prove => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; cases ev
  | agg => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; cases ev
  | serve => obtain ⟨⟨_, q⟩, -, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h; cases h; cases ev
  | _ => steps h <;> cases h <;> cases ev
namespace Cw
variable (c : Cw accts roles g w s τ G) (L : Blks accts roles w s) (i : More accts roles g w s) (cl : Clean word w)
  {m : Move (cD lt P two Kc)} {e : Ev} (h : step (symEnv accts roles lt) w m = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actE s e = true)
include c L i cl h ev ac
/-- the verdict; the test on e reads its request only -/
theorem verdict (cap : ∀ p d tip q tape, m = .plan p d tip q tape → q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32)
    (ob : obW g w.ev s (asked e) = true) : Vd g s e := by
  have vo : Vo g w v s → Vd g s e := fun ⟨_, q, k⟩ => by cases ev.symm.trans q; exact k
  rcases c.v_restP (c.inj i.blk i.apt i.tw) i.idx cl h ev ac (by cases e <;> first | exact ob | rfl) L i.box cap with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | k
  · exact vo (c.v_prove L h fun _ _ _ _ q y my sp => by cases ev.symm.trans q; simpa [sp] using List.all_eq_true.1 ob y my)
  · obtain ⟨_, _, _, _, q⟩ := head_block h; rw [ev] at q; cases q
    exact vo (c.v_mine i.blk (c.inj i.blk i.apt i.tw) i.idx (fun u mu => List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ob).1 u mu)) h)
  · exact k
theorem obeyW (sr : Srt w) (vd : Vd g s e) (ob : obW g w.ev s e = true) : (∀ b t ep vs fm hon, e = .block b t ep vs fm hon true → obN e = true) ∧
    PostAnswers.Obey g w s v (CoreLeakView.lowerEv g s e) m := by
  have bl : ∀ b t ep vs fm hon, e = .block b t ep vs fm hon true → obN e = true := by
    exact fun _ _ _ _ _ _ q => (ob_blk q ob).1
  refine ⟨bl, (step_pk c.inv h).elim (fun ⟨_, _, _, _, q⟩ => ?_) fun ⟨⟨_, q, k⟩, _⟩ => ?_⟩
  · subst q; exact (c.v_aggP (c.inj i.blk i.apt i.tw) i.idx cl h ev ac (by cases e <;> first | exact ob | rfl)).2.2 sr
  cases ev.symm.trans q
  by_cases bk : ∃ b t ep vs fm hon, e = .block b t ep vs fm hon true
  · obtain ⟨_, _, _, _, _, _, bk⟩ := bk
    have : anc v (CoreLeakView.cls (CoreLeakView.lowerEv g s e) w.nodes.length) = anc v w.nodes.length ∨ v.nodes.length = w.nodes.length := (Classical.em (v.nodes = w.nodes)).symm.imp
      (fun ne => let ⟨_, _, _, _, _, _, b, hb⟩ := (step_cases h).resolve_right fun k => ne k.1
        twin_obey c.dl.ord (fun _ _ _ _ => c.key_fun) c.d.ok ⟨c.d.lay.2.2, c.dl.lag⟩ c.inv (step_ok c.inv h).inv c.sim.k sr i.tw b hb ev ne
          (ob_blk bk ob).2.1) (congrArg _)
    rcases said_blk h (bk ▸ ev) with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact this
  refine c.obey L sr h ev ac ?_
  cases e with
  | agg => cases k
  | job => exact ob
  | block _ _ _ _ _ _ ok => cases ok; rfl; exact absurd ⟨_, _, _, _, _, _, rfl⟩ bk
  | ask _ a tip n _ _ ok =>
    cases ok; rfl
    have z : s.t.credited tip a (CoreLeakView.ref s n) = true := Option.some.inj (Option.some.inj ((put?_ok ..).symm.trans (vd _ rfl)))
    cases t : w.nodes[tip]? with
    | none => simp [Tab.credited, Tab.node, List.getElem?_eq_none (c.sim.k.len.2.2 ▸ List.getElem?_eq_none_iff.1 t), show (default : AllowedLeakage.Node).path = [] from rfl] at z
    | some y =>
      obtain ⟨x, q⟩ := Option.isSome_iff_exists.1 (c.credited i.box t ▸ z); obtain ⟨q, u⟩ := Option.filter_eq_some_iff.1 q
      exact bne_iff_ne.2 (c.cred i.box t (c.nm_of q).1 u).2
  | _ => rfl
theorem more_step (hs : s = CoreLeakView.run g w.ev.reverse) (sr : Srt w) (ob : obW g w.ev s e = true) (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s e) τ') (ln : (CoreLeakView.lowerEv g s e).t.nodes.length = v.nodes.length)
    (r : Refs v) : More accts roles g v (CoreLeakView.lowerEv g s e) := by
  have pr := prs_step c.inv h i.prs
  have nd : nids w <+: nids v := by
    obtain ⟨xs, q, _⟩ := (step_grow c.inv (fun pl f n m => by
      change n ∈ (Option.toList _).map _ at m; change ((Option.toList _).map _).head? = _
      generalize SReq.chg .. = o at m ⊢; cases o
      · cases m
      · cases List.mem_singleton.1 m; rfl) h).names
    rw [show nids v = nids (w.nameS xs) from congrArg (List.map _) q]; exact (nids_pre xs w).1
  suffices BlkFresh accts roles v (CoreLeakView.lowerEv g s e) ∧ apart (CoreLeakView.lowerEv g s e) = true ∧ TwI g v (CoreLeakView.lowerEv g s e) from
    ⟨this.1, pr, c.box_step L i.box h ev ac x, c.idx_stepP (c.inj i.blk i.apt i.tw) i.idx cl h ev ac (by cases e <;> first | exact ob | rfl) x, this.2.1, this.2.2⟩
  have pf := (low_step (g := g) s e).2.1
  by_cases q : v.nodes = w.nodes
  · have z := pf.eq_of_length (by rw [ln, c.sim.k.len.2.2, q])
    refine ⟨fun a n t => ?_, by rw [apart, ← z]; exact i.apt, i.tw.keep ev q z x⟩
    rw [Tab.node, ← z]
    exact bg_imp (i.blk a n (q ▸ t)) fun _ _ k => ⟨k.1, k.2.1.mono x, k.2.2.mono x nd (ev ▸ List.subset_cons_self ..)⟩
  obtain ⟨_, _, _, _, _, _, b, hb⟩ := (step_cases h).resolve_right fun k => q k.1
  obtain ⟨_, _, _, a1, a2, _⟩ := (block_forms c.inv b).resolve_left q
  obtain ⟨o1, o3, o2⟩ := ob_blk (List.head_eq_of_cons_eq (ev.symm.trans a2)) ob
  exact ⟨(c.blk2_add (step_ok c.inv h).inv r pr i.blk b hb ev o1 x nd).resolve_left q, o2,
    twi_add c.dl.ord (fun _ _ _ _ => c.key_fun) c.d.ok ⟨c.d.lay.2.2, c.dl.lag⟩ c.inv (step_ok c.inv h).inv c.sim.k sr i.tw b hb ev q o3 hs x⟩
end Cw
theorem obW_req {l e} (h : obW g l s e = true) : obW g l s (asked e) = true := by
  cases e <;> first | exact h | exact Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 h).1, rfl⟩
variable (d : DialOk g P)
include d
theorem wild_run (dl : Dials g lt P two Kc) {ms mde} (r : run EE (World.start _) ms = some w) (f : fair mde w = true) (p : inWild g w.ev.reverse = true) :
    PostAnswers.Obeys EE g ms ∧ Kept accts roles g w ∧ More accts roles g w (CoreLeakView.run g w.ev.reverse) := by
  simp only [inWild, Bool.and_eq_true, List.reverse_reverse] at p
  refine ran d dl (B := fun x => obw g x = true) (I := fun u => More accts roles g u (CoreLeakView.run g u.ev.reverse)) (fun _ _ h => (Bool.and_eq_true_iff.1 h).2) more_start
    (fun _ _ _ _ _ ra c k i ag st ev ac fa b => ?_) r ⟨p.1, fair_any f⟩ p.2
  have ob := (Bool.and_eq_true_iff.1 (ev ▸ b :)).1
  have cl := run_clean (knows_sym.duty (hGap_pub two Kc) (virtPub_empty d.lay.2.2) d.ok c.law.toSound) ra fun _ _ => trivial
  have vd := c.verdict k.blks i cl st ev ac (fun _ _ _ _ _ q => plan_cap (q ▸ st) fa) (obW_req ob)
  refine ⟨⟨c.obeyW k.blks i cl st ev ac k.srt vd ob, agrees_cons ev ag vd⟩, fun ⟨_, _, _, _, _, K, x, _⟩ kv => ?_⟩
  rw [DeliverySim.run_cons ev] at K x ⊢; exact c.more_step k.blks i cl st ev ac rfl k.srt ob x K.len.2.2 kv.refs
/-- step form: the verdict on one more aggregate or mine move, from tests on its request alone -/
theorem lvA (dl : Dials g lt P two Kc) {ms m e} (r : run EE (World.start _) ms = some w) (f : fair .any w = true) (p : inWild g w.ev.reverse = true)
    (h : step EE w m = some v) (ev : v.ev = e :: w.ev) (k : (∃ a t op l, m = .agg a t op l) ∨ ∃ t l, m = .mine t l)
    (ac : PostAnswers.actE (CoreLeakView.run g w.ev.reverse) (asked e) = true) (ob : obW g w.ev (CoreLeakView.run g w.ev.reverse) (asked e) = true) : Vd g (CoreLeakView.run g w.ev.reverse) e := by
  obtain ⟨o, kp, i⟩ := wild_run d dl r f p
  have pa : PostAnswers.actv g w.ev = true := by simp only [inWild, Bool.and_eq_true, List.reverse_reverse] at p; exact p.1
  have fo := PostAnswers.sim_run d r pa f o
  have c : Cw .. := ⟨d, dl, run_inv r, fo.sim, uqU fo.sim.p d ⟨_, r⟩ (PostAnswers.act_tape pa), PostAnswers.act_tape pa, dl.young f, kp.xp, PostAnswers.act_nil fo.sim.p rfl pa⟩
  rcases k with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · have h0 := h; obtain ⟨_, _, h0⟩ := bind_some h0; obtain ⟨_, _, h0⟩ := bind_some h0; cases h0; cases ev
    exact (c.v_aggP (c.inj i.blk i.apt i.tw) i.idx
      (run_clean (knows_sym.duty (hGap_pub two Kc) (virtPub_empty d.lay.2.2) d.ok c.law.toSound) r fun _ _ => trivial) h rfl ac ob).1
  · obtain ⟨_, _, _, _, q⟩ := head_block h; rw [ev] at q; cases q
    obtain ⟨_, q, k⟩ := c.v_mine i.blk (c.inj i.blk i.apt i.tw) i.idx (fun u mu => List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ob).1 u mu)) h
    cases ev.symm.trans q; exact k
/-- full step form: the verdict on any next move within the caps -/
theorem verdict_wild (dl : Dials g lt P two Kc) {ms m e} (r : run EE (World.start _) ms = some w) (f : fair .any w = true) (p : inWild g w.ev.reverse = true)
    (h : step EE w m = some v) (ev : v.ev = e :: w.ev) (cap : ∀ p d tip q tape, m = .plan p d tip q tape → q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32)
    (ac : PostAnswers.actE (CoreLeakView.run g w.ev.reverse) (asked e) = true) (ob : obW g w.ev (CoreLeakView.run g w.ev.reverse) (asked e) = true) : Vd g (CoreLeakView.run g w.ev.reverse) e := by
  by_cases k : ∃ t l, m = .mine t l
  · exact lvA d dl r f p h ev (.inr k) ac ob
  obtain ⟨o, kp, i⟩ := wild_run d dl r f p
  have pa : PostAnswers.actv g w.ev = true := by simp only [inWild, Bool.and_eq_true, List.reverse_reverse] at p; exact p.1
  have fo := PostAnswers.sim_run d r pa f o
  have c : Cw .. := ⟨d, dl, run_inv r, fo.sim, uqU fo.sim.p d ⟨_, r⟩ (PostAnswers.act_tape pa), PostAnswers.act_tape pa, dl.young f, kp.xp, PostAnswers.act_nil fo.sim.p rfl pa⟩
  by_cases q : asked e = e
  · exact c.verdict kp.blks i (run_clean (knows_sym.duty (hGap_pub two Kc) (virtPub_empty d.lay.2.2) d.ok c.law.toSound) r fun _ _ => trivial) h ev (q ▸ ac) cap ob
  cases e <;> try exact absurd rfl q
  rename_i hon _; cases hon; · nofun
  exact absurd (said_mine h ev) k
variable (da : ∀ lt, StrictTotal lt → Dials g lt P two Kc) {mde} (p : KP P two Kc accts roles) (h : p.good mde (inWild g) = true)
include da h
/-- Active runs: every move obeys, and the ledger's verdict is the design's. -/
theorem obeys_wild : PostAnswers.Obeys (symEnv accts roles p.lt) g p.ms := by
  simp only [Play.good, Bool.and_eq_true] at h; exact (wild_run d (da _ p.ord) p.ok h.1.1.1 h.2).1
theorem fol_wild : PostAnswers.Fol accts roles g p.w := by
  have o := obeys_wild d da p h
  simp only [Play.good, inWild, Play.x, Bool.and_eq_true, List.reverse_reverse] at h
  exact PostAnswers.sim_run d p.ok h.2.1 h.1.1.1 o
omit h in
/-- either class -/
theorem obeys_either (h : p.good mde (fun x => inAct g x || inWild g x) = true) : PostAnswers.actv g p.w.ev = true ∧ PostAnswers.Obeys (symEnv accts roles p.lt) g p.ms :=
  let ⟨f, b⟩ := Bool.and_eq_true_iff.1 h
  (Bool.or_eq_true_iff.1 b).elim (fun b => have k := Bool.and_eq_true_iff.2 ⟨f, b⟩; ⟨(fol_act d da p k).pas, obeys_act d da p k⟩)
    fun b => have k := Bool.and_eq_true_iff.2 ⟨f, b⟩; ⟨(fol_wild d da p k).pas, obeys_wild d da p k⟩
end LedgerRules.Criterion.CoalitionObjects
#print axioms LedgerRules.Criterion.CoalitionObjects.obeys_wild
#print axioms LedgerRules.Criterion.CoalitionObjects.fol_wild
#print axioms LedgerRules.Criterion.CoalitionObjects.verdict_wild
