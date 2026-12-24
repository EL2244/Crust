import LedgerRules.DeliveryFollowsLedger
import LedgerRules.DeliveryPendVerdicts
/-! Runs with deliveries follow the ledger: the class reads no verdict of a wallet or a stranger. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.DeliveryRuns
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim LedgerRules.Criterion.CoalitionObjects
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
variable (g) in
/-- obW, with delivered notes allowed in forms of the coalition -/
def obX (l : List Ev) (s : CoreLeakView.S) : Ev → Bool
  | e@(.block _ par _ vs _ _ ok) => (vs.all fun u => (CoreLeakView.ents s u).all fun y => coinOk s l par y.1) && (!ok || (obM s e && twinOk g l s e) && CoalitionObjects.apart (CoreLeakView.lowerEv g s e))
  | e => obW g l s e
variable (g) in
def obx : List Ev → Bool | [] => true | e :: l => obX g l (CoreLeakView.run g l.reverse) e && obx l
variable (g) in
def inWildD (x : List Ev) : Bool := PostAnswers.actd g x.reverse && PostAnswers.calm g x.reverse && obx g x.reverse
variable (accts roles g w s) in
structure More : Prop where
  blk : BlkFresh accts roles w s
  prs : CoalitionObjects.Prs w
  box : Box w s
  idx : Idx g s
  apt : CoalitionObjects.apart s = true
  tw : TwI g w s
theorem ob_blk {l b t ep vs fm hon e} (q : e = .block b t ep vs fm hon true) (h : obX g l s e = true) :
    obM s e = true ∧ twinOk g l s e = true ∧ CoalitionObjects.apart (CoreLeakView.lowerEv g s e) = true := by
  subst q; simp only [obX, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h; exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩
theorem more_start : More accts roles g (World.start (cD lt P two Kc)) {} :=
  ⟨fun a n e => by cases a <;> cases e; exact ⟨[], .nil, .nil⟩, nofun, box_start, (idx_start (lt := lt) (P := P) (two := two) (Kc := Kc)).1, rfl,
    twi_start⟩
theorem obX_req {l e} (h : obX g l s e = true) : obW g l s (asked e) = true := by
  cases e <;> first | exact h | exact Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 h).1, rfl⟩
namespace Cw
variable (c : Cw accts roles g w s τ G) (L : Blks accts roles w s) (i : More accts roles g w s) (cl : Clean word w)
  {m : Move (cD lt P two Kc)} {e : Ev} (h : step (symEnv accts roles lt) w m = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actD s e = true)
include c L i cl h ev ac
/-- the verdict; the test on e reads its request only -/
theorem verdict (cap : ∀ p d tip q tape, m = .plan p d tip q tape → q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32)
    (ob : obW g w.ev s (asked e) = true) : Vd g s e := by
  have vo : Vo g w v s → Vd g s e := fun ⟨_, q, k⟩ => by cases ev.symm.trans q; exact k
  rcases c.v_restP (c.inj i.blk i.apt i.tw) i.idx cl h ev ac (by cases e <;> first | exact ob | rfl) L i.box (c.bk i.blk) cap with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | k
  · exact vo (c.v_prove L h fun _ _ _ _ q y my sp => by cases ev.symm.trans q; simpa [sp] using List.all_eq_true.1 ob y my)
  · obtain ⟨_, _, _, _, q⟩ := head_block h; rw [ev] at q; cases q
    exact vo (c.v_mine i.blk (c.inj i.blk i.apt i.tw) i.idx (fun u mu => List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ob).1 u mu)) h)
  · exact k
theorem obeyW (sr : Srt w) (vd : Vd g s e) (ob : obX g w.ev s e = true) : (∀ b t ep vs fm hon, e = .block b t ep vs fm hon true → obM s e = true) ∧
    PostAnswers.Obey g w s v (CoreLeakView.lowerEv g s e) m := by
  have bl : ∀ b t ep vs fm hon, e = .block b t ep vs fm hon true → obM s e = true := by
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
theorem more_step (hs : s = CoreLeakView.run g w.ev.reverse) (sr : Srt w) (ob : obX g w.ev s e = true) (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s e) τ') (ln : (CoreLeakView.lowerEv g s e).t.nodes.length = v.nodes.length)
    (r : Refs v) : More accts roles g v (CoreLeakView.lowerEv g s e) := by
  have pr := prs_step c.inv h i.prs
  have nd : nids w <+: nids v := by
    obtain ⟨xs, q, _⟩ := (step_grow c.inv (fun pl f n m => by
      change n ∈ (Option.toList _).map _ at m; change ((Option.toList _).map _).head? = _
      generalize SReq.chg .. = o at m ⊢; cases o
      · cases m
      · cases List.mem_singleton.1 m; rfl) h).names
    rw [show nids v = nids (w.nameS xs) from congrArg (List.map _) q]; exact (nids_pre xs w).1
  suffices BlkFresh accts roles v (CoreLeakView.lowerEv g s e) ∧ CoalitionObjects.apart (CoreLeakView.lowerEv g s e) = true ∧ TwI g v (CoreLeakView.lowerEv g s e) from
    ⟨this.1, pr, c.box_step L i.box (c.bk i.blk) h ev ac x, c.idx_stepP (c.inj i.blk i.apt i.tw) i.idx cl h ev ac (by cases e <;> first | exact ob | rfl) x, this.2.1, this.2.2⟩
  have nx : PostAnswers.NX w.names v.names := by
    rcases PostAnswers.step_ng h with ⟨_, _, _, rfl⟩ | ⟨q, _⟩
    · obtain ⟨_, _, st⟩ := bind_some h; cases st; exact (PostAnswers.ng_fold (fun w _ => PostAnswers.ng_fold (fun w _ => PostAnswers.ng_name w _ _ _) _ w) _ w).1.trans (PostAnswers.nx_nameS _ _)
    · exact q.1
  have pf := (low_step (g := g) s e).2.1
  by_cases q : v.nodes = w.nodes
  · have z := pf.eq_of_length (by rw [ln, c.sim.k.len.2.2, q])
    refine ⟨fun a n t => ?_, by rw [CoalitionObjects.apart, ← z]; exact i.apt, i.tw.keep ev q z x⟩
    rw [Tab.node, ← z]
    exact bg_imp (i.blk a n (q ▸ t)) fun _ _ k => ⟨k.1, k.2.1.mono x nx, k.2.2.mono x nd (ev ▸ List.subset_cons_self ..)⟩
  obtain ⟨_, _, _, _, _, _, b, hb⟩ := (step_cases h).resolve_right fun k => q k.1
  obtain ⟨_, _, _, a1, a2, _⟩ := (block_forms c.inv b).resolve_left q
  obtain ⟨o1, o3, o2⟩ := ob_blk (List.head_eq_of_cons_eq (ev.symm.trans a2)) ob
  exact ⟨(c.blk2_add (step_ok c.inv h).inv r pr i.blk b hb ev o1 x nd).resolve_left q, o2,
    twi_add c.dl.ord (fun _ _ _ _ => c.key_fun) c.d.ok ⟨c.d.lay.2.2, c.dl.lag⟩ c.inv (step_ok c.inv h).inv c.sim.k sr i.tw b hb ev q o3 hs x⟩
end Cw
variable [Rich P]
theorem Kept.stepB (c : Cw accts roles g w (CoreLeakView.run g w.ev.reverse) τ G) (k : Kept accts roles g w) {m e} (h : LedgerRules.step EE w m = some v) (ev : v.ev = e :: w.ev)
    (ob : ∀ b t ep vs fm hon, e = .block b t ep vs fm hon true → obM (CoreLeakView.run g w.ev.reverse) e = true)
    (po : PostAnswers.Post EE g w (CoreLeakView.run g w.ev.reverse) τ v) (fv : fair .any v = true) : Kept accts roles g v := by
  have nx : PostAnswers.NX w.names v.names := by
    rcases PostAnswers.step_ng h with ⟨_, _, _, rfl⟩ | ⟨q, _⟩
    · obtain ⟨_, _, st⟩ := bind_some h; cases st; exact (PostAnswers.ng_fold (fun w _ => PostAnswers.ng_fold (fun w _ => PostAnswers.ng_name w _ _ _) _ w) _ w).1.trans (PostAnswers.nx_nameS _ _)
    · exact q.1
  obtain ⟨τ', _, _, _, p, K, x, _⟩ := po
  rw [DeliverySim.run_cons ev] at p K x
  have r := refs_step c.inv h c.sim.p p k.refs
  refine ⟨DeliverySim.run_cons ev ▸ ?_, r, srt_step c.dl.ord c.inv h k.srt, fun y my => ?_, ?_⟩
  · have same : v.nodes = w.nodes → Blks accts roles v (CoreLeakView.lowerEv g (CoreLeakView.run g w.ev.reverse) e) := fun q a n t => by
      rw [Tab.node, ← (low_step _ e).2.1.eq_of_length (by rw [K.len.2.2, c.sim.k.len.2.2, q])]
      have L := k.blks a n (q ▸ t)
      exact ⟨fun f m => let ⟨z, u, o, y⟩ := L.1 f m; ⟨z, u, o, y.mono x nx⟩, fun z m => let ⟨f, u, y⟩ := L.2 z m; ⟨f, u, y.mono x nx⟩⟩
    rcases step_cases h with ⟨_, _, _, _, _, _, q, hb⟩ | ⟨q, _⟩
    · exact (block_forms c.inv q).elim same fun ⟨_, _, _, _, t, _⟩ =>
        (c.blks_add r (step_ok c.inv h).inv k.blks q hb ev (ob _ _ _ _ _ _ (List.head_eq_of_cons_eq (ev.symm.trans t))) x).elim same id
    · exact same q
  · rw [DeliverySim.run_cons ev] at my
    refine ((low_step _ e).2.2 y my).elim (k.xp y) fun ⟨t, q⟩ => ?_
    have := c.ht t; have := Nat.div_le_self (CoreLeakView.ht (CoreLeakView.run g w.ev.reverse) t - 1) g.E
    omega
  · rcases PostAnswers.step_ng h with ⟨_, n, _, rfl⟩ | ⟨q, _⟩
    · obtain ⟨_, _, st⟩ := bind_some h; unchg st w; cases st; intro y my
      refine (List.mem_append.1 my).elim (k.gv y) fun z => ?_
      cases List.mem_singleton.1 z
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 fv).1).1 _ (.head _)
      exact UInt64.le_iff_toNat_le.2 ((nm_id (E := EE) (sv n)).2 ▸ Nat.max_eq_left (Rich.v (P := P)) ▸ of_decide_eq_true this :)
    · rw [q.2]; exact k.gv
variable (d : DialOk g P) (dl : Dials g lt P two Kc)
include d dl
theorem ranX {ms} (r : run EE (World.start _) ms = some w) (p : PostAnswers.actd g w.ev = true ∧ fair .any w = true)
    (b : PostAnswers.calm g w.ev = true ∧ obx g w.ev = true) :
    (PostAnswers.Obeys EE g ms ∧ PostAnswers.Mores EE g ms) ∧ Kept accts roles g w ∧ PostAnswers.AI w ∧ PostAnswers.CI w (CoreLeakView.run g w.ev.reverse) ∧ More accts roles g w (CoreLeakView.run g w.ev.reverse) := by
  rw [← ms.reverse_reverse] at r ⊢
  generalize ms.reverse = l at r ⊢
  induction l generalizing w with
  | nil => cases r; exact ⟨⟨fun a _ _ _ _ e => (by cases a <;> cases e), fun a _ _ _ _ e => (by cases a <;> cases e)⟩, kept_start, ⟨nofun, nofun, nofun, nofun, nofun⟩, .nil, more_start⟩
  | cons m a ih =>
    rw [List.reverse_cons] at r ⊢
    have gi := PostAnswers.gi_of r p.1
    unfold run at r; rw [List.foldlM_append] at r
    obtain ⟨u, ra, st⟩ := bind_some r
    replace st : step EE u m = some w := by simpa using st
    have le := (step_ok (run_inv ra) st).le; have pu := PostAnswers.backD le p
    obtain ⟨e, ev⟩ := step_ev st
    obtain ⟨o, k, ai, ci, i⟩ := ih pu ⟨PostAnswers.calm_back le.ev b.1, (Bool.and_eq_true_iff.1 (ev ▸ b.2 :)).2⟩ ra
    have fo := PostAnswers.sim_runD d ra pu.1 pu.2 o.1 o.2
    have c : Cw .. := ⟨d, dl, run_inv ra, fo.sim, uqU fo.sim.p d ⟨_, ra⟩ (PostAnswers.actd_tape pu.1), PostAnswers.actd_tape pu.1, dl.young pu.2, k.xp, PostAnswers.gi_of ra pu.1, k.gv⟩
    have ob := (Bool.and_eq_true_iff.1 (ev ▸ b.2 :)).1; have ac := PostAnswers.act_headD rfl ev p.1
    have cl := run_clean (knows_sym.duty (hGap_pub two Kc) (virtPub_empty d.lay.2.2) d.ok c.law.toSound) ra fun _ _ => trivial
    have vd := c.verdict k.blks i cl st ev ac (fun _ _ _ _ _ q => plan_cap (q ▸ st) p.2) (obX_req ob)
    have oy := c.obeyW k.blks i cl st ev ac k.srt vd ob
    have ob' := And.intro (DeliverySim.run_cons ev ▸ oy.2) (agrees_cons ev fo.agr vd)
    have ai' := PostAnswers.ai_step d.ok c.inv (Age.run_noV d.ok d.lay.2.2 (hGap_pub ..) c.law.toSound ra) gi.nd ai st (PostAnswers.actd_tape p.1) (PostAnswers.calm_out c.sim.p st gi p.1 b.1)
    have mo : PostAnswers.More u (CoreLeakView.run g u.ev.reverse) w m := ⟨ai'.ap, fun _ _ _ _ _ _ t => PostAnswers.ci_out c.inv c.sim c.uq ci t⟩
    have po := PostAnswers.post_all ⟨d, ⟨_, ra⟩, rfl, c.sim, c.uq, st, p, ob', mo⟩
    have sn : ∀ {Q : World (cD lt P two Kc) → Move (cD lt P two Kc) → World (cD lt P two Kc) → Prop}, Q u m w →
        (∀ a' m' b u' v', a.reverse = a' ++ m' :: b → run EE (World.start _) a' = some u' → step EE u' m' = some v' → Q u' m' v') →
        ∀ a' m' b u' v', a.reverse ++ [m] = a' ++ m' :: b → run EE (World.start _) a' = some u' → step EE u' m' = some v' → Q u' m' v' := fun x y a' m' b u' v' q ra' st' => by
      rcases List.eq_nil_or_concat b with rfl | ⟨b, z, rfl⟩
      · obtain ⟨rfl, q'⟩ := List.append_inj' q rfl
        cases q'; cases (show run EE _ _ = _ from ra).symm.trans ra'; cases st.symm.trans st'; exact x
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
        exact y a' m' b u' v' (List.append_inj' q rfl).1 ra' st'
    refine ⟨⟨sn (Q := fun u m v => PostAnswers.Obey g u _ v _ m ∧ CoreLeakView.agrees g v.ev.reverse = true) ob' o.1, sn (Q := fun u m v => PostAnswers.More u _ v m) mo o.2⟩,
      k.stepB c st ev oy.1 po p.2, ai', ?_⟩
    have kr := (k.stepB c st ev oy.1 po p.2).refs
    obtain ⟨_, _, _, _, _, K, x, _⟩ := po; refine ⟨PostAnswers.ci_step c.sim.p rfl ci st ob'.2 x, ?_⟩
    rw [DeliverySim.run_cons ev] at K x ⊢; exact c.more_step k.blks i cl st ev ac rfl k.srt ob x K.len.2.2 kr
theorem wildD_run {ms mde} (r : run EE (World.start _) ms = some w) (f : fair mde w = true) (p : inWildD g w.ev.reverse = true) :
    PostAnswers.Obeys EE g ms ∧ PostAnswers.Mores EE g ms ∧ PostAnswers.FolD accts roles g w := by
  simp only [inWildD, Bool.and_eq_true, List.reverse_reverse] at p
  have o := (ranX d dl r ⟨p.1.1, fair_any f⟩ ⟨p.1.2, p.2⟩).1; exact ⟨o.1, o.2, PostAnswers.sim_runD d r p.1.1 f o.1 o.2⟩
/-- step form: the verdict on any next move within the caps, from tests on its request alone -/
theorem verdict_wildD {ms m e} (r : run EE (World.start _) ms = some w) (f : fair .any w = true) (p : inWildD g w.ev.reverse = true)
    (h : step EE w m = some v) (ev : v.ev = e :: w.ev) (cap : ∀ p d tip q tape, m = .plan p d tip q tape → q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32)
    (ac : PostAnswers.actD (CoreLeakView.run g w.ev.reverse) (asked e) = true) (ob : obW g w.ev (CoreLeakView.run g w.ev.reverse) (asked e) = true) : Vd g (CoreLeakView.run g w.ev.reverse) e := by
  simp only [inWildD, Bool.and_eq_true, List.reverse_reverse] at p
  obtain ⟨o, k, _, _, i⟩ := ranX d dl r ⟨p.1.1, f⟩ ⟨p.1.2, p.2⟩
  have fo := PostAnswers.sim_runD d r p.1.1 f o.1 o.2
  have c : Cw .. := ⟨d, dl, run_inv r, fo.sim, uqU fo.sim.p d ⟨_, r⟩ (PostAnswers.actd_tape p.1.1), PostAnswers.actd_tape p.1.1, dl.young f, k.xp, PostAnswers.gi_of r p.1.1, k.gv⟩
  by_cases q : asked e = e
  · exact c.verdict k.blks i (run_clean (knows_sym.duty (hGap_pub two Kc) (virtPub_empty d.lay.2.2) d.ok c.law.toSound) r fun _ _ => trivial) h ev (q ▸ ac) cap ob
  cases e <;> try exact absurd rfl q
  rename_i hon _; cases hon; · nofun
  obtain ⟨_, _, rfl⟩ := said_mine h ev
  obtain ⟨_, _, _, _, t⟩ := head_block h; rw [ev] at t; cases t
  obtain ⟨_, t, z⟩ := c.v_mine i.blk (c.inj i.blk i.apt i.tw) i.idx (fun u mu => List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 ob).1 u mu)) h
  cases ev.symm.trans t; exact z
omit dl in
/-- Runs with deliveries follow the ledger, on the wide class. -/
theorem fol_wildD (da : ∀ lt, StrictTotal lt → Dials g lt P two Kc) {mde} (p : KP P two Kc accts roles) (h : p.good mde (inWildD g) = true) :
    PostAnswers.Obeys (symEnv accts roles p.lt) g p.ms ∧ PostAnswers.Mores (symEnv accts roles p.lt) g p.ms ∧ PostAnswers.FolD accts roles g p.w := by
  simp only [Play.good, Bool.and_eq_true] at h; exact wildD_run d (da _ p.ord) p.ok h.1.1.1 h.2
end LedgerRules.Criterion.DeliveryRuns
#print axioms LedgerRules.Criterion.DeliveryRuns.fol_wildD
#print axioms LedgerRules.Criterion.DeliveryRuns.verdict_wildD
