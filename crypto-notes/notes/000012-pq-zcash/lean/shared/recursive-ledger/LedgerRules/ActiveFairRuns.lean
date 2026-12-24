import LedgerRules.FairRunsFollow
import LedgerRules.ActiveSlotNames
import LedgerRules.PassiveSimInterface
import LedgerRules.PassiveSimFrame
import LedgerRules.PassiveSimShowMoves
import LedgerRules.PassiveSimAskJobSend
import LedgerRules.PassiveSimPackMoves
import LedgerRules.PassiveSimMining
import LedgerRules.PassiveSimRun
import LedgerRules.PassiveNamedPlans
import LedgerRules.PassiveWordWorld
import LedgerRules.PassiveUniqueness
import LedgerRules.PassivePlanMoves
import LedgerRules.PassiveJoinPlan
import LedgerRules.PassiveShowBags
import LedgerRules.SlotVerdictNames
import LedgerRules.SlotVerdictPlanMoves
import LedgerRules.SlotVerdictMining
import LedgerRules.SlotVerdictProveJob
import LedgerRules.SlotVerdictLiftMerge
import LedgerRules.SlotTallyVerdict
import LedgerRules.DeliveredNoteNamesLemmas
import LedgerRules.ActiveSimInterface
import LedgerRules.ActiveSimShowMoves
import LedgerRules.ActiveSimPackMoves
import LedgerRules.ActiveSimBlockStep
import LedgerRules.ActiveSimBlocks
import LedgerRules.ActiveSimInvariant
import LedgerRules.ActivePlansBeforeMove
import LedgerRules.ActiveBlockForms
import LedgerRules.ActiveNewBlockNames
import LedgerRules.ActiveObeysLedger
/-! Every fair run in inAct follows the ledger (Fol). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.ActiveSlot.MakerBlocks
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion LedgerRules.Criterion.CoalitionObjects
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim.QuadFileSlot
open LedgerRules.Priv.DeliverySim hiding Apart B0 BlkM BodyM Br BrP Cl Cv Dials Ext FM Fol GotM IM KeyM Lk NB NM NodeOk Obey Obeys Out PM Pk PlanM PlanN PlanO Post Pre Prv Ran SM SameP Show Sim SimK SimL SimN SimP Tw Uq WM Wk agree_last agrees_cons anc anc_at anc_eq anc_hgt anc_mono ar as_eq askD back blks block_ok br_of cD capD chg_at cl_filter cl_iff cls0 ents_new fair_any fm_made from_len got_nil got_nil0 has_plan hkW hon_made idx_add item_eq its_at its_len key_mono key_pk kn_inj lv named nb_of_mem nm_kn nm_of nm_x nodes_le once_agg out_at out_item out_made out_rcm owed_nb pk_eq planU plan_cap pm_flat pokU post_agg post_all post_ask post_credit post_job post_join post_mine post_nop post_pack post_plan post_press post_prove post_put post_reveal post_send post_serve post_show post_upd pre_apart pre_nil provable_cap prove_out realN ref_ok run_cons run_of same_iff sc_key set_get simK_frame simL_start simP_deliver sim_ind sim_of_post sim_run sim_start step_packs tally_gives_verdict tau_new tot_eq uq uqU uq_of v_job v_mine v_prove v_step verdict_next verdict_pub wire_pt wk_any wk_of wk_ofU x_small
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hx P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.QuadFileSlot.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
variable (accts roles g w) in
/-- what the proof keeps beside Sim -/
structure Kept : Prop where
  blks : Blks accts roles w (CoreLeakView.run g w.ev.reverse)
  refs : Refs w
  srt : Srt w
  xp : ∀ a ∈ (CoreLeakView.run g w.ev.reverse).aux, a.xp < 2 ^ 62
theorem kept_start : Kept accts roles g (World.start (cD lt P two Kc)) :=
  ⟨fun a n e => by cases a <;> cases e; exact ⟨nofun, nofun⟩, nofun, fun u k e => (by cases u <;> cases e), nofun⟩
theorem step_ev {E m} (h : step E w m = some v) : ∃ e, v.ev = e :: w.ev := by
  obtain ⟨es, _, a, _, l, _⟩ := run_ev (ms := [m]) (show run E w [m] = some v by simpa [run] using h)
  rcases es with _ | ⟨e, _ | _⟩ <;> first | exact ⟨_, a⟩ | cases l
theorem Kept.step (c : Cw accts roles g w (CoreLeakView.run g w.ev.reverse) τ G) (k : Kept accts roles g w) {m e} (h : step EE w m = some v) (ev : v.ev = e :: w.ev)
    (ob : ∀ b t ep vs fm hon, e = .block b t ep vs fm hon true → obN e = true) (po : QuadFileSlot.HostPresses.Post EE g w (CoreLeakView.run g w.ev.reverse) τ v) : Kept accts roles g v := by
  obtain ⟨τ', _, _, _, p, K, x, _⟩ := po
  rw [DeliverySim.QuadFileSlot.run_cons ev] at p K x
  have r := refs_step c.inv h c.sim.p p k.refs
  refine ⟨DeliverySim.QuadFileSlot.run_cons ev ▸ ?_, r, srt_step c.dl.ord c.inv h k.srt, fun y my => ?_⟩
  · have same : v.nodes = w.nodes → Blks accts roles v (CoreLeakView.lowerEv g (CoreLeakView.run g w.ev.reverse) e) := fun q a n t => by
      rw [Tab.node, ← (low_step _ e).2.1.eq_of_length (by rw [K.len.2.2, c.sim.k.len.2.2, q])]
      have L := k.blks a n (q ▸ t)
      exact ⟨fun f m => let ⟨z, u, o, y⟩ := L.1 f m; ⟨z, u, o, y.mono x⟩, fun z m => let ⟨f, u, y⟩ := L.2 z m; ⟨f, u, y.mono x⟩⟩
    rcases step_cases h with ⟨_, _, _, _, _, _, q, hb⟩ | ⟨q, _⟩
    · exact (block_forms c.inv q).elim same fun ⟨_, _, _, _, t, _⟩ =>
        (c.blks_add r (step_ok c.inv h).inv k.blks q hb ev (ob _ _ _ _ _ _ (List.head_eq_of_cons_eq (ev.symm.trans t))) x).elim same id
    · exact same q
  · rw [DeliverySim.QuadFileSlot.run_cons ev] at my
    refine ((low_step _ e).2.2 y my).elim (k.xp y) fun ⟨t, q⟩ => ?_
    have := c.ht t; have := Nat.div_le_self (CoreLeakView.ht (CoreLeakView.run g w.ev.reverse) t - 1) g.E
    omega
variable (d : DialOk g P) (dl : Dials g lt P two Kc)
include d dl
/-- induction over a run with any further invariant I, on any class B closed under prefixes -/
theorem ran {B : List Ev → Prop} (bk : ∀ e l, B (e :: l) → B l) {I : World (cD lt P two Kc) → Prop} (i0 : I (World.start _))
    (is : ∀ ms u m v e, run EE (World.start _) ms = some u → Cw accts roles g u (CoreLeakView.run g u.ev.reverse) (tauOf g u.ev) (ghost EE ms) → Kept accts roles g u → I u →
      CoreLeakView.agrees g u.ev.reverse = true → step EE u m = some v → v.ev = e :: u.ev → PostAnswers.actE (CoreLeakView.run g u.ev.reverse) e = true → fair .any v = true → B v.ev →
      (((∀ b t ep vs fm hon, e = .block b t ep vs fm hon true → obN e = true) ∧
        QuadFileSlot.HostPresses.Obey g u (CoreLeakView.run g u.ev.reverse) v (CoreLeakView.lowerEv g (CoreLeakView.run g u.ev.reverse) e) m) ∧ CoreLeakView.agrees g v.ev.reverse = true) ∧ (QuadFileSlot.HostPresses.Post EE g u (CoreLeakView.run g u.ev.reverse) (tauOf g u.ev) v → Kept accts roles g v → I v))
    {ms} (r : run EE (World.start _) ms = some w) (p : PostAnswers.actv g w.ev = true ∧ fair .any w = true) (b : B w.ev) : QuadFileSlot.HostPresses.Obeys EE g ms ∧ Kept accts roles g w ∧ I w := by
  rw [← ms.reverse_reverse] at r ⊢
  generalize ms.reverse = l at r ⊢
  induction l generalizing w with
  | nil => cases r; exact ⟨fun a _ _ _ _ e => (by cases a <;> cases e), kept_start, i0⟩
  | cons m a ih =>
    rw [List.reverse_cons] at r ⊢
    unfold run at r; rw [List.foldlM_append] at r
    obtain ⟨u, ra, st⟩ := bind_some r
    replace st : step EE u m = some w := by simpa using st
    have pu := QuadFileSlot.HostPresses.back (step_ok (run_inv ra) st).le p
    obtain ⟨e, ev⟩ := step_ev st
    obtain ⟨o, k, i⟩ := ih pu (bk e _ (ev ▸ b)) ra
    have fo := QuadFileSlot.HostPresses.sim_run d ra pu.1 pu.2 o
    have c : Cw .. := ⟨d, dl, run_inv ra, fo.sim, uqU fo.sim.p d ⟨_, ra⟩ (PostAnswers.act_tape pu.1), PostAnswers.act_tape pu.1, dl.young pu.2, k.xp, QuadFileSlot.HostPresses.act_nil fo.sim.p rfl pu.1⟩
    have ac := QuadFileSlot.HostPresses.act_head rfl ev p.1
    obtain ⟨⟨⟨ob, oy⟩, ag⟩, nx⟩ := is _ u m w e ra c k i fo.agr st ev ac p.2 b
    have ob' := And.intro (DeliverySim.QuadFileSlot.run_cons ev ▸ oy) ag
    have po := QuadFileSlot.HostPresses.post_all ⟨d, ⟨_, ra⟩, rfl, c.sim, c.uq, st, ⟨PostAnswers.actv_d g p.1, p.2⟩, ob', QuadFileSlot.HostPresses.more_nil c.sim.p rfl st p.1⟩
    refine ⟨fun a' m' b u' v' q ra' st' => ?_, k.step c st ev ob po, nx po (k.step c st ev ob po)⟩
    rcases List.eq_nil_or_concat b with rfl | ⟨b, z, rfl⟩
    · obtain ⟨rfl, q'⟩ := List.append_inj' q rfl
      cases q'; cases (show run EE _ _ = _ from ra).symm.trans ra'; cases st.symm.trans st'; exact ob'
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at q
      exact o a' m' b u' v' (List.append_inj' q rfl).1 ra' st'
theorem obeys_run {ms mde} (r : run EE (World.start _) ms = some w) (f : fair mde w = true) (p : inAct g w.ev.reverse = true) : QuadFileSlot.HostPresses.Obeys EE g ms := by
  simp only [inAct, Bool.and_eq_true, List.reverse_reverse] at p
  exact (ran d dl (B := fun x => obv g x = true ∧ CoreLeakView.agrees g x.reverse = true) (I := fun _ => True)
    (fun e _ h => ⟨obv_back (y := [e]) h.1, agrees_back (y := [e]) h.2⟩) trivial
    (fun _ _ _ _ _ _ c k _ _ st ev ac _ b => have ob := (Bool.and_eq_true_iff.1 (ev ▸ b.1 :)).1
      ⟨⟨⟨fun _ _ _ _ _ _ q => by subst q; exact (Bool.and_eq_true_iff.1 ob).2, c.obey k.blks k.srt st ev ac ob⟩, b.2⟩, fun _ _ => trivial⟩) r ⟨p.1.1, fair_any f⟩ ⟨p.1.2, p.2⟩).1
theorem fol_run {ms mde} (r : run EE (World.start _) ms = some w) (f : fair mde w = true) (p : inAct g w.ev.reverse = true) : QuadFileSlot.HostPresses.Fol accts roles g w :=
  QuadFileSlot.HostPresses.sim_run d r (by simp only [inAct, Bool.and_eq_true, List.reverse_reverse] at p; exact p.1.1) f (obeys_run d dl r f p)
omit dl
variable (da : ∀ lt, StrictTotal lt → Dials g lt P two Kc) {mde} (p : KP P two Kc accts roles) (h : p.good mde (inAct g) = true)
include da h
/-- Active runs follow the ledger. -/
theorem obeys_act : QuadFileSlot.HostPresses.Obeys (symEnv accts roles p.lt) g p.ms := by
  simp only [Play.good, Bool.and_eq_true] at h; exact obeys_run d (da _ p.ord) p.ok h.1.1.1 h.2
theorem fol_act : QuadFileSlot.HostPresses.Fol accts roles g p.w := by
  simp only [Play.good, Bool.and_eq_true] at h; exact fol_run d (da _ p.ord) p.ok h.1.1.1 h.2
end LedgerRules.Criterion.ActiveSlot.MakerBlocks
