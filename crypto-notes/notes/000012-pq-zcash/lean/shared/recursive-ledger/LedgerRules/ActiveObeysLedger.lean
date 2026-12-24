import LedgerRules.ActiveRunsObey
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
/-! Active runs in the class inAct obey the design's ledger. -/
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
def Srt (w : World (cD lt P two Kc)) : Prop := ∀ u k, w.pack? u = some k → u ∉ w.taint → (ents k).Pairwise (leE P lt)
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
theorem step_cases {E m} (h : step E w m = some v) : (∃ tip b tab held vs hon, addBlock E w tip b tab held vs hon = v ∧
      (hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack)))) ∨
    v.nodes = w.nodes ∧ w.taint ⊆ v.taint ∧ (v.packs = w.packs ∨ ∃ z, v.packs = w.packs ++ [z] ∧ ∀ k, z = some k →
      k.plan.isSome = true ∨ w.packs.length ∈ v.taint ∨ ∃ l, k.pack = Doc.sortOn lt (kS (symOps lt) P) l) := by
  cases m with
  | plan | join =>
    steps h <;> cases h <;> refine .inr ?_ <;> try exact ⟨rfl, fun _ => id, .inl rfl⟩
    all_goals
      generalize hw : List.foldl _ _ _ = w1
      obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
      exact ⟨rfl, fun _ => id, .inl rfl⟩
  | prove =>
    simp only [step] at h
    obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h
    replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
    generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
    cases res with
    | none => cases h; exact .inr ⟨rfl, fun _ => id, .inr ⟨_, rfl, nofun⟩⟩
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h
      exact .inr ⟨rfl, fun _ => id, .inr ⟨_, rfl, fun _ e => by cases e; exact .inl rfl⟩⟩
  | agg _ _ op =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h
    refine .inr ⟨rfl, List.subset_append_right .., .inr ⟨_, rfl, fun k hr => .inr (.inr ?_)⟩⟩
    obtain ⟨_, _, hr⟩ := bind_some hr
    cases op <;> (obtain ⟨an, ha, hr⟩ := bind_some hr; obtain ⟨⟨k, sp⟩, gg, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
                  obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr; obtain ⟨⟨k0, sp'⟩, g2, e⟩ := Option.map_eq_some_iff.1 gg; cases e
                  exact ⟨_, rfl⟩)
  | serve =>
    replace h := bind_some h; obtain ⟨⟨_, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact .inr ⟨rfl, fun _ => id, .inr ⟨_, rfl, fun _ e => by cases q <;> cases e⟩⟩
  | offer => steps h; cases h; exact .inr ⟨rfl, List.subset_cons_self .., .inr ⟨_, rfl, fun _ _ => .inr (.inl (.head _))⟩⟩
  | mine =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact .inr ⟨rfl, fun _ => id, .inl rfl⟩
    · exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => ⟨_, ‹_›, List.mergeSort_perm ..⟩⟩
  | forge => steps h; cases h; exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
  | deliver =>
    obtain ⟨_, _, h⟩ := bind_some h; dsimp only at h; generalize e : w.nameChg _ = u at h; obtain ⟨_, rfl⟩ := e ▸ nameChg_eq w _
    cases h; exact .inr ⟨rfl, fun _ => id, .inl rfl⟩
  | _ => steps h <;> cases h <;> refine .inr ?_ <;> exact ⟨rfl, fun _ => id, .inl rfl⟩
theorem srt_step (o : StrictTotal lt) {m} (i : Inv EE w G) (h : step EE w m = some v) (a : Srt w) : Srt v := by
  have keep : w.taint ⊆ v.taint → v.packs = w.packs → Srt v := fun t p u k e n => a u k (by rw [← e]; unfold World.pack?; rw [p]) fun m => n (t m)
  rcases step_cases h with ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, t, p | ⟨z, p, q⟩⟩
  · rcases QuadFileSlot.HostPresses.block_ok i e with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, t, p, _⟩
    · exact keep (fun _ => id) rfl
    · exact keep (t ▸ fun _ => id) p
  · exact keep t p
  intro u k e n
  have e' := pack?_iff.1 e; rw [p] at e'
  rcases LedgerRules.get_snoc e' with e2 | ⟨rfl, e2⟩
  · exact a u k (pack?_iff.2 e2) fun m => n (t m)
  rcases q k e2.symm with r | r | ⟨l, r⟩
  · obtain ⟨r, t⟩ := Option.isSome_iff_exists.1 r
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, p, _⟩ := ((step_ok i h).inv.pack k (pack?_mem e)).made r t
    obtain ⟨z, p, q⟩ := Option.map_eq_some_iff.1 p
    obtain ⟨_, _, _, _, _, _, u, _⟩ := Key.prove_inv p
    rw [show ents k = _ from (congrArg Prod.fst q).symm.trans u]; exact List.pairwise_singleton ..
  · exact absurd r n
  · exact (show _ = ents k from r.symm) ▸ sort_leE o l
theorem refs_step {m e} (i : Inv EE w G) (h : step EE w m = some v) (p : SimP EE w s) (p' : SimP EE v (CoreLeakView.lowerEv g s e)) (a : Refs w) : Refs v := by
  obtain ⟨k, le⟩ := run_ok (ms := [m]) i (by simpa [run] using h)
  have ou : ∀ {u : World (cD lt P two Kc)} {G x b}, PlanOk EE u G x b → x.outs = b.x.outs := fun {_ _ x _} o => by
    cases c : x.closed
    · rw [o.opn c]
    · exact (o.same.2.2.2.2.1 c).trans ((List.map_congr_left fun z _ => Option.map_id').trans (List.map_id' _))
  have up : ∀ j n, noteAt w j = some n → noteAt v j = some n := fun j n t => by
    cases j with
    | got => exact pre_get k.le.got t
    | chg r f =>
      obtain ⟨x, q, t⟩ := Option.bind_eq_some_iff.1 t; obtain ⟨_, _, y⟩ := k.le.closed r x q (LedgerRules.ite_some t).1
      exact Option.bind_eq_some_iff.2 ⟨_, y, t⟩
    | out r j =>
      obtain ⟨x, q, t⟩ := Option.bind_eq_some_iff.1 t
      obtain ⟨y, q'⟩ := Option.ne_none_iff_exists'.1 fun z => p'.no r z (no_keep e r (p.yes r x q).st.1)
      obtain ⟨b, mb, e1, o⟩ := i.plan r x q; obtain ⟨b', mb', e2, o'⟩ := k.inv.plan r y q'
      have : b = b' := Classical.byContradiction fun n => by
          obtain ⟨j, l, rfl⟩ := List.getElem_of_mem (le.B.subset mb); obtain ⟨j', l', rfl⟩ := List.getElem_of_mem mb'
          have := List.pairwise_iff_getElem.1 k.inv.rise
          rcases Nat.lt_trichotomy j j' with c | rfl | c
          · have := (this _ _ l l' c).2; omega
          · exact n rfl
          · have := (this _ _ l' l c).2; omega
      exact Option.bind_eq_some_iff.2 ⟨y, q', by rw [ou o', ← this, ← ou o]; exact t⟩
  obtain ⟨xs, q, o, _⟩ := (step_grow i (fun pl f n m => by
    change n ∈ (Option.toList _).map _ at m; change ((Option.toList _).map _).head? = _
    generalize SReq.chg .. = o at m ⊢; cases o
    · cases m
    · cases List.mem_singleton.1 m; rfl) h).names
  unfold Refs; rw [q]
  refine nameS_ok (fun y x s t q ρ e => ?_) _ _ (fun x m => (o x m).ref) fun y m j e => let ⟨n, s, t⟩ := a y m j e; ⟨n, up _ _ s, t⟩
  cases z : y.ref with
  | none => exact q ▸ t ρ (by simpa [z] using e)
  | some => exact s ρ (by simpa [z] using e)
namespace Cw
open LedgerRules.Criterion.CoalitionObjects.Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem same_pack {a b ka kb} (p : BG (FM w s) a ka) (q : BG (FM w s) b kb) (sa : ka.Pairwise (leE P lt)) (sb : kb.Pairwise (leE P lt))
    (inj : ∀ y ∈ a, ∀ z ∈ a ++ b, CoreLeakView.same y.1 z.1 = true → CoreLeakView.ht s y.2 = CoreLeakView.ht s z.2 → y.2 = z.2) :
    CoreLeakView.samePack a b = (dPack ka == dPack kb) := by
  have len : ∀ {a ka}, BG (FM w s) a ka → a.length = ka.length := fun ⟨_, u, v⟩ => (DeliverySim.all2_len u).trans v.length_eq
  have cnt : ∀ {y e l k}, y ∈ a → FM w s y e → BG (FM w s) l k → l ⊆ a ++ b → l.countP (fun z => CoreLeakView.same y.1 z.1 && y.2 = z.2) = k.count e := fun {y e _ _} m f ⟨_, u, t⟩ o => by
    rw [List.count, List.countP_eq_length_filter, List.countP_eq_length_filter]
    obtain ⟨_, u, t⟩ := BG.filter (R := fun z e => FM w s z e ∧ z ∈ a ++ b) ⟨_, PostAnswers.all2_and u o, t⟩ fun z e' ⟨f', mz⟩ => show
        (CoreLeakView.same y.1 z.1 && decide (y.2 = z.2)) = (e' == e) by
      have i := inj _ m z mz
      rw [DeliverySim.QuadFileSlot.same_iff c.sim.p c.uq f f'] at i ⊢; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at i ⊢
      obtain ⟨_, _, _, _, _, _, _, p⟩ := f; obtain ⟨_, _, _, _, _, _, _, q⟩ := f'
      exact ⟨fun u => Prod.ext u.1 (Option.some.inj (q.symm.trans (u.2 ▸ p))), fun u => ⟨u ▸ rfl, i (u ▸ rfl)
        ((QuadFileSlot.HostPresses.anc_hgt c.sim.k p).symm.trans (u ▸ QuadFileSlot.HostPresses.anc_hgt c.sim.k q))⟩⟩
    exact (DeliverySim.all2_len u).trans t.length_eq
  rw [Bool.eq_iff_iff, beq_iff_eq, Laws.pack, CoreLeakView.samePack, len p, len q]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨fun ⟨l, k⟩ => List.Perm.eq_of_pairwise (fun x y _ _ u t => (Laws.ent x y).1 (Doc.cons.inj (dcmp_eq (a := kS (symOps lt) P x) (b := kS (symOps lt) P y) c.dl.ord ?_)).2) sa sb
    ((List.subperm_ext_iff.2 fun e m => ?_).perm_of_length_le (Nat.le_of_eq l.symm)), fun e => ⟨e ▸ rfl, fun y m => ?_⟩⟩
  · unfold leE at u t; rw [dcmp_swap c.dl.ord] at t
    generalize Doc.cmp lt (kS (symOps lt) P x) (kS (symOps lt) P y) = z at u t; revert u t; cases z <;> decide
  · obtain ⟨y, my, f⟩ := p.r e m; rw [← cnt my f p (List.subset_append_left ..), ← cnt my f q (List.subset_append_right ..)]; exact Nat.le_of_eq (k y my)
  · obtain ⟨_, _, f⟩ := p.l y m; rw [cnt m f p (List.subset_append_left ..), cnt m f q (List.subset_append_right ..), e]
theorem ob_agg (sr : Srt w) {a tip op args e} (h : step EE w (.agg a tip op args) = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actE s e = true)
    (ob : obE g s e = true) : DeliverySim.QuadFileSlot.Obey g w s v (CoreLeakView.lowerEv g s e) (.agg a tip op args) := by
  obtain ⟨c0, rfl⟩ : ∃ c, e = .agg w.packs.length a tip op args c := by
    obtain ⟨_, _, st⟩ := bind_some h; obtain ⟨_, _, st⟩ := bind_some st; cases st; exact ⟨_, (List.head_eq_of_cons_eq ev).symm⟩
  have ow : ∀ u ∈ args, (s.t.pack u).1.own = [] := by simpa [PostAnswers.actE] using ac
  have K := c.sim.k
  have nt : args.any w.taint.contains = false := by simpa using fun u m => (K.t.2 u).2 (ow u m)
  simp only [step, nt, Bool.false_eq_true, ite_false, List.nil_append] at h
  obtain ⟨n, t, st⟩ := bind_some h; obtain ⟨_, _, st⟩ := bind_some st
  generalize hr : (bind (List.mapM _ args) _ : Option (PackRec _)) = res at st
  cases st; cases ev
  intro z hz u mu k' hk
  obtain rfl : res = some z := by simpa [World.pack?, World.emit] using hz
  obtain ⟨no, lo⟩ := QuadFileSlot.HostPresses.low_agg (g := g) w.packs.length a tip op args true ow
  erw [lo, QuadFileSlot.HostPresses.ents_new K]
  obtain ⟨ks, mk, hr⟩ := bind_some hr
  obtain ⟨an, ha, k0, sp', gg, z1, z2, z3⟩ : ∃ an, (∀ d, op = .lift d → n.path[d]? = some an) ∧ ∃ k0 sp, agg (symOps lt) P (DeliverySim.QuadFileSlot.ar n) op (ks.map (·.pack)) = some (k0, sp) ∧
      z.pack = Doc.sortOn lt (kS (symOps lt) P) k0 ∧ z.oks = oksIn z.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧ z.rel = ((ks.find? fun x => dPack x.pack == dPack z.pack).map (·.rel)).getD w.t := by
    cases op <;> (obtain ⟨an, ha, hr⟩ := bind_some hr; obtain ⟨⟨k, sp⟩, gg, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
                  obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr; obtain ⟨⟨k0, sp'⟩, g2, e⟩ := Option.map_eq_some_iff.1 gg; cases e
                  exact ⟨an, fun d e => by cases e <;> exact ha, _, _, g2, rfl, rfl, rfl⟩)
  clear hr
  have B : All2 (fun u k => w.pack? u = some k ∧ (s.t.pack u).1.own = []) args ks := PostAnswers.all2_and (all2_mapM mk) ow
  have pm : ∀ {u k}, w.pack? u = some k ∧ (s.t.pack u).1.own = [] → BG (FM w s) (CoreLeakView.ents s u) k.pack := fun e => (K.yes _ _ e.1 e.2).2.1.2.2.2.2
  have fl : ∀ {l : List Nat} {ks}, All2 (fun u k => w.pack? u = some k ∧ (s.t.pack u).1.own = []) l ks → BG (FM w s) (l.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten :=
    fun A => BG.flat ⟨_, A, .refl _⟩ fun _ _ => pm
  have main : BG (FM w s) (aggL s tip op args) k0 ∧ ∀ y ∈ k0, ∃ k ∈ ks, ∃ y' ∈ (show Pack Term from k.pack), y'.1 = y.1 := by
    cases op with
    | merge =>
      simp only [agg] at gg; split at gg <;> cases gg
      exact ⟨fl B, fun y m => by obtain ⟨l, u, m⟩ := List.mem_flatten.1 m; obtain ⟨k, u', rfl⟩ := List.mem_map.1 u; exact ⟨k, u', y, m, rfl⟩⟩
    | cut =>
      cases B with
      | nil => cases gg
      | cons p B =>
        cases gg
        refine ⟨(pm p).filter fun y e f => congrArg not ?_, fun y m => ⟨_, .head _, y, (List.mem_filter.1 m).1, rfl⟩⟩
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact ⟨fun ⟨y', u, q⟩ => let ⟨e', u', f'⟩ := (fl B).l y' u; ⟨e', u', DeliverySim.QuadFileSlot.same_iff c.sim.p c.uq f f' ▸ q⟩,
          fun ⟨e', u', q⟩ => let ⟨y', u, f'⟩ := (fl B).r e' u'; ⟨y', u, (DeliverySim.QuadFileSlot.same_iff c.sim.p c.uq f f').trans q⟩⟩
    | lift d =>
      rcases B with _ | ⟨p, _ | _⟩ <;> try cases gg
      obtain ⟨y, e, gg⟩ := bind_some gg; obtain ⟨_, _, gg⟩ := bind_some gg; cases gg
      have N := K.node tip n t; have vl : (arch (symOps lt) P (hx P two Kc) n.chain).views.length = n.chain.length := N.2.1.len.2.1
      rw [vl] at e ⊢; have q := QuadFileSlot.HostPresses.anc_at K t (ha d rfl) e
      refine ⟨?_, fun y m => by obtain ⟨y', u, rfl⟩ := List.mem_map.1 m; exact ⟨_, .head _, y', u, rfl⟩⟩
      simp only [aggL, N.1, List.getD_eq_getElem?_getD, ha d rfl, Option.getD_some]
      exact (pm p).map fun _ _ ⟨r, x, st, c, i, f, pv, _⟩ => ⟨r, x, st, c, i, f, pv, q.2.2.2 ▸ q.1⟩
  refine c.same_pack (pm ⟨hk, ow u mu⟩) (main.1.perm (z1 ▸ (List.mergeSort_perm _ _).symm)) (sr u k' hk ((K.t.2 u).2 (ow u mu)))
    (z1 ▸ sort_leE c.dl.ord k0) fun y my x mx e1 e2 => ?_
  simpa [e1, e2] using List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ob u mu) y my) x mx
theorem obey (L : Blks accts roles w s) (sr : Srt w) {m e} (h : step EE w m = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actE s e = true)
    (ob : obE g s e = true) : QuadFileSlot.HostPresses.Obey g w s v (CoreLeakView.lowerEv g s e) m := by
  have blk : anc v (CoreLeakView.cls (CoreLeakView.lowerEv g s e) w.nodes.length) = anc v w.nodes.length ∨ v.nodes.length = w.nodes.length := by
    rcases step_cases h with ⟨_, _, _, _, _, _, q, _⟩ | ⟨q, _⟩
    · refine (block_forms c.inv q).symm.imp (fun ⟨_, _, _, _, t, _⟩ => ?_) (congrArg _)
      cases ev.symm.trans t; rw [beq_iff_eq.1 (Bool.and_eq_true_iff.1 ob).1]
    · exact .inr (congrArg _ q)
  cases m with
  | mine | forge => exact blk
  | agg => exact c.ob_agg sr h ev ac ob
  | job r tip fee d ro =>
    intro n a x t p cl
    simp only [step, t, p, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at h
    obtain rfl : e = .job r tip fee a ro := by subst h; exact (List.head_eq_of_cons_eq ev).symm
    exact c.provable_iff L cl t p fun y m q => by simpa [q] using List.all_eq_true.1 ob y m
  | ask a i =>
    intro n m t q k
    simp only [step, t, q, Option.filter_some, k, ite_true, Option.bind_eq_bind, Option.bind_some, pure] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h; cases ev
    exact (c.born L t ⟨i, Prod.ext rfl (by rw [c.sim.p.ref, q]; rfl), q⟩ (bne_iff_ne.1 ob)).2
  | _ => trivial
theorem ht (t) : CoreLeakView.ht s t < 2 ^ 62 := by
  cases e : w.nodes[t]? with
  | none => rw [CoreLeakView.ht, Tab.node, List.getElem?_eq_none (c.sim.k.len.2.2 ▸ List.getElem?_eq_none_iff.1 e)]; decide
  | some n =>
    have := (c.node e).2.2; have := Nat.pow_le_pow_right (n := 2) (by decide) c.d.ok.d.2
    omega
end Cw
end LedgerRules.Criterion.ActiveSlot.MakerBlocks
