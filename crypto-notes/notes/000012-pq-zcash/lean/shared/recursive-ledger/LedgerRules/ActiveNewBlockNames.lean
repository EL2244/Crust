import LedgerRules.BlockNoteNames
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
/-! A new block: how the machine names its notes, and the forms that the ledger makes of them. -/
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
def Refs (w : World (cD lt P two Kc)) : Prop := ∀ y ∈ w.names, ∀ i, y.ref = some i → ∃ n, noteAt w i = some n ∧ Note.cm oo n = y.nid
namespace Cw
open LedgerRules.Criterion.CoalitionObjects.Cw
variable (c : Cw accts roles g w s τ G) (r : Refs v) (p : v.plans = w.plans ∧ v.got = w.got)
include c r p
theorem ext_cases {x} (k : nameOk (nmS EE v x) = true) : (∃ m, NM w s (CoreLeakView.ext s (nmS EE v x)) m ∧ m.cm oo = x.1) ∨
    (CoreLeakView.ext s (nmS EE v x)).id % 2 = 1 ∧ (CoreLeakView.ext s (nmS EE v x)).key = none ∧ (nmS EE v x).owner = none ∧
      (CoreLeakView.ext s (nmS EE v x)).id = 2 * (nmS EE v x).id + 1 ∧ (CoreLeakView.ext s (nmS EE v x)).v = (nmS EE v x).value := by
  unfold CoreLeakView.ext; split
  · rename_i i _ a _
    obtain ⟨y, m, e, q⟩ := nm_ref a; obtain ⟨n, u, t⟩ := r y m i q
    have u : noteAt w i = some n := by rw [← u]; unfold noteAt World.plan?; rw [p.1, p.2]
    exact .inl ⟨n, ⟨i, Prod.ext rfl (by rw [c.sim.p.ref, u]; rfl), u⟩, t.trans e⟩
  · rename_i a
    simp only [nameOk, Bool.or_eq_true, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at k
    obtain ⟨k1, k2⟩ := k.resolve_left fun ⟨⟨_, u⟩, _, t⟩ => a _ _ u t
    simp only [c.got.2, k2, List.find?_nil, Option.map_none, Option.filter_none]
    exact .inr ⟨Nat.mul_add_mod .., k1, k1, trivial, rfl⟩
theorem fx_host {G'} (iv : Inv EE v G') {f x b i y} (h : IFm EE w v f x) (pl : f.plan = none) (k : (f.ins ++ f.outs ++ f.chg).all nameOk = true)
    (nt : ∀ m ∈ x.mv.ins, Noted v (Note.cm oo m)) (ch : x.mv.chg = [y]) : FX accts roles w s (hostF s b f i) x := by
  obtain ⟨e1, e2, e3⟩ := h.2.2 pl
  simp only [e1, e2, e3, List.all_append, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map] at k
  have mem : ∀ t n, (∃ a ∈ (hostF s b f i).p.acts, a.spend = t ∧ a.n = n) ↔ (t = true ∧ ∃ m ∈ x.mv.ins, CoreLeakView.ext s (nm EE v m) = n) ∨
      t = false ∧ ∃ m ∈ x.mv.outs, CoreLeakView.ext s (nmS EE v m) = n := fun t n => by
    have : ∀ l : List (Bool × INote), (∃ a ∈ l.zipIdx, a.1.1 = t ∧ CoreLeakView.ext s a.1.2 = n) ↔ ∃ a ∈ l, a.1 = t ∧ CoreLeakView.ext s a.2 = n := fun l => by
      conv => rhs; rw [← List.zipIdx_map_fst 0 l]
      simp only [List.mem_map, exists_exists_and_eq_and]
    simp only [hostF, List.mem_map, exists_exists_and_eq_and, this, e1, e2]
    cases t <;> simp
  have tg : ∀ z ∈ x.made, nameOk (nmS EE v z) = true → (CoreLeakView.ext s (nmS EE v z)).id % 2 = 1 ∨
      ∃ k m, NM w s k m ∧ k.id = (CoreLeakView.ext s (nmS EE v z)).id ∧ m.cm oo ∈ x.made.map (·.1) := fun z m o =>
    (c.ext_cases r p o).symm.imp (·.1) fun ⟨n, a, q⟩ => ⟨_, n, a, rfl, q ▸ List.mem_map_of_mem m⟩
  refine ⟨fun j m => ?_, fun a m q => ?_, fun m q => ?_⟩
  · rw [tags_eq] at m
    rcases List.mem_cons.1 m with m | m
    · cases m; simp only [hostF, e3, ch]; exact tg y (List.mem_append_right _ (ch ▸ .head _)) (k.2 y (ch ▸ .head _))
    · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m
      cases q : a.spend <;> simp [nm0, nm1, q] at m
      obtain ⟨_, z, u, t⟩ := ((mem _ _).1 ⟨a, ma, q, rfl⟩).resolve_left nofun
      rw [m, ← t]; exact tg z (List.mem_append_left _ u) (k.1.2 z u)
  · obtain ⟨_, z, u, t⟩ := ((mem _ _).1 ⟨a, m, q, rfl⟩).resolve_right nofun
    rw [← t]; exact (c.ext_cases r p (k.1.1 z u)).symm.imp (·.2.1) fun ⟨n, a, q⟩ => ⟨z, u, Key.cm_inj q ▸ a⟩
  · refine (c.ext_cases r p (k.1.1 m q)).symm.imp (fun z => ?_) fun ⟨n, a, t⟩ => ?_
    · obtain ⟨y, my, n, a, b, o⟩ := nm_owner (E := EE) (x := sv m) (nt m q)
      cases Key.cm_inj (((iv.name y my).nid n b).trans a); exact o.symm.trans z.2.2.1
    · obtain ⟨y, my, u, t'⟩ := (mem _ _).2 (.inl ⟨rfl, m, q, rfl⟩)
      exact ⟨y, my, u, t' ▸ Key.cm_inj t ▸ a⟩
omit p in
/-- the forms of a new block -/
theorem blks_add {G' tip b tab held vs hon} (iv : Inv EE v G') (L : Blks accts roles w s) (e : addBlock EE w tip b tab held vs hon = v)
    (hb : hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack))) {ev} (q : v.ev = ev :: w.ev) (ob : obN ev = true)
    (x : DeliverySim.QuadFileSlot.Ext w s τ v (CoreLeakView.lowerEv g s ev) τ') : v.nodes = w.nodes ∨ Blks accts roles v (CoreLeakView.lowerEv g s ev) := by
  refine (block_forms c.inv e).imp_right fun ⟨n, ep, fm, a1, a2, p, hd, f1, f2⟩ => ?_
  cases q.symm.trans a2
  obtain ⟨_, _, _, lo⟩ := low_node (g := g) (s := s) w.nodes.length tip ep vs fm hon
  have mn : n ∈ v.nodes := a1 ▸ List.mem_append_right _ (.head _)
  have hon : ∀ {r y z} e, z ∈ fresh n → Cl w r y → y.id = some z.head.txid → FX accts roles w s (CoreLeakView.formOf s r e z.head.fee) z := fun e m cl t =>
    c.fx_plan cl (plan_mv c.d c.dl iv mn (List.mem_filter.1 m).1 (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t) e
  generalize hf : fsOf .. = fs at lo
  have key : (∀ f ∈ fs, ∃ z ∈ fresh n, FX accts roles w s f z) ∧ ∀ z ∈ fresh n, ∃ f ∈ fs, FX accts roles w s f z := by
    subst hf; unfold fsOf; split <;> rename_i pu
    · obtain ⟨h1, pu⟩ := Bool.and_eq_true_iff.1 pu; obtain ⟨ks, mk, bp⟩ := hb h1
      have A := PostAnswers.all2_and (Q := fun u => (s.t.pack u).1.own = []) (all2_mapM mk) (by simpa using pu)
      have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (c.sim.k.yes _ _ e.1 e.2).2.1.2.2.2.2
      replace pm := pm.perm bp.symm.flatten
      have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (c.sim.k.yes _ _ e.1 e.2).2.1.1)
      have one : ∀ {y t z}, FM w s y t → z ∈ fresh n → z.head = (cD lt P two Kc).head t.1 → FX accts roles w s y.1 z := fun ⟨r, u, _, cl, _, f, k, _⟩ m t => by
        rw [f, ← k.hd.2.1]; have := hon (r := r) (Form.e (Prod.fst ‹_›)) m cl (by rw [t, (c.sim.p.yes r u cl.1).id, ite_eq_left cl.2, ← k.hd.1]; rfl)
        rw [t] at this; exact this
      rw [fs]
      refine ⟨List.forall_mem_map.2 fun y m => ?_, fun z m => ?_⟩
      · obtain ⟨t, mt, f⟩ := pm.l y m
        obtain ⟨z, mz, u⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem (f := (cD lt P two Kc).head) (List.mem_map_of_mem (f := Prod.fst) mt))
        exact ⟨z, mz, one f mz u⟩
      · obtain ⟨_, m1, u⟩ := List.mem_map.1 (hd ▸ List.mem_map_of_mem m); obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m1
        obtain ⟨y, my, f⟩ := pm.r t mt
        exact ⟨_, List.mem_map_of_mem my, one f m u.symm⟩
    · have one : ∀ {f z} i, f ∈ fm → z ∈ fresh n → IFm EE w v f z → FX accts roles w s (formI s w.nodes.length (f, i)) z := fun i mf m h => by
        unfold formI; split <;> rename_i pl
        · obtain ⟨y, a, t⟩ := planOf_some (h.1.symm.trans pl); exact h.2.1 ▸ hon _ m ⟨a, c.inv.closed a t⟩ t
        · obtain ⟨z, _, _, t, _⟩ := Safe.linked (N := slot c.dl c.d) (cx c.d _) (List.Subset.refl _) iv n mn _ (List.mem_filter.1 m).1
          exact c.fx_host r p iv h pl (List.all_eq_true.1 ob _ mf) (f2 _ m).2.2 (by rw [t]; rfl)
      refine ⟨List.forall_mem_map.2 fun y m => ?_, fun z m => ?_⟩
      · have mf := List.fst_mem_of_mem_zipIdx m; exact let ⟨z, mz, h⟩ := f1 _ mf; ⟨z, mz, one _ mf mz h⟩
      · obtain ⟨f, mf, h⟩ := (f2 z m).2.1; obtain ⟨i, t⟩ := List.mem_iff_getElem?.1 mf
        exact ⟨_, List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (show fm[(f, i).2]? = some (f, i).1 from t)), one i mf m h⟩
  intro a k t
  rw [a1] at t; rw [Tab.node, lo, DeliverySim.get_snoc, c.sim.k.len.2.2]
  rcases LedgerRules.get_snoc t with t | ⟨rfl, rfl⟩
  · rw [ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 t).1)]
    exact ⟨fun f m => let ⟨z, u, o, y⟩ := (L a k t).1 f m; ⟨z, u, o, y.mono x⟩, fun z m => let ⟨f, u, y⟩ := (L a k t).2 z m; ⟨f, u, y.mono x⟩⟩
  · rw [ite_eq_left rfl]
    exact ⟨fun f m => let ⟨z, u, y⟩ := key.1 f m; ⟨z, u, (f2 z u).1, y.mono x⟩, fun z m => let ⟨f, u, y⟩ := key.2 z m; ⟨f, u, y.mono x⟩⟩
end Cw
end LedgerRules.Criterion.ActiveSlot.MakerBlocks
