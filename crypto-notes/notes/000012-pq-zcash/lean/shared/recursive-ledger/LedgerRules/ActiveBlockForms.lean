import LedgerRules.BlockForms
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
import LedgerRules.SlotVerdictProveJob
import LedgerRules.DeliveredNoteNamesLemmas
import LedgerRules.ActiveSimInterface
import LedgerRules.ActiveSimShowMoves
import LedgerRules.ActiveSimPackMoves
import LedgerRules.ActiveSimBlockStep
import LedgerRules.ActiveSimBlocks
import LedgerRules.ActiveSimInvariant
import LedgerRules.ActivePlansBeforeMove
/-! Blocks of any maker: the ledger's forms against the machine's transactions; birth, spending and Prove. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.ActiveSlot.MakerBlocks
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion LedgerRules.Criterion.CoalitionObjects
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim.QuadFileSlot
open LedgerRules.Priv.DeliverySim hiding Apart B0 BlkM BodyM Br BrP Cl Cv Dials Ext FM Fol GotM IM KeyM Lk NB NM NodeOk Obey Obeys Out PM PlanM PlanN PlanO Post Pre Prv SM SameP Show Sim SimK SimL SimN SimP Tw Uq WM Wk agree_last anc anc_at anc_eq anc_hgt anc_mono ar as_eq askD back blks block_ok br_of cD capD chg_at cl_filter cl_iff cls0 ents_new fair_any fm_made from_len got_nil got_nil0 has_plan hkW hon_made idx_add item_eq its_at its_len key_mono key_pk kn_inj named nb_of_mem nm_kn nm_of nm_x nodes_le out_at out_item out_made out_rcm owed_nb pk_eq planU pm_flat pokU post_agg post_all post_ask post_credit post_job post_join post_mine post_nop post_pack post_plan post_press post_prove post_put post_reveal post_send post_serve post_show post_upd pre_apart pre_nil provable_cap prove_out realN ref_ok run_cons run_of same_iff sc_key set_get simK_frame simP_deliver sim_ind sim_of_post sim_run sim_start tau_new tot_eq uq uqU uq_of v_job v_prove wire_pt wk_any wk_of wk_ofU x_small
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hx P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.QuadFileSlot.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
variable (accts roles w s) in
/-- form f names what transaction x makes and spends, as far as honest names go -/
structure FX (f : Form) (x : Exec (cD lt P two Kc)) : Prop where
  tag : ∀ i, .cm i ∈ tags f → i % 2 = 1 ∨ ∃ k m, NM w s k m ∧ k.id = i ∧ m.cm oo ∈ x.made.map (·.1)
  sp : ∀ a ∈ f.p.acts, a.spend = true → a.n.key = none ∨ ∃ m ∈ x.mv.ins, NM w s a.n m
  ins : ∀ m ∈ x.mv.ins, acctOf (cD lt P two Kc) EE (Note.pk m) = none ∨ ∃ a ∈ f.p.acts, a.spend = true ∧ NM w s a.n m
theorem FX.mono (x : DeliverySim.QuadFileSlot.Ext w s τ v s' τ') {f y} (h : FX accts roles w s f y) : FX accts roles v s' f y :=
  ⟨fun i m => (h.tag i m).imp_right fun ⟨k, n, a, b⟩ => ⟨k, n, x.nm _ _ a, b⟩, fun a m q => (h.sp a m q).imp_right fun ⟨n, a, b⟩ => ⟨n, a, x.nm _ _ b⟩,
    fun n m => (h.ins n m).imp_right fun ⟨a, b, d, e⟩ => ⟨a, b, d, x.nm _ _ e⟩⟩
variable (accts roles w s) in
def Blks : Prop := ∀ a n, w.nodes[a]? = some n → (∀ f ∈ (s.t.node a).fs, ∃ x ∈ fresh n, x.epoch = (s.t.node a).ep ∧ FX accts roles w s f x) ∧
  ∀ x ∈ fresh n, ∃ f ∈ (s.t.node a).fs, FX accts roles w s f x
abbrev slot (dl : Dials g lt P two Kc) (d : DialOk g P) : Safe.Slot oo P HH :=
  .plain (hGap_sound _ two d.ok Kc (Safe.ord_of dl.ord) (numInj_sym lt) dl.lag) (by rw [d.lay.2.2]; rfl)
/-- a mined transaction on the id of a plan spends and makes what the plan says -/
theorem plan_mv (d : DialOk g P) (dl : Dials g lt P two Kc) (i : Inv EE w G) {n x r y} (mn : n ∈ w.nodes) (mx : x ∈ n.exec) (hr : w.plan? r = some y)
    (t : y.id = some x.head.txid) : x.mv.ins = y.plan.q.acts true ∧ x.made.Perm ((madeAll _ y.plan x.head.fee).map sv) := by
  have c := cx (lt := lt) d (Safe.runB (slot dl d).sc EE w G ++ (wits w).flatMap (Safe.witC (slot dl d).sc))
  have L := Safe.linked c (List.Subset.refl _) i
  have k : Safe.clearC EE w G (slot dl d).sc ⊆ _ := fun _ q => List.mem_append_left ((wits w).flatMap (Safe.witC (slot dl d).sc))
    (show _ ∈ Safe.runB (slot dl d).sc EE w G by simp [Safe.runB, q])
  have pm := Safe.planMatch c k i L n mn x mx r y hr t
  refine ⟨?_, by rw [madeAll, List.map_append]; exact pm.2.1.append pm.2.2⟩
  obtain ⟨z, h, a, b, _⟩ := L n mn x mx
  obtain ⟨_, _, _, po⟩ := i.plan r y hr
  obtain ⟨cl, Dp, ss, p, t⟩ := po.of_id t
  obtain ⟨rfl, _, _, dv⟩ := Safe.signed c k (po.req cl) p
  have hd : y.plan.q.hd = z.b.toHd := c.dev_hd h dv (a ▸ t :)
  obtain ⟨_, _, _, ⟨rg, _⟩, _⟩ := Safe.plan_built c i hr cl
  rw [hd] at rg
  rw [b, Safe.mv_ins]; exact (rg ▸ (c.shown h dv hd).ins).symm
namespace Cw
open LedgerRules.Criterion.CoalitionObjects.Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem even {k m} (h : NM w s k m) : k.id % 2 = 0 := by
  obtain ⟨_, a, _⟩ := h; obtain ⟨_, e, _⟩ := PassiveNames.sc_mk c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok a) fun n =>
    let ⟨_, m, _⟩ := PassiveNames.sc_adv c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok a) n; absurd (c.got.2 ▸ m) List.not_mem_nil
  rw [e]; exact Nat.mul_mod_right ..
theorem cok {a : Nat} {n} (h : w.nodes[a]? = some n) (X) : ∃ D Z pl, X ⊆ D ∧
    Safe.COk box (slot c.dl c.d) (SigOk EE w) D (QuadFileSlot.ar n).leaves (QuadFileSlot.ar n).views Z ∧ n.exec = Z.map (Safe.ex oo P HH _ pl) := by
  obtain ⟨Z, pl, H, e, k⟩ := Safe.node_ok (N := slot c.dl c.d) (cx c.d _) (List.subset_append_left _ X) c.inv (List.mem_of_getElem? h)
  exact ⟨_, Z, pl, List.subset_append_right .., by rw [k.arch.2.1, k.arch.2.2]; exact H, e⟩
/-- the form of a plan names a transaction on the plan's id -/
theorem fx_plan {r y} (cl : Cl w r y) {x : Exec (cD lt P two Kc)} (h : x.mv.ins = y.plan.q.acts true ∧ x.made.Perm ((madeAll _ y.plan x.head.fee).map sv)) (e) :
    FX accts roles w s (CoreLeakView.formOf s r e x.head.fee) x := by
  obtain ⟨_, _, all, f, B, im, pm, _⟩ := c.built cl
  have nb := (c.uq.made r y e x.head.fee cl).1
  have mk : ∀ k ∈ AllowedLeakage.made (CoreLeakView.formOf s r e x.head.fee), ∃ k' m, NM w s k' m ∧ k'.id = k.id ∧ m.cm oo ∈ x.made.map (·.1) := fun k m =>
    let ⟨n, a, b⟩ := BG.l nb k m; ⟨k, n, b, rfl, List.mem_map_of_mem (f := (·.1)) (h.2.mem_iff.2 (List.mem_map_of_mem (f := sv) a))⟩
  rw [B.ok.acts c.d.ok] at h
  refine ⟨fun i m => .inr ?_, fun a m q => .inr ?_, fun n m => .inr ?_⟩
  · rw [tags_eq] at m
    rcases List.mem_cons.1 m with m | m
    · cases m; exact mk _ (List.mem_append_right _ (by simp [CoreLeakView.formOf, (c.sim.p.yes r y cl.1).hd.1]))
    · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m
      cases q : a.spend <;> simp [nm0, nm1, q] at m
      exact m ▸ mk _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨ma, by simp [q]⟩)))
  · obtain ⟨z, mz, u, nm, _⟩ := all2_l im a (pm.mem_iff.2 m)
    exact ⟨_, h.1 ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨mz, by simp [← u, q]⟩), nm⟩
  · obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (h.1 ▸ m); obtain ⟨mz, q⟩ := List.mem_filter.1 mz
    obtain ⟨a, ma, u, nm, _⟩ := all2_r im z mz
    exact ⟨a, pm.mem_iff.1 ma, u.trans (by simpa using q), nm⟩
variable (L : Blks accts roles w s)
include L
theorem chain {a : Nat} {n} (h : w.nodes[a]? = some n) : (∀ k ∈ s.t.chain a, ∀ f ∈ k.fs, ∃ x ∈ n.exec, x.epoch = k.ep ∧ FX accts roles w s f x) ∧
    ∀ x ∈ n.exec, ∃ k ∈ s.t.chain a, ∃ f ∈ k.fs, FX accts roles w s f x := by
  obtain ⟨ls, W⟩ := c.inv.node a n h
  rw [Tab.chain, (c.sim.k.node a n h).1]
  refine ⟨fun k m f q => ?_, fun x m => ?_⟩
  · obtain ⟨u, mu, rfl⟩ := List.mem_map.1 m
    obtain ⟨_, n', _, W', e, _⟩ := W.anc (List.mem_reverse.1 mu)
    obtain ⟨x, mx, z⟩ := (L u n' W'.node).1 f q
    exact ⟨x, e ▸ List.mem_append_left _ (List.mem_filter.1 mx).1, z⟩
  · obtain ⟨l, ml, m⟩ := W.mem_exec.1 m
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ml
    obtain ⟨u, n', W', mu⟩ := W.suffix (List.suffix_append p _)
    exact ⟨_, List.mem_map_of_mem (List.mem_reverse.2 mu), (L u n' W'.node).2 x (W'.tail.2.2.1 ▸ m)⟩
theorem born {a : Nat} {n k m} (h : w.nodes[a]? = some n) (q : NM w s k m) (b : s.t.born a k ≠ []) :
    (∃ l ∈ (QuadFileSlot.ar n).leaves, m.cm oo ∈ l) ∧ (s.t.born a k).headD 0 = (QuadFileSlot.ar n).born P (m.cm oo) := by
  obtain ⟨e, r, eb⟩ := List.exists_cons_of_ne_nil b
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 (show e ∈ s.t.born a k from eb ▸ .head _)
  obtain ⟨my, t⟩ := List.mem_filter.1 my; obtain ⟨f, mf, t⟩ := List.any_eq_true.1 t
  obtain ⟨x, mx, ep, F⟩ := (c.chain L h).1 y my f mf
  obtain ⟨_, _, u, i, mk⟩ := (F.tag _ (List.contains_iff_mem.1 t)).resolve_left (by have := c.even q; omega)
  cases (c.id_iff u q).1 i
  obtain ⟨D, Z, pl, _, H, ex⟩ := c.cok h []
  have C := cx (lt := lt) c.d D
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (ex ▸ mx)
  rw [(Safe.ex_reads C (H.body z mz).1).2, List.map_map] at mk
  obtain ⟨j, mj, ej⟩ := List.mem_map.1 mk
  have M := (H.body z mz).1.made C mj
  have l0 := List.getElem?_eq_getElem (H.high z mz)
  have in0 : ∃ l ∈ (QuadFileSlot.ar n).leaves, m.cm oo ∈ l := ⟨_, List.mem_of_getElem? l0, (H.leaf _ _ l0 _).2 ⟨z, mz, rfl, (show j.cm oo = _ from ej) ▸ M.2.2.2.1⟩⟩
  refine ⟨in0, ?_⟩
  have li := List.findIdx_lt_length.2 (show ∃ l ∈ (QuadFileSlot.ar n).leaves, l.contains (m.cm oo) = true by simpa using in0)
  obtain ⟨z', mz', et, lf⟩ := (H.leaf _ _ (List.getElem?_eq_getElem li) _).1 (List.contains_iff_mem.1 (List.findIdx_getElem (w := li)))
  obtain ⟨j', mj', ej'⟩ := (H.body z' mz').1.leaf C lf ⟨_, M.1, (show j.cm oo = _ from ej).symm⟩
  have M' := (H.body z' mz').1.made C mj'
  cases H.psi C mz mz' mj mj' (C.cm M.1 M'.1 ((show j.cm oo = _ from ej).trans ej'.symm)).2.1
  rw [eb, Arch.born, ← et, ← M'.2.1, M.2.1]; exact ep.symm
theorem dead {a : Nat} {n k m p} (h : w.nodes[a]? = some n) (q : NM w s k m) (e : k.key = some p) (z : CoreLeakView.spent s a k = true) :
    (QuadFileSlot.ar n).live oo P HH (mkA lt P p m) = false := by
  simp only [CoreLeakView.spent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z
  obtain ⟨y, my, f, mf, t, mt, ⟨t1, t2⟩, t3⟩ := z
  obtain ⟨x, mx, _, F⟩ := (c.chain L h).1 y my f mf
  obtain ⟨m', mm, u⟩ := (F.sp t mt t1).resolve_left (by rw [t2, e]; nofun)
  have s := (c.cls_iff u q).2.1 t3
  obtain ⟨D, Z, pl, oc, H, ex⟩ := c.cok h (Safe.openC oo (pak oo box (.seed p.1) p.2) m')
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (ex ▸ mx); obtain ⟨j, mj, rfl⟩ := List.mem_map.1 mm
  obtain ⟨o, mo, _, eo⟩ := H.spent_shows (cx c.d D) oc ((c.key_pk u (t2.trans e)).2.trans (c.pk_T ..).symm) mz mj (Safe.note_cm (List.mem_filter.1 mj).2).symm
  refine Bool.eq_false_iff.2 fun l => (c.node h).1.live.1 l o mo (eo.trans ?_)
  simp only [mkA, PK.mkk, s.1, s.2.1.1]
theorem free {a : Nat} {n k m p} (h : w.nodes[a]? = some n) (q : NM w s k m) (e : k.key = some p) (b : ∃ l ∈ (QuadFileSlot.ar n).leaves, m.cm oo ∈ l)
    (z : CoreLeakView.spent s a k = false) (j) : ∀ y ∈ ChainCircuits.shown (ChainCircuits.acts (QuadFileSlot.ar n).views), y.2 ≠ nfOf P (ChainCircuits.val oo) (mkA lt P p m) j := fun y my t => by
  obtain ⟨D, Z, pl, oc, H, ex⟩ := c.cok h (Safe.openC oo (pak oo box (.seed p.1) p.2) m ++ (slot c.dl c.d).nfC (mkA lt P p m) j)
  obtain ⟨l, ml, b⟩ := b
  obtain ⟨x, mx, i⟩ := H.noBurn (cx c.d D) (List.append_subset.1 oc).1 ((c.key_pk q e).2.trans (c.pk_T ..).symm) ml b (List.append_subset.1 oc).2 my t
  obtain ⟨y, my, f, mf, F⟩ := (c.chain L h).2 _ (ex ▸ List.mem_map_of_mem mx)
  obtain ⟨u, mu, sp, nm⟩ := (F.ins m i).resolve_left (by rw [(c.uq.key k m q).1, e]; nofun)
  cases (c.uq.nm _ _ _ _ nm q).2 rfl
  refine Bool.eq_false_iff.1 z ?_
  simp only [CoreLeakView.spent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨y, my, f, mf, u, mu, ⟨sp, rfl⟩, rfl⟩
variable {r x fee} {tip d a : Nat} {n} (h : Cl w r x) (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a)
include h t p
theorem proves (z : CoreLeakView.provable g s r fee tip a = 0) : ∃ k st,
    prove oo P HH (QuadFileSlot.ar n) (nkOf oo EE x.p) x.plan [] fee (n.chain.length - d) = some (k, st) ∧ ∀ tab ss,
      sigOk EE w ss (x.plan.au, x.plan.q.msg oo P) = true →
      ∃ tb, runSteps EE w none ss tab st = some tb ∧ (restrict tb (k.facts oo P)).isSome = true := by
  have hP := c.d.ok
  obtain ⟨na, ta, ec, l, lv⟩ := c.below t p
  obtain ⟨hf, hx, z⟩ := (c.provable_zero h.1 ta).1 z
  obtain ⟨X, ck, all, f, b, im, _, _, x1⟩ := c.built h
  rw [ec, List.length_drop, ← x1] at hx
  have A := (c.node t).1
  have sp : ∀ y ∈ all, y.1.sp = true → ∃ u k, NM w s u y.1.nt ∧ u.key = some k ∧ y.key oo P x.plan.au = mkA lt P k y.1.nt ∧
      CoreLeakView.spent s tip u = false ∧ s.t.born a u ≠ [] := fun y m q => by
    obtain ⟨u, mu, e, nm, k⟩ := all2_r im y m
    rw [q] at e; rw [e] at k
    obtain ⟨k, k1, k2⟩ := k
    exact ⟨u.n, k, nm, k1, k2, z u mu e⟩
  have up : ∀ {u m}, NM w s u m → s.t.born a u ≠ [] → ∃ l ∈ (QuadFileSlot.ar n).leaves, m.cm oo ∈ l := fun nm bn =>
    let ⟨y, my, q⟩ := (c.born L ta nm bn).1; ⟨y, List.mem_of_mem_take (lv ▸ my), q⟩
  have ln := (c.sim.k.node tip n t).2.1.len
  obtain ⟨an, e⟩ : ∃ an, (QuadFileSlot.ar n).ancs[n.chain.length - d]? = some an := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have sm := (A.small hP (A.spec.anc.le e)).2
  obtain ⟨ws, hw, hR⟩ := A.wits (Au := box) (sig := []) (fee := fee) hP c.law b.ok e
    (fun y m q => by obtain ⟨u, _, nm, _, _, _, bn⟩ := sp y m q; rw [lv]; exact (c.born L ta nm bn).1)
    (fun y m q j lj => by obtain ⟨u, k, nm, k1, k2, sn, bn⟩ := sp y m q; rw [k2]; exact fun z => c.free L t nm k1 (up nm bn) sn _ _ z rfl)
    (fun k ex q => capQuad_of _ c.dl.quadOk.2 (hGap_cap two (by rw [psOf_length, q]; have := chunk_le P all k; omega) (c.x_cap t (Nat.sub_le ..))) fun _ _ _ _ _ => ⟨nofun, nofun⟩)
    hx
    (b.fee.2.1 ▸ hf) (box_sig ..) (fun v m => Nat.le_trans (LedgerRules.PassiveSlot.arch_wide hP _ v m) (hQuad_start c.dl.quadOk.1).2.2.2)
  have en := (A.spec.anc.opn _ an e).1
  rw [← en] at hR
  refine ⟨_, _, ?_, fun tab ss sg => let k := b.ok.version hP hw _ fee EE w tab an.n hR sg; ⟨_, k.1, k.2.1⟩⟩
  refine Option.bind_eq_some_iff.2 ⟨an, e, (proveWith_eq ..).trans (Option.map_eq_some_iff.2 ⟨ws, Option.filter_eq_some_iff.2 ⟨hw, ?_⟩, rfl⟩)⟩
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true ?_, b.ok.live hw fun y m q => ?_⟩,
    (vOk_iff _ _ _ box).2 fun k y m => (hR k y m).1⟩
  · exact Nat.lt_of_le_of_lt (b.fee.2.1 ▸ hf) (UInt64.toNat_lt_size _)
  · obtain ⟨u, k, nm, k1, k2, sn, bn⟩ := sp y m q
    rw [k2]; exact A.live.2 fun z mz => c.free L t nm k1 (up nm bn) sn _ (z.1, z.2.1) (List.mem_flatMap.2 ⟨z, mz, .head _⟩)
theorem of_prove (bn : ∀ y ∈ (s.t.plan r).q.acts, y.spend = true → s.t.born a y.n ≠ []) {y} (e : prove oo P HH (QuadFileSlot.ar n) (nkOf oo EE x.p) x.plan [] fee (n.chain.length - d) = some y) :
    CoreLeakView.provable g s r fee tip a = 0 := by
  have hP := c.d.ok
  obtain ⟨na, ta, ec, l, lv⟩ := c.below t p
  obtain ⟨X, ck, all, f, b, im, pm, _, x1⟩ := c.built h
  obtain ⟨an, ws, ea, hw, ok, _⟩ := ChainCircuits.prove_inv (k := y.1) (st := y.2) _ _ _ e
  obtain ⟨lo, vo⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨len, inv⟩ := b.ok.wits_inv hw
  refine (c.provable_zero h.1 ta).2 (and_assoc.1 ⟨?_, fun u mu q => ?_⟩)
  · have pos := (b.ok.cells_pos hP).1
    have m := List.getElem?_eq_getElem (show x.plan.q.cells.length - 1 < ws.length by omega)
    have r := (vOk_iff _ _ _ box).1 vo _ _ m
    obtain ⟨cl, pv, ex, rows, hc, hp, _, _, _, _, q⟩ := inv _ _ m
    rw [q] at r
    have vk := (Safe.V_ok hP.on (Bool.and_eq_true_iff.1 (LedgerRules.ite_some r).1).2).2
    have := UInt64.le_iff_toNat_le.1 vk.fee.1
    have la : x.plan.q.cells.length - 1 + 1 = x.plan.q.cells.length := by omega
    simp only [Body.vpub, Plan.body, b.ok.lenAs, witOf, (b.ok.cell _ cl pv hc hp).fee, la, beq_self_eq_true, ite_true,
      Option.getD_some, b.fee.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (prove_fee _ _ _ e)] at this
    rw [ec, List.length_drop, ← x1, ← b.ok.win cl (List.mem_of_getElem? hc), ← ((c.node t).1.spec.anc.opn _ an ea).1]
    exact ⟨this, vk.win⟩
  · have bu := bn u (pm.mem_iff.1 mu) q
    obtain ⟨y, my, es, nm, k⟩ := all2_l im u mu
    rw [q] at es k
    obtain ⟨k, k1, k2⟩ := k
    obtain ⟨j, lj, mj⟩ := mem_chunk hP.C.1 my
    have m := List.getElem?_eq_getElem (show j < ws.length by rw [len, b.ok.len]; exact lj)
    obtain ⟨cl, pv, ex, rows, _, _, _, _, fd, _, q⟩ := inv _ _ m
    have lo := List.all_eq_true.1 (List.all_eq_true.1 lo _ (q ▸ List.mem_of_getElem? m)) _
      (List.mem_append_left _ (List.mem_map_of_mem mj))
    simp only [key_off (y := mkPos oo P x.plan.au y _) rfl, mkPos_sp, mkPos_key _ es.symm, ← es, k2, Bool.not_true, Bool.false_or] at lo
    exact ⟨Bool.eq_false_iff.2 fun z => (nomatch lo.symm.trans (c.dead L t nm k1 z)), bu⟩
theorem provable_iff (bn : ∀ y ∈ (s.t.plan r).q.acts, y.spend = true → s.t.born a y.n ≠ []) : CoreLeakView.provable g s r fee tip a = 0 ↔
    (prove oo P HH (arch oo P HH n.chain) (keyT x.p 2) x.plan [] fee (n.chain.length - d)).isSome :=
  ⟨fun z => let ⟨_, _, e, _⟩ := c.proves L h t p z; Option.isSome_iff_exists.2 ⟨_, e⟩,
    fun e => let ⟨_, e⟩ := Option.isSome_iff_exists.1 e; c.of_prove L h t p bn e⟩
end Cw
end LedgerRules.Criterion.ActiveSlot.MakerBlocks
