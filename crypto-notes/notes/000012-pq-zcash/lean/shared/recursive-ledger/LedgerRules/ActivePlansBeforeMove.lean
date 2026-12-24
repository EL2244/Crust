import LedgerRules.ActiveNamesPlans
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
/-! Names and plans before a move of an active run. -/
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
variable (accts roles g w s) in
structure Cw (τ : List Nat) (G : Ghost (cD lt P two Kc)) : Prop where
  d : DialOk g P
  dl : Dials g lt P two Kc
  inv : Inv EE w G
  sim : QuadFileSlot.HostPresses.Sim EE g w s τ
  uq : Uq EE w s
  tape : ∀ e ∈ w.ev, e.tape = 0
  ep : ∀ n ∈ w.nodes, nextEpoch (cD lt P two Kc) n + 1 < (cD lt P two Kc).maxEpoch
  xp : ∀ a ∈ s.aux, a.xp < 2 ^ 62
  got : w.got = [] ∧ s.t.got = []
namespace Cw
open LedgerRules.Criterion.CoalitionObjects.Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem x_eq : g.x = P.x := by funext n; simp only [CoreLeakView.Dial.x, Par.x, c.dl.ep.1, c.dl.ep.2.1]
def law : Law oo P HH :=
  hQuad_law oo c.d.ok c.dl.lag Dm.d Dm.m Kc ⟨c.dl.ord.1, c.dl.ord.2.1, fun a b n => (c.dl.ord.2.2 a b).resolve_left n⟩ (numInj_sym lt) (split_plain _ _)
    (hQuad_start c.dl.quadOk.1).2.1 (hQuad_start c.dl.quadOk.1).2.2.1
theorem node {a n} (h : w.nodes[a]? = some n) : ArchOk oo P HH (QuadFileSlot.ar n) ∧ Chain oo P HH n.chain n.st ∧ CoreLeakView.ht s a = n.chain.length ∧
    n.chain.length + 1 < 2 ^ P.dH := by
  obtain ⟨ls, k⟩ := c.inv.node a n h
  have q := c.sim.k.node a n h
  refine ⟨archOk c.d.ok c.law.toSound _, ?_, by rw [CoreLeakView.ht, q.1, q.2.1.len.2.2]; rfl, ?_⟩
  · clear h q
    induction k with
    | nil => exact .nil
    | cons _ _ _ ap _ _ _ _ _ _ ih =>
      obtain ⟨_, e, u⟩ := Option.map_eq_some_iff.1 ap
      cases u; exact .cons ih (Key.ok_of e)
  · have e : n.chain.length / P.E + 1 < min _ (2 ^ (P.dH - P.lgE) - 2) := c.ep n (List.mem_of_getElem? h)
    have p : 0 < P.E := Nat.two_pow_pos _
    have := Nat.lt_mul_div_succ n.chain.length p
    have : P.E * (n.chain.length / P.E + 1 + 1) ≤ P.E * 2 ^ (P.dH - P.lgE) := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.lt_of_lt_of_le e (Nat.min_le_right ..)) (Nat.sub_le ..))
    rw [show P.E * 2 ^ (P.dH - P.lgE) = 2 ^ P.dH by rw [Par.E, ← Nat.pow_add, Nat.add_sub_cancel' c.d.ok.d.1], Nat.mul_succ] at this
    omega
theorem pok {r x} (h : w.plan? r = some x) : PassiveNames.POkO s r (s.t.plan r) (PassiveNames.ax s r) := c.sim.p.ok.plan r (c.sim.p.yes r x h).st.1
/-- plans have coin keys of their own -/
theorem ck_inj {r x t d od r' x' t' d' od'} (h : w.plan? r = some x) (f : PlanLayout.From x t d od) (h' : w.plan? r' = some x')
    (f' : PlanLayout.From x' t' d' od') (e : d.ck = d'.ck) : r = r' := by
  have k : ∀ {x x' : PlanRec (cD lt P two Kc)} {t d od t' d' od'}, PlanLayout.From x t d od → PlanLayout.From x' t' d' od' → d.ck = d'.ck → t = t' := fun f f' e => by
    obtain ⟨_, a⟩ := f.run.D.ck; obtain ⟨_, b⟩ := f'.run.D.ck
    have := a.symm.trans (e.trans b)
    simp only [Priv.H_inj, List.cons.injEq, Term.coin.injEq] at this; omega
  have u : ∀ {x : PlanRec (cD lt P two Kc)} {t d od t' d' od'}, PlanLayout.From x t d od → PlanLayout.From x t' d' od' → d.ck = d'.ck := fun f f' => by
    have := f.run.lay.q.2.2.2.symm.trans f'.run.lay.q.2.2.2
    simp only [coC, Priv.H_inj, List.cons.injEq] at this; exact this.2.1
  obtain ⟨b, mb, rfl, _, _, g⟩ := plan_from c.d.ok c.inv h
  obtain ⟨b', mb', rfl, _, _, g'⟩ := plan_from c.d.ok c.inv h'
  exact untaped c.inv c.tape b mb b' mb' (k g g' ((u g f).trans (e.trans (u f' g'))))
theorem nm_cases {n m} (h : NM w s n m) : ∃ r x t d o, w.plan? r = some x ∧ PlanLayout.From x t d o ∧
    ((∃ i y, x.req.outs[i]? = some y ∧ x.outs[i]? = some (some m) ∧ m = (ouI d y i).1.nt ∧ (n.v = y.2.1 ∧ y.2.1 ≤ P.MAX.toNat) ∧ n.cls = 4 * cp (2 * r) i + 1) ∨
    ∃ f k, x.plan.q.chg oo P = some k ∧ m = atFee k f ∧ n.v = (wR P x.req).toNat - f ∧ n.cls = 4 * (2 * r) + 2 ∧ k.v = d.w ∧
      ∃ (y : Cell Term) (au : Term) (lo hi : U) (j : Nat), k.psi = (y.link oo P au lo hi).cell (ChainCircuits.val oo) P ∧ y.z = coC d.ck (ordT d o) j) := by
  obtain ⟨i, a, b⟩ := h
  cases i with
  | got k => rw [noteAt, c.got.1] at b; cases b
  | out r i =>
    obtain ⟨x, hx, b⟩ := Option.bind_eq_some_iff.1 b
    have N := c.sim.p.more.plan r x hx; have K := c.pok hx
    obtain ⟨t, d, o, L⟩ := N.frm; obtain ⟨D, ou⟩ := from_O c.d.ok L.f
    obtain ⟨_, j, y, sj, hy, rfl⟩ := (PassiveNames.ref_outO c.sim.p.ok).1 a
    obtain ⟨z, hz, it⟩ := out_item c.d.ok c.sim.p hx L (N.len.1 ▸ sj)
    obtain ⟨_, _, _, _, s', u, _⟩ := (K.act _ y hy).2.2.2.2 (K.ge sj); cases Nat.add_left_cancel (PassiveNames.sl_inj K.slot.1.1 s' sj)
    have fo := (D.out i).symm.trans it; rw [show (x.req.outs : List (Term × Nat × Term))[i]? = _ from hz, Option.bind_some] at fo
    exact ⟨r, x, t, d, o, hx, L.f, .inl ⟨i, z, hz, Option.join_eq_some_iff.1 b, Option.some.inj (b.symm.trans ((ou i).trans (congrArg (Option.map _) it))),
      ⟨(N.outs i z j y hz (N.len.1 ▸ sj) hy).1, D.v z (List.mem_of_getElem? hz) (Bool.eq_false_iff.2 fun k => by rw [if_pos k] at fo; cases fo)⟩, by rw [u]; rfl⟩⟩
  | chg r f =>
    obtain ⟨x, hx, b⟩ := Option.bind_eq_some_iff.1 b
    obtain ⟨t, d, o, fr, _⟩ := (c.sim.p.more.plan r x hx).frm
    obtain ⟨k, mk, rfl⟩ := List.mem_map.1 (List.mem_of_head? (LedgerRules.ite_some b).2)
    have mk := Option.mem_toList.1 mk
    obtain rfl : CoreLeakView.chgAt (s.t.plan r).q f = n := congrArg Prod.fst a
    obtain ⟨_, _, u⟩ := (c.pok hx).chg
    refine ⟨r, x, t, d, o, hx, fr, .inr ⟨f, k, mk, rfl, by rw [← (c.sim.p.more.plan r x hx).cap]; rfl, by rw [CoreLeakView.chgAt, AllowedLeakage.atFee, u]; rfl, ?_⟩⟩
    obtain ⟨fe, e, rfl⟩ := Option.map_eq_some_iff.1 mk
    obtain ⟨y, l, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, _, _, _, _, q⟩ := Key.mkCells_mem (fr.run.lay.cells ▸ List.mem_of_getLast? l)
    cases q _ e
    have p := List.length_pos_of_mem (List.mem_of_getLast? l)
    obtain ⟨_, mz, ez⟩ := List.mem_map.1 (Key.getD_mem (k := x.plan.q.hi - 1) (zero oo) fr.run.own.1
      (by rw [fr.run.own.1, SReq.hi, fr.hd.1]; simp only [lks, List.length_map]; omega))
    obtain ⟨z, m2, rfl⟩ := List.mem_map.1 mz
    obtain ⟨_, _, _, _, ⟨j, q⟩, _⟩ := Key.mkCells_mem (fr.run.lay.cells ▸ m2)
    exact ⟨rfl, z, _, _, _, _, (ChainCircuits.u_on oo c.d.ok.on ..).trans ez.symm, q⟩
theorem val {n m} (h : NM w s n m) : n.v = m.v.toNat ∧ m.v ≤ P.MAX := by
  obtain ⟨r, x, t, d, _, _, f, k⟩ := c.nm_cases h
  have D := (from_O c.d.ok f).1
  have := P.MAX.toNat_lt
  rw [UInt64.le_iff_toNat_le]
  rcases k with ⟨i, y, a, _, rfl, e, _⟩ | ⟨fe, k, _, rfl, e, _, u, _⟩
  · simp only [ouI, UInt64.toNat_ofNat']; omega
  · have := D.w.2.2
    simp only [ChainCircuits.atFee, u, D.w.1, uu, UInt64.toNat_ofNat']; omega
theorem cls_iff {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') : (m.psi = m'.psi → n.cls = n'.cls) ∧
    (n.cls = n'.cls → m.psi = m'.psi ∧ (m.rcm = m'.rcm ∧ m.pk = m'.pk) ∧ (n.cls % 4 = 1 → m = m')) ∧ (n.cls % 4 = 1 → ∃ l, m.psi = H DomainTagNumber.pad l) := by
  obtain ⟨r, x, t, d, _, a, f, k⟩ := c.nm_cases h
  obtain ⟨r', x', t', d', _, a', f', k'⟩ := c.nm_cases h'
  have mx := c.d.ok.sum.2
  rcases k with ⟨i, y, p, q, rfl, _, e⟩ | ⟨fe, k, p, rfl, _, e, _, y, _, _, _, j, ps, z⟩ <;>
    rcases k' with ⟨i', y', p', q', rfl, _, e'⟩ | ⟨fe', k', p', rfl, _, e', _, y', _, _, _, j', ps', z'⟩ <;> rw [e, e']
  · refine ⟨fun u => ?_, fun u => ?_, fun _ => ⟨_, rfl⟩⟩
    · simp only [ouI, coD, Priv.H_inj, List.cons.injEq, n2_inj, and_true, true_and] at u
      cases c.ck_inj a f a' f' u.2.1
      have := congrArg UInt64.toNat u.2.2
      have := f.run.D.len; have := f'.run.D.len
      have := (List.getElem?_eq_some_iff.1 p).1; have := (List.getElem?_eq_some_iff.1 p').1
      simp only [uu, UInt64.toNat_ofNat'] at *
      rw [show i = i' by omega]
    · obtain ⟨u, rfl⟩ := PassiveNames.cp_inj (show cp (2 * r) i = cp (2 * r') i' by omega)
      obtain rfl : r = r' := by omega
      cases a.symm.trans a'
      rw [Option.some.inj (Option.some.inj (q.symm.trans q'))]; exact ⟨rfl, ⟨rfl, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun u => (by cases u.trans ps'), by omega, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun u => (by cases u.symm.trans ps), by omega, by omega⟩
  · refine ⟨fun u => ?_, fun u => ?_, by omega⟩
    · have := z.symm.trans ((Key.cell_z (ps.symm.trans (Eq.trans u ps'))).trans z')
      simp only [coC, Priv.H_inj, List.cons.injEq] at this
      rw [c.ck_inj a f a' f' this.2.1]
    · obtain rfl : r = r' := by omega
      cases a.symm.trans a'; cases p.symm.trans p'; exact ⟨rfl, ⟨rfl, rfl⟩, by omega⟩
theorem id_iff {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') : n.id = n'.id ↔ m = m' := by
  refine ⟨fun e => ?_, fun e => (c.uq.nm _ _ _ _ h h').2 e ▸ rfl⟩
  have ⟨_, a, _⟩ := h; have ⟨_, b, _⟩ := h'
  have k := PassiveNames.id_key c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok a) (PassiveNames.ref_sc c.sim.p.ok b) e
  have p := (c.cls_iff h h').2.1 k.1
  have q : m.v = m'.v := UInt64.toNat_inj.1 ((c.val h).1.symm.trans (k.2.1.trans (c.val h').1))
  cases m; cases m'; simp only [ChainCircuits.Note.mk.injEq]; exact ⟨p.2.1.2, p.1, p.2.1.1, q⟩
theorem pk_T (p j) : (pak oo box (.seed p) j).pk oo P = pkT p j := by simp only [PK.pk, ChainCircuits.u_on oo c.d.ok.on]; rfl
theorem key_pk {n m a} (h : NM w s n m) (e : n.key = some a) : a ∈ accts ∧ m.pk = pkT a.1 a.2 :=
  let k := acctOf_some ((c.uq.key n m h).1.trans e); ⟨k.1, k.2.symm.trans (c.pk_T ..)⟩
/-- a closed plan: built, in range, its actions named in wire order -/
theorem built {r x} (h : Cl w r x) : ∃ X ck all f, Built oo P box (ksOf oo EE x.p) (nkOf oo EE x.p) X x.req ck x.plan all f ∧
    All2 (IM w s x.plan.au) (wireQ (s.t.plan r).q) all ∧ (wireQ (s.t.plan r).q).Perm (s.t.plan r).q.acts ∧
    (∀ fee, NM w s (CoreLeakView.chgAt (s.t.plan r).q fee) (atFee (x.plan.change oo f) fee)) ∧ bX1 P X x.req.ext.till = PassiveNames.x1K s P.win.toNat r := by
  obtain ⟨hx, cl⟩ := h
  have N := c.sim.p.more.plan r x hx
  have M := c.sim.p.yes r x hx
  have K := c.pok hx
  obtain ⟨t, d, o0, L⟩ := N.frm; have f := L.f
  obtain ⟨_, _, _, m⟩ := c.inv.made hx
  obtain ⟨_, X, d0, _, od, p, e1, _, e2, _, sh, _⟩ := Key.made_K m
  have pi : ∀ {a b : Acct}, pkT a.1 a.2 = pkT b.1 b.2 → a = b := fun e => Key.pk_inj (lt := lt) (P := {}) e
  have tm := f.run.lay.q.2.2.2
  rw [sh cl] at tm
  have tm := Key.H_inj lt ((Key.close_dr e2).2.2.1.symm.trans tm)
  simp only [List.cons.injEq, and_true] at tm
  obtain ⟨_, _, e0⟩ := f.call
  cases Key.draft_inj c.d.ok e1 e0 tm.1 fun y a y' b e => pi (by
    rw [(f.ins y a).1, (f.ins y' b).1, ← (f.ins y a).2, ← (f.ins y' b).2, e])
  have o : PassiveNames.ordK s r = (s.t.plan r).q.ord := by simp only [PassiveNames.ordK, M.st.2.2.1, cl, ite_true]
  cases Key.map_inj (List.tail_eq_of_cons_eq (Key.H_inj lt tm.2.1)) fun a _ b _ e => by injection e with e; omega
  have has : ∀ {i}, i < x.req.ins.length → ∃ a, (s.t.plan r).q.acts[i]? = some a :=
    fun l => ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (N.len.1 ▸ l) K.slot.2.1)⟩
  have B := (build_ok' (nk := nkOf oo EE x.p) (rg := True) c.d.ok e1 e2
    (fun y a => ⟨(f.ins y a).2.trans (c.pk_T ..).symm, rfl, rfl⟩) fun _ y a => by
      obtain ⟨i, q⟩ := List.getElem?_of_mem a
      obtain ⟨z, u⟩ := has (List.getElem?_eq_some_iff.1 q).1
      exact (c.val (N.ins i y z q u)).2).shut
  rw [← sh cl] at B
  have D := (from_O c.d.ok f).1; have wi : wire d _ = (PassiveNames.ordK s r).filterMap ((d.acts.filterMap id)[·]?) := List.ext_getElem? fun j => (wire_pt c.d.ok c.sim.p hx L j).trans
    (fm_get _ _ (fun i m => its_len c.d.ok c.sim.p hx L ▸ List.mem_range.1 ((PassiveNames.ord_perm c.sim.p.ok M.st.1).mem_iff.1 m)) j).symm
  refine ⟨X, _, _, _, B, all2_mapR ?_, ?_, fun fee => ⟨.chg r fee, by simp only [CoreLeakView.ref, M.st.1, M.st.2.2.1, cl]; rfl, ?_⟩,
    (draft_x1 e1).symm.trans ((from_x1 f).symm.trans N.x1)⟩
  · rw [wireQ, ← o]; show All2 _ _ (wire d _); rw [wi]; refine all2_pick (fun i => ?_) _
    by_cases l : i < x.req.ins.length
    · obtain ⟨a, u⟩ := has l
      have q := List.getElem?_eq_getElem l
      obtain ⟨_, _, sp, k, _⟩ := K.act i a u
      rw [N.len.1] at sp k
      obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (k l).2
      have nm := N.ins i _ a q u
      have fi := f.ins _ (List.getElem_mem l)
      cases pi (a := k) (b := (x.p, _)) ((c.key_pk nm ek).2.symm.trans fi.2)
      rw [u, its_at c.d.ok c.sim.p hx L (K.slot.1.2 i (N.len.1 ▸ l)), D.inp q]
      refine .cons ⟨by rw [sp]; exact decide_eq_true l, nm, ?_⟩ .nil
      rw [sp, decide_eq_true l, ite_eq_left rfl, (B.au.resolve_right fun z => by rw [z.1] at l; cases l).2.2]
      exact ⟨_, ek, rfl⟩
    · cases u : (s.t.plan r).q.acts[i]? with
      | none => rw [List.getElem?_eq_none (its_len c.d.ok c.sim.p hx L ▸ List.getElem?_eq_none_iff.1 u)]; exact .nil
      | some a =>
        obtain ⟨_, _, sp, _, k⟩ := K.act _ a u
        obtain ⟨j, _, _, _, sj, k, _⟩ := k (N.len.1 ▸ Nat.le_of_not_lt l); rw [N.len.1] at sp
        obtain ⟨y, _, it⟩ := out_item c.d.ok c.sim.p hx L (N.len.1 ▸ sj)
        rw [its_at c.d.ok c.sim.p hx L (N.len.1 ▸ sj), it]
        refine .cons ⟨by rw [sp]; exact decide_eq_false l, ⟨.out r j, (PassiveNames.ref_outO c.sim.p.ok).2 ⟨M.st.1, i, a, sj, u, rfl⟩, ?_⟩, ?_⟩ .nil
        · rw [out_at c.d.ok hx f, it]; rfl
        · rw [sp, decide_eq_false l, k]; simp only [mkNote, Bool.false_eq_true, ite_false]; omega
  · have := K.ord
    rw [M.st.2.2.1, cl, ite_eq_left rfl] at this
    refine (this.filterMap _).trans (.of_eq ?_)
    have := range_join ((s.t.plan r).q.acts.map some)
    have e : ∀ o : Option AllowedLeakage.Act, (o.map some).join = o := fun o => by cases o <;> rfl
    simpa [List.filterMap_map, Function.comp_def, e] using this
  · rw [noteAt, hx, Option.bind_some, ite_eq_left cl]
    show List.head? (List.map _ (Option.toList _)) = _
    rw [B.ok.chg c.d.ok]; rfl
/-- the block at depth d below the tip -/
theorem below {tip d a : Nat} {n} (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a) : ∃ na, w.nodes[a]? = some na ∧
    na.chain = n.chain.drop d ∧ d ≤ n.chain.length ∧ (QuadFileSlot.ar n).leaves.take (n.chain.length - d) = (QuadFileSlot.ar na).leaves := by
  obtain ⟨ls, h⟩ := c.inv.node tip n t
  obtain ⟨na, k, e, _, l⟩ := h.down p
  refine ⟨na, k.at, e, l, ?_⟩
  rw [(c.node t).2.1.arch.2.2, (c.node k.at).2.1.arch.2.2, e]
  exact List.map_take.symm.trans (congrArg _ List.reverse_drop.symm)
theorem x_cap {tip : Nat} {n} (t : w.nodes[tip]? = some n) {j} (l : j ≤ n.chain.length) : P.x j ≤ (HH).cap := by
  have a : n.chain.length / P.E + 1 < min ((HH).cap + 1) _ := c.ep n (List.mem_of_getElem? t)
  have b : P.x j ≤ n.chain.length / P.E := Nat.div_le_div_right (by omega)
  omega
theorem x1_iff {r e} (he : e < 2 ^ 62) :
    uu e ≤ PassiveNames.x1K s P.win.toNat r ↔ (g.win = 0 ∨ (s.aux.getD r default).pub = true) ∨ e ≤ (s.aux.getD r default).xp + g.win := by
  have hx : (s.aux.getD r default).xp < 2 ^ 62 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : s.aux[r]? with
    | none => exact Nat.two_pow_pos _
    | some a => exact c.xp a (List.mem_of_getElem? e)
  have hw := c.dl.win
  have m : (0 - 1 : U).toNat = 2 ^ 64 - 1 := by decide
  rw [← c.d.lay.2.1, PassiveNames.x1K, UInt64.le_iff_toNat_le]
  split <;> rename_i k <;> simp only [PassiveNames.ax] at k <;> simp only [k, true_or, false_or, iff_true, m, uu, PassiveNames.ax, UInt64.toNat_add, UInt64.toNat_ofNat'] <;> omega
/-- on a fair chain the reads always fit, so provable is zero exactly when the fee, x1 and spend checks pass -/
theorem provable_zero {r x fee tip} {a : Nat} {na} (h : w.plan? r = some x) (ta : w.nodes[a]? = some na) :
    CoreLeakView.provable g s r fee tip a = 0 ↔ fee ≤ x.req.cap ∧ uu (P.x na.chain.length) ≤ PassiveNames.x1K s P.win.toNat r ∧
      ∀ y ∈ wireQ (s.t.plan r).q, y.spend = true →
      CoreLeakView.spent s tip y.n = false ∧ s.t.born a y.n ≠ [] := by
  have one : ∀ b, g.reads b (g.x (CoreLeakView.ht s a)) ≤ Kc / P.C := fun b => by
    have := c.x_cap ta (Nat.le_refl _)
    rw [c.x_eq, (c.node ta).2.2.1, show ∀ e, g.reads b e = (reads two b e).length from fun e => by
      unfold CoreLeakView.Dial.reads reads; rw [c.dl.ep.2.2.2.1], length_reads]
    simp only [hx, hQuad, hGap] at this
    generalize Kc / P.C = q at *
    cases two <;> simp at this ⊢
    · omega
    · split <;> omega
  have cap : ∀ l : List AllowedLeakage.Act, ∀ ch ∈ CoreLeakView.chunks g.C l.length l, (ch.map fun z =>
      if z.spend then g.reads ((s.t.born a z.n).headD 0) (g.x (CoreLeakView.ht s a)) else 0).sum ≤ g.K := fun l ch m => by
    rw [c.dl.ep.2.2.2.2]
    exact Nat.le_trans (sum_le_mul (fun z => by split; exact one _; exact Nat.zero_le _) ch)
      (Nat.le_trans (Nat.mul_le_mul_right _ (c.d.dial.2.2.2.2.1 ▸ lk_chunks m)) (Nat.mul_div_le _ _))
  rw [c.x1_iff ((c.node ta).1.small c.d.ok (Nat.le_of_eq (c.sim.k.node a na ta).2.1.len.2.1.symm)).2, ← (c.node ta).2.2.1, ← c.x_eq]
  unfold CoreLeakView.provable
  simp only [why_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Nat.reduceEqDiff, or_false,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, (c.sim.p.yes r x h).hd.2.2.2.2.2.1,
    Bool.or_eq_true, List.forall_mem_map, List.mem_filter, and_imp, Bool.not_eq_true', bne_iff_ne]
  exact and_congr_right' ⟨fun k => ⟨k.2.1.2, fun y m q => ⟨k.1 y m q, k.2.1.1 y m q⟩⟩,
    fun k => ⟨fun y m q => (k.2 y m q).1, ⟨fun y m q => (k.2 y m q).2, k.1⟩, cap _⟩⟩

end Cw
end LedgerRules.Criterion.ActiveSlot.MakerBlocks
