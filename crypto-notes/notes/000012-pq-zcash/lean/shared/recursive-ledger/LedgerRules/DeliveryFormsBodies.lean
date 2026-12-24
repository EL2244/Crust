import LedgerRules.DeliveryClassObeys
import LedgerRules.CoalitionNoVerdict
/-! Runs with deliveries follow the ledger: names are words; forms and bodies one to one. -/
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
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
/-- an anchor word fixes the subtree roots of its chain -/
theorem anc_rts {ch ch' : List (Blk Term)} {st st' an an'} (a : Chain oo P HH ch st) (a' : Chain oo P HH ch' st') (l : ch.length = ch'.length)
    (e : (arch oo P HH ch).ancs[ch.length]? = some an) (e' : (arch oo P HH ch').ancs[ch'.length]? = some an')
    (q : an.word oo P = an'.word oo P) : rts lt P ch = rts lt P ch' := by
  have k := a.spec c.d.ok c.law.toSound; have k' := a'.spec c.d.ok c.law.toSound
  have q := List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq (Key.H_inj lt q))
  rw [(k.anc.opn _ _ e).2.1, (k'.anc.opn _ _ e').2.1, List.take_of_length_le (by simp), List.take_of_length_le (by simp),
    views_root, views_root, root_eq, root_eq] at q
  have := Safe.NC.root (nc_sym lt _) (List.subset_append_left ..) (List.subset_append_right ..) (by simp [l])
    (by have := k.room; have := k.n; simp at *; omega) q
  simpa [leaves, Function.comp_def] using this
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
theorem cls_iff {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') (n3 : n.cls % 4 ≠ 3) (n4 : n'.cls % 4 ≠ 3) : (m.psi = m'.psi → n.cls = n'.cls) ∧
    (n.cls = n'.cls → m.psi = m'.psi ∧ (m.rcm = m'.rcm ∧ m.pk = m'.pk) ∧ (n.cls % 4 = 1 → m = m')) ∧ (n.cls % 4 = 1 → ∃ l, m.psi = H DomainTagNumber.pad l) := by
  obtain ⟨r, x, t, d, _, a, f, k⟩ := c.nm_cases h n3
  obtain ⟨r', x', t', d', _, a', f', k'⟩ := c.nm_cases h' n4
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
theorem cls_of {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') (k : n.key = n'.key) (r : m.rcm = m'.rcm) (p : m.psi = m'.psi) : n.cls = n'.cls := by
  have ad : ∀ {k}, k % 4 = 3 → PassiveNames.srcK s k = .adv := fun z => by
    simpa [PassiveNames.srcK, z] using fun _ _ o => by have := (PassiveNames.out_uniq c.sim.p.ok o o).2; omega
  by_cases z : n.cls % 4 = 3 ∨ n'.cls % 4 = 3
  · rw [← (nm_kn c.d.ok c.sim.p h).1, ← (nm_kn c.d.ok c.sim.p h').1] at r p
    exact cls0 c.d.ok c.sim.p _ _ (PassiveNames.ref_sc c.sim.p.ok h.choose_spec.1) (PassiveNames.ref_sc c.sim.p.ok h'.choose_spec.1) (z.imp ad ad) k r p
  · exact (c.cls_iff h h' (fun e => z (.inl e)) fun e => z (.inr e)).1 p
theorem par {k m} (h : NM w s k m) : k.id % 2 = 0 ∧ k.cls % 4 ≠ 3 ∨ k.cls % 4 = 3 ∧ k.id = 2 * (nids w).findIdx (· == m.cm oo) + 1 := by
  have q := (PassiveNames.sc_v c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok h.choose_spec.1)).2.2
  by_cases o : k.cls % 4 = 3
  · obtain ⟨_, j, z, e, a, b⟩ := c.got_nm h o
    have a : (nids w)[j]? = some (m.cm oo) := by rw [nids, List.getElem?_map, a, ← b]; rfl
    obtain ⟨l, a⟩ := List.getElem?_eq_some_iff.1 a
    exact .inr ⟨o, by rw [e, ← a]; exact congrArg (2 * · + 1) (List.Nodup.idxOf_getElem c.gi.nd j l).symm⟩
  · exact .inl ⟨by omega, o⟩
theorem mk_inj {a m a' m'} : mkA lt P a m = mkA lt P a' m' ↔ a = a' ∧ m.rcm = m'.rcm ∧ m.psi = m'.psi := by
  refine ⟨fun e => ?_, fun ⟨a, b, d⟩ => by simp only [mkA, PK.mkk, a, b, d]⟩
  have e := Key.H_inj lt e
  simp only [ChainCircuits.u_on oo c.d.ok.on, List.cons.injEq, and_true] at e
  have k := Key.H_inj lt e.1
  simp only [List.cons.injEq, and_true, symOps, Term.num.injEq, Int.natCast_inj] at k
  exact ⟨Prod.ext (Term.seed.inj (List.head_eq_of_cons_eq (Key.H_inj lt k.1))) k.2.2, e.2.2⟩
theorem wm_iff {x y x' y'} (h : WM w s x y) (h' : WM w s x' y') : x = x' ↔ y = y' := by
  cases h with
  | cm a =>
    cases h' with
    | cm b => exact (AllowedLeakage.Nm.cm.injEq .. ▸ c.id_iff a b).trans ⟨fun e => e ▸ rfl, Key.cm_inj⟩
    | pad b k => obtain ⟨_, e⟩ := (c.cls_iff b b (by omega) (by omega)).2.2 k; exact ⟨nofun, fun u => by cases u.trans e⟩
    | nf => exact ⟨nofun, nofun⟩
  | pad a k =>
    obtain ⟨_, e⟩ := (c.cls_iff a a (by omega) (by omega)).2.2 k
    cases h' with
    | pad b k' => exact (AllowedLeakage.Nm.pad.injEq .. ▸ c.id_iff a b).trans ⟨fun e => e ▸ rfl, fun e => ((c.cls_iff a b (by omega) (by omega)).2.1 ((c.cls_iff a b (by omega) (by omega)).1 e)).2.2 k⟩
    | _ => exact ⟨nofun, fun u => by cases e.symm.trans u⟩
  | nf a k l =>
    cases h' with
    | cm => exact ⟨nofun, nofun⟩
    | pad b k => obtain ⟨_, e⟩ := (c.cls_iff b b (by omega) (by omega)).2.2 k; exact ⟨nofun, fun u => by cases u.trans e⟩
    | nf b k' l' =>
      rw [AllowedLeakage.Nm.nf.injEq, k, k']
      refine ⟨fun ⟨p, q, _, r⟩ => ?_, fun e => ?_⟩
      · have := c.cls_eq a b (by omega)
        rw [c.mk_inj.2 ⟨Option.some.inj p, this.2, this.1⟩, r]
      · have e := Key.H_inj lt e
        simp only [ChainCircuits.uN_on oo c.d.ok.on, List.cons.injEq, and_true, true_and] at e
        have p := c.mk_inj.1 e.1
        have q := congrArg UInt64.toNat ((numInj_sym lt).n e.2)
        simp only [uu, UInt64.toNat_ofNat'] at q
        exact ⟨by rw [p.1], by rw [c.cls_of a b (by rw [k, k', p.1]) p.2.1 p.2.2], rfl, by omega⟩
theorem body {y e} (h : FM w s y e) : BodyM w s y.1 e.1 := by
  obtain ⟨r, x, st, cl, _, f, k, _⟩ := h
  obtain ⟨_, _, all, fe, B, im, pm, ch, _⟩ := c.built cl
  have hd := k.hd
  obtain ⟨an, _, _, _, p, xe, l, _⟩ := k
  obtain ⟨ws, a, p⟩ := bind_some p
  obtain ⟨_, _, p⟩ := bind_some p
  obtain ⟨_, _, p⟩ := bind_some p
  have b : _ = e.1 := (Prod.mk.inj (List.head_eq_of_cons_eq (Prod.mk.inj (Option.some.inj p)).1)).1
  have q : y.1.p = (s.t.plan r).q := congrArg Form.p f
  refine ⟨⟨hd.2.2, hd.2.1, l⟩, ⟨_, by rw [f]; exact ch y.1.fee, b ▸ B.ok.cmF c.d.ok ..⟩, q ▸ pm, ?_⟩
  rw [q, ← b, B.ok.pairs c.d.ok a, xe]
  refine all2_mapR (all2_imp im fun z it ⟨u, nm, k⟩ => ?_)
  unfold nm0 nm1 Item.pair; rw [← u]
  cases sp : z.spend <;> rw [sp] at k
  · exact ⟨.cm nm, .pad nm k⟩
  · obtain ⟨k, e1, e2⟩ := k
    rw [e2, ← show uu (y.1.e + 1) = .ofNat y.1.e + 1 from UInt64.ofNat_add ..]
    exact ⟨.nf nm e1 (by omega), .nf nm e1 l⟩
end Cw
variable (w s) in
structure FW (N : List Term) (X : List Ev) (f : Form) (y : Exec (cD lt P two Kc) × Body Term) : Prop extends FY w s N X f y where
  back : ∀ z ∈ y.1.made, ∃ i, .cm i ∈ tags f ∧ ((∃ k m, NM w s k m ∧ k.id = i ∧ m.cm oo = z.1) ∨ z.1 ∈ N ∧ i = 2 * N.findIdx (· == z.1) + 1)
theorem FW.mono (x : DeliverySim.Ext w s τ v s' τ') {N N' X X' f y} (n : N <+: N') (e : X ⊆ X') (h : FW w s N X f y) : FW v s' N' X' f y :=
  ⟨h.toFY.mono x n e, fun z m => (h.back z m).imp fun _ => .imp_right (.imp (fun ⟨k, n, a, b⟩ => ⟨k, n, x.nm _ _ a, b⟩)
    fun ⟨a, b⟩ => ⟨n.subset a, by obtain ⟨l, rfl⟩ := n; rw [List.findIdx_append, ite_eq_left (List.findIdx_lt_length.2 ⟨_, a, by simp⟩)]; exact b⟩)⟩
variable (accts roles w s) in
abbrev FZ (ep : Nat) (f : Form) (y : Exec (cD lt P two Kc) × Body Term) : Prop := y.1.epoch = ep ∧ FX accts roles w s w.names f y.1 ∧ FW w s (nids w) w.ev f y
variable (accts roles w s) in
def BlkFresh : Prop := ∀ a n, w.nodes[a]? = some n → BG (FZ accts roles w s (s.t.node a).ep) (s.t.node a).fs ((fresh n).zip (CoalitionObjects.bods (n.chain.headD [])))
namespace Cw
variable (c : Cw accts roles g w s τ G) {G' : Ghost (cD lt P two Kc)} (iv : Inv (symEnv accts roles lt) v G') (r : Refs v) (p : v.plans = w.plans ∧ v.got = w.got)
include c iv p
theorem fy_plan {n k y N X} {x : Exec (cD lt P two Kc) × Body Term} (mn : n ∈ v.nodes) (mx : x.1 ∈ n.exec) (hd : x.1.head = (cD lt P two Kc).head x.2)
    (cl : Cl w k y) (t : y.id = some x.1.head.txid) : FW w s N X (CoreLeakView.formOf s k x.2.x.toNat x.1.head.fee) x := by
  refine ⟨?_, fun z m => ?_⟩; rotate_left
  · obtain ⟨u, mu, rfl⟩ := List.mem_map.1 ((plan_mv c.d c.dl iv mn mx (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t).2.mem_iff.1 m)
    obtain ⟨j, mj, q⟩ := BG.r (c.uq.made k y x.2.x.toNat _ cl).1 u mu
    exact ⟨_, CoalitionObjects.Cw.made_tag mj, .inl ⟨j, u, q, rfl, rfl⟩⟩
  have C := cx (lt := lt) c.d (Safe.runB (slot c.dl c.d).sc EE v G' ++ (wits v).flatMap (Safe.witC (slot c.dl c.d).sc))
  have pm := (Safe.sound C (List.Subset.refl _) iv (envOk_sym c.dl.ord)).plan n mn _ mx k y (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t
  obtain ⟨_, _, all, f, B, im, pr, ch, _⟩ := c.built cl
  have M := c.sim.p.yes k y cl.1
  refine ⟨rfl, fun a m q => .inr ?_, fun z m => .inl ⟨_, ch _, ?_⟩, .inl ?_⟩
  · obtain ⟨z, mz, u, nm, _⟩ := all2_l im a (pr.mem_iff.2 m)
    exact ⟨_, nm, List.mem_map_of_mem (f := (·.1)) (pm.2.1.mem_iff.2 (List.mem_map_of_mem (f := sv)
      ((B.ok.outs c.d.ok).mem_iff.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨mz, by simp [← u, q]⟩)))))⟩
  · have := pm.2.2.mem_iff.1 m
    change z ∈ List.map _ (List.map _ (Option.toList _)) at this
    rw [B.ok.chg c.d.ok] at this; cases List.mem_singleton.1 this; rfl
  · rw [M.id, ite_eq_left cl.2, hd] at t
    have := Key.H_inj lt (Option.some.inj t)
    simp only [List.cons.injEq, LedgerRules.ChainCircuits.u_on oo c.d.ok.on] at this
    have : y.plan.q.hd.coin = x.2.coin := Int.natCast_inj.1 (Term.num.inj this.2.2.1)
    rw [← this, B.hd.2.2.1]; exact congrArg Ext.coin M.hd.2.2.2.2.1
include r
theorem fy_host (nx : PostAnswers.NX w.names v.names) (pr : CoalitionObjects.Prs v) {n f b i z} {x : Exec (cD lt P two Kc) × Body Term} (mn : n ∈ v.nodes) (mx : x.1 ∈ n.exec) (hd : x.1.head = (cD lt P two Kc).head x.2)
    (h : IFm EE w v f x.1) (tg : f.tag = x.2.x.toNat) (pl : f.plan = none) (k : (f.ins ++ f.outs ++ f.chg).all (nameD s) = true)
    (ch : x.1.mv.chg = [z]) (nz : ∀ z ∈ x.1.made, z.1 ∈ nids v) : FW w s (nids v) v.ev (hostF s b f i) x := by
  obtain ⟨e1, e2, e3⟩ := h.2.2 pl
  simp only [e1, e2, e3, List.all_append, Bool.and_eq_true, List.all_eq_true, List.forall_mem_map] at k
  refine ⟨?_, fun y m => ⟨(CoreLeakView.ext s (nmS EE v y)).id, ?_, (c.ext_cases r p nx ((List.mem_append.1 m).elim (k.1.2 y) (k.2 y))).imp (fun ⟨u, a, q⟩ => ⟨_, u, a, rfl, q⟩)
    fun q => ⟨nz y m, q.2.2.2.1.trans (congrArg (2 * · + 1) CoalitionObjects.nm_id.1)⟩⟩⟩; rotate_left
  · rw [tags_eq]
    rcases List.mem_append.1 m with m | m
    · obtain ⟨j, t⟩ := List.mem_iff_getElem?.1 (List.mem_append_right (f.ins.map (true, ·)) (List.mem_map_of_mem (f := (false, ·)) (e2 ▸ List.mem_map_of_mem m : nmS EE v y ∈ f.outs)))
      exact .tail _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (a := ((false, nmS EE v y), j)) (List.mem_zipIdx_iff_getElem?.2 t), .head _⟩)
    · cases List.mem_singleton.1 (ch ▸ m); simp only [hostF, e3, ch]; exact .head _
  replace nz := nz z (List.mem_append_right _ (ch ▸ .head _))
  refine ⟨tg, fun a m q => ?_, fun y m => ?_, .inr ⟨rfl, Nat.mul_add_mod .., ?_⟩⟩
  · obtain ⟨⟨y, j⟩, u, rfl⟩ := List.mem_map.1 m
    rcases List.mem_append.1 (List.fst_mem_of_mem_zipIdx u) with u | u <;> obtain ⟨_, t, rfl⟩ := List.mem_map.1 u
    · cases q
    · obtain ⟨y, my, rfl⟩ := List.mem_map.1 (e2 ▸ t)
      exact (c.ext_cases r p nx (k.1.2 y my)).symm.imp (·.1) fun ⟨n, a, q⟩ => ⟨n, a, q ▸ List.mem_map_of_mem my⟩
  · have o := k.2 y m; cases List.mem_singleton.1 (ch ▸ m)
    simp only [hostF, e3, ch, List.map_cons, List.head?_cons, Option.map_some, Option.getD_some]
    exact (c.ext_cases r p nx o).imp_right fun q => ⟨nz, q.2.2.2.1.trans (congrArg (2 * · + 1) CoalitionObjects.nm_id.1), q.2.2.2.2.trans CoalitionObjects.nm_id.2⟩
  · obtain ⟨_, _, W⟩ := iv.wch mn
    refine (Nat.mod_two_eq_zero_or_one _).imp_right fun o => ?_
    obtain ⟨y, my, ⟨a, t⟩, _⟩ := (W.ext mx).2 (hd ▸ o)
    refine (pr y my).elim (fun q => by rw [a, hd] at q; exact q) fun ⟨j, u, q, e⟩ => ?_
    have := List.findIdx?_eq_none_iff.1 (h.1.symm.trans pl) (some u) (p.1 ▸ mem_plans.2 ⟨j, q⟩)
    exact absurd this (by simpa using (iv.id_of q e).trans (congrArg some t))
omit p in
theorem blk2_add (pr : CoalitionObjects.Prs v) {tip b tab held vs hon} (L : BlkFresh accts roles w s) (e : addBlock EE w tip b tab held vs hon = v)
    (hb : hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack))) {ev} (q : v.ev = ev :: w.ev) (ob : obM s ev = true)
    (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s ev) τ') (nd : nids w <+: nids v) : v.nodes = w.nodes ∨ BlkFresh accts roles v (CoreLeakView.lowerEv g s ev) := by
  refine (block_forms c.inv e).imp_right fun ⟨n, ep, fm, a1, a2, p, hd, _, f2⟩ => ?_
  obtain ⟨_, _, _, b1, b2, hc, bg, nz⟩ := (block_zip c.inv e).2.resolve_left (by simp [a1])
  cases List.append_cancel_left (a1.symm.trans b1); cases a2.symm.trans b2; cases q.symm.trans a2
  obtain ⟨_, _, _, lo⟩ := low_node (g := g) (s := s) w.nodes.length tip ep vs fm hon
  have nx : PostAnswers.NX w.names v.names := e ▸ PostAnswers.ng_block.1.1
  have mn : n ∈ v.nodes := a1 ▸ List.mem_append_right _ (.head _)
  have hon' : ∀ {r y z}, z ∈ (fresh n).zip (CoalitionObjects.bods b) → Cl w r y → y.id = some z.1.head.txid → FX accts roles w s v.names (CoreLeakView.formOf s r z.2.x.toNat z.1.head.fee) z.1 ∧
      FW w s (nids v) v.ev (CoreLeakView.formOf s r z.2.x.toNat z.1.head.fee) z := fun m cl t => have mx := (List.mem_filter.1 (List.of_mem_zip m).1).1
    ⟨c.fx_plan cl (plan_mv c.d c.dl iv mn mx (by rw [← cl.1]; unfold World.plan?; rw [p.1]) t) _, c.fy_plan iv p mn mx (zip_heads hd _ m) cl t⟩
  have key : BG (fun f z => FX accts roles w s v.names f z.1 ∧ FW w s (nids v) v.ev f z) (fsOf s w.nodes.length vs fm hon) ((fresh n).zip (CoalitionObjects.bods b)) := by
    unfold fsOf; split <;> rename_i pu
    · obtain ⟨h1, pu⟩ := Bool.and_eq_true_iff.1 pu; obtain ⟨ks, mk, bp⟩ := hb h1
      have A := PostAnswers.all2_and (Q := fun u => (s.t.pack u).1.own = []) (all2_mapM mk) (by simpa using pu)
      have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (c.sim.k.yes _ _ e.1 e.2).2.1.2.2.2.2
      replace pm := pm.perm bp.symm.flatten
      have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (c.sim.k.yes _ _ e.1 e.2).2.1.1)
      have := pm.map (S := fun f t => ∃ y e, FM w s y e ∧ f = y.1 ∧ t = e.1) (f := (·.1)) (g := (·.1)) fun y e h => ⟨y, e, h, rfl, rfl⟩
      replace this := this.perm (.of_eq (List.map_snd_zip (l₁ := fresh n) (Nat.le_of_eq ((List.length_map _).symm.trans
        ((congrArg List.length hd).symm.trans (List.length_map _))))).symm)
      rw [fs]; refine bg_imp (bg_memR (bg_zip this)) fun f z ⟨⟨_, m⟩, y, e, ⟨r, u, _, cl, _, f0, k, _⟩, e1, e2⟩ => ?_
      have t := zip_heads hd _ m
      have := hon' m cl (by rw [t, (c.sim.p.yes r u cl.1).id, ite_eq_left cl.2, ← k.hd.1, e2]; rfl)
      rw [e1, f0, ← k.hd.2.1, ← k.hd.2.2, ← e2]; rw [t] at this; exact this
    · rw [← List.zipIdx_map_fst 0 fm] at bg
      have : ∀ {α β γ : Type} {R : β → γ → Prop} {f : α → β} {l m}, BG R (List.map f l) m → BG (fun a => R (f a)) l m := by
        rintro _ _ _ _ _ l _ ⟨k, a, p⟩; refine ⟨k, ?_, p⟩; clear p
        induction l generalizing k with
        | nil => cases a; exact .nil
        | cons y l ih => cases a with | cons x a => exact .cons x (ih _ a)
      rw [← List.map_id (List.zip _ _)]
      refine (bg_memR (this bg)).map fun y z ⟨⟨mf, m⟩, h, tg⟩ => ?_
      have mz := (List.of_mem_zip m).1
      unfold formI; split <;> rename_i pl
      · obtain ⟨y, a, t⟩ := planOf_some (h.1.symm.trans pl); rw [h.2.1, tg]; exact hon' m ⟨a, c.inv.closed a t⟩ t
      · obtain ⟨u, _, _, t, _⟩ := Safe.linked (N := slot c.dl c.d) (cx c.d _) (List.Subset.refl _) iv n mn _ (List.mem_filter.1 mz).1
        have o := List.all_eq_true.1 ob _ (List.fst_mem_of_mem_zipIdx mf)
        have ch : z.1.mv.chg = [(u.b.cmF, (u.chg oo P).v.toNat)] := by rw [t]; rfl
        exact ⟨c.fx_host r p nx iv h pl o (f2 _ mz).2.2.1 (f2 _ mz).2.2.2 ch, c.fy_host iv r p nx pr mn (List.mem_filter.1 mz).1 (zip_heads hd _ m) h tg pl o ch (nz _ mz)⟩
  intro a k t
  rw [a1] at t; rw [Tab.node, lo, DeliverySim.get_snoc, c.sim.k.len.2.2]
  rcases LedgerRules.get_snoc t with t | ⟨rfl, rfl⟩
  · rw [ite_eq_right (Nat.ne_of_lt (List.getElem?_eq_some_iff.1 t).1)]
    exact bg_imp (L a k t) fun _ _ h => ⟨h.1, h.2.1.mono x nx, h.2.2.mono x nd (q ▸ List.subset_cons_self ..)⟩
  · rw [ite_eq_left rfl]; erw [List.headD_eq_head?_getD, hc]
    exact bg_imp (bg_memR key) fun _ _ h => ⟨(f2 _ (List.of_mem_zip h.1.2).1).1, h.2.1.mono x .refl, h.2.2.mono x (List.prefix_refl _) fun _ => id⟩
end Cw
end LedgerRules.Criterion.DeliveryRuns
