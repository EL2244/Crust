import LedgerRules.FairRunsFollow
import LedgerRules.DeliverySimulation
/-! Active runs with deliveries: closed plans, blocks below the tip, and forms. -/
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
variable (accts roles g w s) in
structure Cw (τ : List Nat) (G : Ghost (cD lt P two Kc)) : Prop where
  d : DialOk g P
  dl : Dials g lt P two Kc
  inv : Inv EE w G
  sim : PostAnswers.Sim EE g w s τ
  uq : Uq EE w s
  tape : ∀ e ∈ w.ev, e.tape = 0
  ep : ∀ n ∈ w.nodes, nextEpoch (cD lt P two Kc) n + 1 < (cD lt P two Kc).maxEpoch
  xp : ∀ a ∈ s.aux, a.xp < 2 ^ 62
  gi : PostAnswers.GI EE w s
  gv : ∀ m ∈ (show List (Note Term) from w.got), m.v ≤ P.MAX
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem x_eq : g.x = P.x := by funext n; simp only [CoreLeakView.Dial.x, Par.x, c.dl.ep.1, c.dl.ep.2.1]
def law : Law oo P HH :=
  hGap_law oo two c.d.ok Kc ⟨c.dl.ord.1, c.dl.ord.2.1, fun a b n => (c.dl.ord.2.2 a b).resolve_left n⟩ (numInj_sym lt) c.dl.lag
theorem node {a n} (h : w.nodes[a]? = some n) : ArchOk oo P HH (Priv.DeliverySim.ar n) ∧ Chain oo P HH n.chain n.st ∧ CoreLeakView.ht s a = n.chain.length ∧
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
theorem nm_cases {n m} (h : NM w s n m) (n3 : n.cls % 4 ≠ 3) : ∃ r x t d o, w.plan? r = some x ∧ PlanLayout.From x t d o ∧
    ((∃ i y, x.req.outs[i]? = some y ∧ x.outs[i]? = some (some m) ∧ m = (ouI d y i).1.nt ∧ (n.v = y.2.1 ∧ y.2.1 ≤ P.MAX.toNat) ∧ n.cls = 4 * cp (2 * r) i + 1) ∨
    ∃ f k, x.plan.q.chg oo P = some k ∧ m = atFee k f ∧ n.v = (wR P x.req).toNat - f ∧ n.cls = 4 * (2 * r) + 2 ∧ k.v = d.w ∧
      ∃ (y : Cell Term) (au : Term) (lo hi : U) (j : Nat), k.psi = (y.link oo P au lo hi).cell (ChainCircuits.val oo) P ∧ y.z = coC d.ck (ordT d o) j) := by
  obtain ⟨i, a, b⟩ := h
  cases i with
  | got k => obtain ⟨y, p, rfl⟩ := PassiveNames.ref_got.1 a; exact absurd (PassiveNames.got_cls c.sim.p.ok (List.mem_of_getElem? p)) n3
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
  by_cases n3 : n.cls % 4 = 3
  · obtain ⟨y, my, rfl⟩ := PassiveNames.sc_adv c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok h.choose_spec.1) n3; obtain ⟨i, a⟩ := List.getElem?_of_mem my
    obtain ⟨m0, b, _, ⟨_, _, e⟩, _⟩ := all2_at c.gi.at_ i y a
    cases (c.uq.nm _ _ _ _ ⟨.got i, PassiveNames.ref_got.2 ⟨y, a, rfl⟩, b⟩ h).1 rfl
    exact ⟨congrArg AllowedLeakage.Note.v e, c.gv _ (List.mem_of_getElem? b)⟩
  obtain ⟨r, x, t, d, _, _, f, k⟩ := c.nm_cases h n3
  have D := (from_O c.d.ok f).1
  have := P.MAX.toNat_lt
  rw [UInt64.le_iff_toNat_le]
  rcases k with ⟨i, y, a, _, rfl, e, _⟩ | ⟨fe, k, _, rfl, e, _, u, _⟩
  · simp only [ouI, UInt64.toNat_ofNat']; omega
  · have := D.w.2.2
    simp only [ChainCircuits.atFee, u, D.w.1, uu, UInt64.toNat_ofNat']; omega
theorem cls_eq {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') (e : n.cls = n'.cls) : m.psi = m'.psi ∧ m.rcm = m'.rcm := by
  rw [← (nm_kn c.d.ok c.sim.p h).1, ← (nm_kn c.d.ok c.sim.p h').1]; simp only [LeakWd.kn, e, and_self]
theorem id_iff {n m n' m'} (h : NM w s n m) (h' : NM w s n' m') : n.id = n'.id ↔ m = m' := by
  refine ⟨fun e => ?_, fun e => (c.uq.nm _ _ _ _ h h').2 e ▸ rfl⟩
  have k := PassiveNames.id_key c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok h.choose_spec.1) (PassiveNames.ref_sc c.sim.p.ok h'.choose_spec.1) e
  have p : (B0 w s).tw.pkw n = (B0 w s).tw.pkw n' := by
    unfold LeakWd.pkw; rw [← k.2.2.1]; cases q : n.key
    · dsimp only; rw [k.2.2.2 q]
    · rfl
  rw [← (nm_kn c.d.ok c.sim.p h).1, ← (nm_kn c.d.ok c.sim.p h').1]; simp only [LeakWd.kn, p, k.1, k.2.1]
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
    na.chain = n.chain.drop d ∧ d ≤ n.chain.length ∧ (Priv.DeliverySim.ar n).leaves.take (n.chain.length - d) = (Priv.DeliverySim.ar na).leaves := by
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
    simp only [hGap] at this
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
variable (accts roles w s) in
/-- form f names what transaction x makes and spends, as far as honest names go -/
structure FX (ns : List (Name (cD lt P two Kc))) (f : Form) (x : Exec (cD lt P two Kc)) : Prop where
  tag : ∀ i, .cm i ∈ tags f → (∃ (j : Nat) (z : _), i = 2 * j + 1 ∧ ns[j]? = some z ∧ z.nid ∈ x.made.map (·.1)) ∨ ∃ k m, NM w s k m ∧ k.id = i ∧ m.cm oo ∈ x.made.map (·.1)
  sp : ∀ a ∈ f.p.acts, a.spend = true → a.n.key = none ∨ ∃ m ∈ x.mv.ins, NM w s a.n m
  ins : ∀ m ∈ x.mv.ins, acctOf (cD lt P two Kc) EE (Note.pk m) = none ∨ ∃ a ∈ f.p.acts, a.spend = true ∧ NM w s a.n m
theorem FX.mono (x : DeliverySim.Ext w s τ v s' τ') {a b} (o : PostAnswers.NX a b) {f y} (h : FX accts roles w s a f y) : FX accts roles v s' b f y :=
  ⟨fun i m => (h.tag i m).imp (fun ⟨j, z, p, q, r⟩ => let ⟨u, t, e, _⟩ := o.1 j z q; ⟨j, u, p, t, e ▸ r⟩) fun ⟨k, n, a, b⟩ => ⟨k, n, x.nm _ _ a, b⟩, fun a m q => (h.sp a m q).imp_right fun ⟨n, a, b⟩ => ⟨n, a, x.nm _ _ b⟩,
    fun n m => (h.ins n m).imp_right fun ⟨a, b, d, e⟩ => ⟨a, b, d, x.nm _ _ e⟩⟩
variable (accts roles w s) in
def Blks : Prop := ∀ a n, w.nodes[a]? = some n → (∀ f ∈ (s.t.node a).fs, ∃ x ∈ fresh n, x.epoch = (s.t.node a).ep ∧ FX accts roles w s w.names f x) ∧
  ∀ x ∈ fresh n, ∃ f ∈ (s.t.node a).fs, FX accts roles w s w.names f x
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem got_nm {n m} (h : NM w s n m) (o : n.cls % 4 = 3) : m ∈ (show List (Note Term) from w.got) ∧ ∃ j z, n.id = 2 * j + 1 ∧ w.names[j]? = some z ∧ z.nid = m.cm oo := by
  obtain ⟨y, my, rfl⟩ := PassiveNames.sc_adv c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok h.choose_spec.1) o; obtain ⟨i, a⟩ := List.getElem?_of_mem my
  obtain ⟨m0, b, ⟨z, z1, z2, _⟩, ⟨_, _, e⟩, _⟩ := all2_at c.gi.at_ i y a
  cases (c.uq.nm _ _ _ _ ⟨.got i, PassiveNames.ref_got.2 ⟨y, a, rfl⟩, b⟩ h).1 rfl
  exact ⟨List.mem_of_getElem? b, _, z, congrArg AllowedLeakage.Note.id e, z1, z2⟩
theorem tag_cm {f x k m} (F : FX accts roles w s w.names f x) (q : NM w s k m) (t : .cm k.id ∈ tags f) : m.cm oo ∈ x.made.map (·.1) := by
  rcases F.tag _ t with ⟨j, z, i, e, mk⟩ | ⟨_, _, u, i, mk⟩
  · obtain ⟨_, j', z', i', e', o⟩ := c.got_nm q ((PassiveNames.sc_v c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok q.choose_spec.1)).2.2.1 (by omega))
    obtain rfl : j = j' := by omega
    cases e.symm.trans e'; exact o ▸ mk
  · cases (c.id_iff u q).1 i; exact mk
theorem cok {a : Nat} {n} (h : w.nodes[a]? = some n) (X) : ∃ D Z pl, X ⊆ D ∧
    Safe.COk box (slot c.dl c.d) (SigOk EE w) D (Priv.DeliverySim.ar n).leaves (Priv.DeliverySim.ar n).views Z ∧ n.exec = Z.map (Safe.ex oo P HH _ pl) := by
  obtain ⟨Z, pl, H, e, k⟩ := Safe.node_ok (N := slot c.dl c.d) (cx c.d _) (List.subset_append_left _ X) c.inv (List.mem_of_getElem? h)
  exact ⟨_, Z, pl, List.subset_append_right .., by rw [k.arch.2.1, k.arch.2.2]; exact H, e⟩
/-- the form of a plan names a transaction on the plan's id -/
theorem fx_plan {r y ns} (cl : Cl w r y) {x : Exec (cD lt P two Kc)} (h : x.mv.ins = y.plan.q.acts true ∧ x.made.Perm ((madeAll _ y.plan x.head.fee).map sv)) (e) :
    FX accts roles w s ns (CoreLeakView.formOf s r e x.head.fee) x := by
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
theorem chain {a : Nat} {n} (h : w.nodes[a]? = some n) : (∀ k ∈ s.t.chain a, ∀ f ∈ k.fs, ∃ x ∈ n.exec, x.epoch = k.ep ∧ FX accts roles w s w.names f x) ∧
    ∀ x ∈ n.exec, ∃ k ∈ s.t.chain a, ∃ f ∈ k.fs, FX accts roles w s w.names f x := by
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
    (∃ l ∈ (Priv.DeliverySim.ar n).leaves, m.cm oo ∈ l) ∧ (s.t.born a k).headD 0 = (Priv.DeliverySim.ar n).born P (m.cm oo) := by
  obtain ⟨e, r, eb⟩ := List.exists_cons_of_ne_nil b
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 (show e ∈ s.t.born a k from eb ▸ .head _)
  obtain ⟨my, t⟩ := List.mem_filter.1 my; obtain ⟨f, mf, t⟩ := List.any_eq_true.1 t
  obtain ⟨x, mx, ep, F⟩ := (c.chain L h).1 y my f mf
  have mk := c.tag_cm F q (List.contains_iff_mem.1 t)
  obtain ⟨D, Z, pl, _, H, ex⟩ := c.cok h []
  have C := cx (lt := lt) c.d D
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (ex ▸ mx)
  rw [(Safe.ex_reads C (H.body z mz).1).2, List.map_map] at mk
  obtain ⟨j, mj, ej⟩ := List.mem_map.1 mk
  have M := (H.body z mz).1.made C mj
  have l0 := List.getElem?_eq_getElem (H.high z mz)
  have in0 : ∃ l ∈ (Priv.DeliverySim.ar n).leaves, m.cm oo ∈ l := ⟨_, List.mem_of_getElem? l0, (H.leaf _ _ l0 _).2 ⟨z, mz, rfl, (show j.cm oo = _ from ej) ▸ M.2.2.2.1⟩⟩
  refine ⟨in0, ?_⟩
  have li := List.findIdx_lt_length.2 (show ∃ l ∈ (Priv.DeliverySim.ar n).leaves, l.contains (m.cm oo) = true by simpa using in0)
  obtain ⟨z', mz', et, lf⟩ := (H.leaf _ _ (List.getElem?_eq_getElem li) _).1 (List.contains_iff_mem.1 (List.findIdx_getElem (w := li)))
  obtain ⟨j', mj', ej'⟩ := (H.body z' mz').1.leaf C lf ⟨_, M.1, (show j.cm oo = _ from ej).symm⟩
  have M' := (H.body z' mz').1.made C mj'
  cases H.psi C mz mz' mj mj' (C.cm M.1 M'.1 ((show j.cm oo = _ from ej).trans ej'.symm)).2.1
  rw [eb, Arch.born, ← et, ← M'.2.1, M.2.1]; exact ep.symm
theorem dead {a : Nat} {n k m p} (h : w.nodes[a]? = some n) (q : NM w s k m) (e : k.key = some p) (z : CoreLeakView.spent s a k = true) :
    (Priv.DeliverySim.ar n).live oo P HH (mkA lt P p m) = false := by
  simp only [CoreLeakView.spent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z
  obtain ⟨y, my, f, mf, t, mt, ⟨t1, t2⟩, t3⟩ := z
  obtain ⟨x, mx, _, F⟩ := (c.chain L h).1 y my f mf
  obtain ⟨m', mm, u⟩ := (F.sp t mt t1).resolve_left (by rw [t2, e]; nofun)
  have s := c.cls_eq u q t3
  obtain ⟨D, Z, pl, oc, H, ex⟩ := c.cok h (Safe.openC oo (pak oo box (.seed p.1) p.2) m')
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 (ex ▸ mx); obtain ⟨j, mj, rfl⟩ := List.mem_map.1 mm
  obtain ⟨o, mo, _, eo⟩ := H.spent_shows (cx c.d D) oc ((c.key_pk u (t2.trans e)).2.trans (c.pk_T ..).symm) mz mj (Safe.note_cm (List.mem_filter.1 mj).2).symm
  refine Bool.eq_false_iff.2 fun l => (c.node h).1.live.1 l o mo (eo.trans ?_)
  simp only [mkA, PK.mkk, s.1, s.2]
theorem free {a : Nat} {n k m p} (h : w.nodes[a]? = some n) (q : NM w s k m) (e : k.key = some p) (b : ∃ l ∈ (Priv.DeliverySim.ar n).leaves, m.cm oo ∈ l)
    (z : CoreLeakView.spent s a k = false) (j) : ∀ y ∈ ChainCircuits.shown (ChainCircuits.acts (Priv.DeliverySim.ar n).views), y.2 ≠ nfOf P (ChainCircuits.val oo) (mkA lt P p m) j := fun y my t => by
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
    prove oo P HH (Priv.DeliverySim.ar n) (nkOf oo EE x.p) x.plan [] fee (n.chain.length - d) = some (k, st) ∧ ∀ tab ss,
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
  have up : ∀ {u m}, NM w s u m → s.t.born a u ≠ [] → ∃ l ∈ (Priv.DeliverySim.ar n).leaves, m.cm oo ∈ l := fun nm bn =>
    let ⟨y, my, q⟩ := (c.born L ta nm bn).1; ⟨y, List.mem_of_mem_take (lv ▸ my), q⟩
  have ln := (c.sim.k.node tip n t).2.1.len
  obtain ⟨an, e⟩ : ∃ an, (Priv.DeliverySim.ar n).ancs[n.chain.length - d]? = some an := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have sm := (A.small hP (A.spec.anc.le e)).2
  obtain ⟨ws, hw, hR⟩ := A.wits (Au := box) (sig := []) (fee := fee) hP c.law b.ok e
    (fun y m q => by obtain ⟨u, _, nm, _, _, _, bn⟩ := sp y m q; rw [lv]; exact (c.born L ta nm bn).1)
    (fun y m q j lj => by obtain ⟨u, k, nm, k1, k2, sn, bn⟩ := sp y m q; rw [k2]; exact fun z => c.free L t nm k1 (up nm bn) sn _ _ z rfl)
    (fun k ex q => hGap_cap two (by rw [psOf_length, q]; have := chunk_le P all k; omega) (c.x_cap t (Nat.sub_le ..)))
    hx
    (b.fee.2.1 ▸ hf) (box_sig ..) (run_wide A.spec.run)
  have en := (A.spec.anc.opn _ an e).1
  rw [← en] at hR
  refine ⟨_, _, ?_, fun tab ss sg => let k := b.ok.version hP hw _ fee EE w tab an.n hR sg; ⟨_, k.1, k.2.1⟩⟩
  refine Option.bind_eq_some_iff.2 ⟨an, e, (proveWith_eq ..).trans (Option.map_eq_some_iff.2 ⟨ws, Option.filter_eq_some_iff.2 ⟨hw, ?_⟩, rfl⟩)⟩
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true ?_, b.ok.live hw fun y m q => ?_⟩,
    (vOk_iff _ _ _ box).2 fun k y m => (hR k y m).1⟩
  · exact Nat.lt_of_le_of_lt (b.fee.2.1 ▸ hf) (UInt64.toNat_lt_size _)
  · obtain ⟨u, k, nm, k1, k2, sn, bn⟩ := sp y m q
    rw [k2]; exact A.live.2 fun z mz => c.free L t nm k1 (up nm bn) sn _ (z.1, z.2.1) (List.mem_flatMap.2 ⟨z, mz, .head _⟩)
theorem of_prove (bn : ∀ y ∈ (s.t.plan r).q.acts, y.spend = true → s.t.born a y.n ≠ []) {y} (e : prove oo P HH (Priv.DeliverySim.ar n) (nkOf oo EE x.p) x.plan [] fee (n.chain.length - d) = some y) :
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
end LedgerRules.Criterion.DeliveryRuns
