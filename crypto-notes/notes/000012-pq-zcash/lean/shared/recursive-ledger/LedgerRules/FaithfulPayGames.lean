import LedgerRules.ParameterFloors
import LedgerRules.PlanDisplay
import LedgerRules.SafeMeets
/-! Games faithful, pay and stateless, for the recursive design. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {mde : Mode} {E : Env W}
  {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)}

/-- the disk is empty, so there is one disk: no hypothesis at all -/
theorem disk_zero {p d} (h : d ∈ diskIds w p) : d = 0 := by
  have := List.all_eq_true.1 (List.mem_filter.1 h).2
  cases d with
  | zero => rfl
  | succ d => exact absurd rfl (bne_iff_ne.1 (this 0 (by simp)))
theorem no_stateless : win mde E w .stateless = false := win_false fun t n _ => by
  rw [Bool.eq_false_iff]
  simp only [winAt, ne_eq, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, Bool.and_eq_true]
  rintro (((⟨a, _, x, _, d, _, h⟩ | ⟨y, _, d, m, h⟩) | ⟨y, _, d, m, h⟩) | ⟨_, y, _, h⟩)
  · exact h rfl
  · exact h (by rw [disk_zero m])
  · exact h (by rw [disk_zero m])
  · cases h

/-- a plan's pack is one body of that plan -/
theorem pack_body (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee, (arch o P Hs ch).ancs[n]? = some an ∧
      x.plan.wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = [(x.plan.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)] := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨y, pr, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  exact ⟨tx, _, _, an, ws, fee, a1, a2, (congrArg Prod.fst q).symm.trans a3⟩
theorem faithful (hP : P.Ok) (i : Inv E w G) : Faithful E w where
  plan r x h c := let ⟨_, _, _, _, _, _, _, _, b⟩ := plan_built hP i h
    ⟨_, _, b.sign hP rfl, b.shows hP (plan_outs hP i h c)⟩
  pack k m r x a h := by
    obtain ⟨t, _, _, _, _, _, _, _, e⟩ := pack_body i m a h
    rw [e, plan_txid i h t]; rfl
theorem no_faithful (hP : P.Ok) (i : Inv E w G) : win mde E w .faithful = false := LedgerRules.no_faithful (faithful hP i)

theorem dedup_nodup {α} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.length ≤ l.length ∧ (l.eraseDups.length = l.length → l.Nodup) := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      have f := List.length_filter_le (fun b => !b == a) l
      have := ih _ (h ▸ Nat.lt_succ_of_le f) (l.filter fun b => !b == a) rfl
      rw [List.eraseDups_cons, ← h]; simp only [List.length_cons]
      refine ⟨by omega, fun e => ?_⟩
      have g := List.length_filter_eq_length_iff.1 (show (l.filter fun b => !b == a).length = l.length by omega)
      have n := this.2 (by omega)
      rw [List.filter_eq_self.2 g] at n
      exact List.nodup_cons.2 ⟨fun m => by simpa using g a m, n⟩
/-- calls that open the inputs of refused requests -/
def payC (w : World (core o P Hs low)) : List (Safe.Call W) :=
  w.refused.flatMap fun y => y.2.ins.flatMap fun z => [noteC o z.2, (DomainTagNumber.k, [z.2.rcm, z.2.pk])]
/-- accounts have distinct payment keys (half of game key) -/
def PkInj (c : Core W) (E : Env W) : Prop := ∀ a ∈ E.accts, ∀ b ∈ E.accts, pkOf c E a = pkOf c E b → a = b
theorem note_inj {D} (c : NC o.H (zero o) D) (num : NumInj o) {n m : Note W} (a : [noteC o n, (DomainTagNumber.k, [n.rcm, n.pk])] ⊆ D)
    (b : [noteC o m, (DomainTagNumber.k, [m.rcm, m.pk])] ⊆ D) (e : n.cm o = m.cm o) : n = m := by
  simp only [List.cons_subset] at a b
  have h := (c.args a.1 b.1 e).2
  simp only [List.cons.injEq] at h
  have k := (c.args a.2.1 b.2.1 h.1).2
  have v := num.n h.2.2.1
  cases n; cases m; simp_all
theorem sumO_nat (l : List (W × Nat × W)) : sumO l = ((l.map (·.2.1)).sum : Nat) := by
  unfold sumO; induction l <;> simp [*]
theorem sweep_acc {c : Core W} {w : World c} {a m t d n only} (hn : w.nodes[t]? = some n) (h : sweep E w a m t d only = true) :
    (c.accept (keys c E a.1) (diskOf w a.1 d).1 n.chain (inboxAt w a.1 n) (a, m)).1 = true := by
  cases e : (c.accept (keys c E a.1) (diskOf w a.1 d).1 n.chain (inboxAt w a.1 n) (a, m)).1
  · simp [sweep, hn, e, guard, failure] at h
  · rfl
theorem shuffled_perm {c : Core W} {q : Req c.Note W} {ord} (sh : Shuffled q ord) : ord.Perm (.range (q.ins.length + q.outs.length)) :=
  ((List.subperm_of_subset List.nodup_range fun j mj => sh.2 j (sh.1 ▸ List.mem_range.1 mj)).perm_of_length_le (by simp [sh.1])).symm
theorem life_lt (hP : P.Ok) {n : Node (core o P Hs low)} (lv : nextEpoch _ n + 1 < (core o P Hs low).maxEpoch) :
    (n.chain.length - 1) / P.E < 2 ^ 62 := by
  have lv : n.chain.length / P.E + 1 < min (Hs.cap + 1) (2 ^ (P.dH - P.lgE) - 2) := lv
  have : 2 ^ (P.dH - P.lgE) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by have := hP.d.2; omega)
  have : (n.chain.length - 1) / P.E ≤ n.chain.length / P.E := Nat.div_le_div_right (by omega)
  omega
theorem no_pay [Flo P Hs] (hP : P.Ok) (hw : P.win.toNat < 2 ^ 63) (num : NumInj o) (pk : PkInj (core o P Hs low) E) (i : Inv E w G) {D}
    (c : NC o.H (zero o) D) (cs : payC w ⊆ D) : win mde E w .pay = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨fa, t, n, hn, h⟩ := win_at h
  obtain ⟨cp, lv⟩ := fair_cap (mde := mde) (w := w) Flo.floors fa
  simp only [winAt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at h
  obtain ⟨⟨u, q⟩, m, ⟨⟨⟨⟨⟨⟨⟨rfl, rt⟩, _⟩, _⟩, _⟩, _⟩, bal⟩, dd⟩, sw⟩ := h
  obtain ⟨n', p, dk, co, hn', fu, _, ev, no⟩ := i.refused _ m
  cases hn.symm.trans hn'
  obtain ⟨k1, km, ex, v⟩ := cp q ev
  have fp := funded_pk hP i fu
  have cz : ∀ z ∈ q.ins, [noteC o z.2, (DomainTagNumber.k, [z.2.rcm, z.2.pk])] ⊆ D :=
    fun z mz y my => cs (List.mem_flatMap.2 ⟨_, m, List.mem_flatMap.2 ⟨z, mz, my⟩⟩)
  have lv := life_lt hP (lv n (List.mem_of_getElem? hn))
  have so := sumO_nat q.outs
  have bal : sumV (q.ins.map (·.2)) = sumO q.outs + q.pub + q.cap := bal
  have v : q.pub.natAbs + q.cap + (q.outs.map (·.2.1)).sum ≤ P.MAX.toNat := v
  have km : q.memo.length ≤ 32768 := km
  have k0 : 0 < q.ins.length + q.outs.length := by
    rcases rt with r | ⟨_, r⟩ <;> have := List.length_pos_iff.2 (List.isEmpty_eq_false_iff.1 r) <;> simp only at this <;> omega
  have nd : (q.ins.map (·.2.cm o)).Nodup := by
    refine List.pairwise_map.2 (((dedup_nodup q.ins).2 dd).imp_of_mem fun {a b} ma mb ne e => ne ?_)
    have e := note_inj c num (cz a ma) (cz b mb) e
    obtain ⟨a1, a2, a3⟩ := fp a ma; obtain ⟨b1, b2, b3⟩ := fp b mb
    refine Prod.ext (pk _ a1 _ b1 ?_) e
    show (ksOf o E a.1.1 a.1).pk o P = (ksOf o E b.1.1 b.1).pk o P
    rw [a2, b2, ← a3, ← b3, e]
  have li : ∀ y ∈ q.ins, (arch o P Hs n.chain).live o P Hs ((ksOf o E p y.1).mkk o P y.2) = true := fun y my => by
    obtain ⟨rfl, _⟩ := fu y my
    have a : accept o P Hs (arch o P Hs n.chain) (ksOf o E y.1.1 y.1) y.2 = true :=
      sweep_acc hn (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sw y my)).2
    simp only [accept, hP.on, Bool.false_or, Bool.and_eq_true] at a
    exact a.2
  obtain ⟨pl, pt, jn⟩ := part_some (E := E) (p := p) (ch := n.chain) (q := q) (low := low) (dk := dk) (co := co) hP (draft_some ⟨k0, k1⟩
    (by show _ + sumO q.outs + _ = sumV (q.ins.map (·.2)); omega) ⟨by omega, by show _ + sumO q.outs ≤ _; omega⟩ nd li (by omega)
    (Nat.lt_of_le_of_lt (Nat.add_lt_add lv hw) (by decide)) ⟨by omega, by omega⟩ (rt.imp List.isEmpty_eq_false_iff.1 (·.1)))
  obtain ⟨ord, sh, e⟩ := no _ pt
  have := jn ord (shuffled_perm sh); rw [e] at this; cases this
/-- calls behind the payment keys -/
def acctC (o : Ops W) (E : Env W) : List (Safe.Call W) := E.accts.flatMap fun a => let k := ksOf o E a.1 a
  [(DomainTagNumber.pk, [k.hd o, o.H DomainTagNumber.nk [k.nk]]), (DomainTagNumber.ow, [k.au, k.bl]), (DomainTagNumber.key, [key o (E.seed a.1) 4 0, o.num (1 : Nat), o.num a.2]),
   (DomainTagNumber.key, [E.seed a.1, o.num (4 : Nat), o.num (0 : Nat)])]
/-- key indices have distinct words -/
def IdxInj (o : Ops W) (E : Env W) : Prop := ∀ a ∈ E.accts, ∀ b ∈ E.accts, o.num a.2 = o.num b.2 → a.2 = b.2
theorem pkInj (hP : P.Ok) (sd : SeedInj E) (ix : IdxInj o E) {D} (c : NC o.H (zero o) D)
    (cs : acctC o E ⊆ D) : PkInj (core o P Hs low) E := fun a ma b mb e => by
  have ca := fun y my => cs (a := y) (List.mem_flatMap.2 ⟨a, ma, my⟩)
  have cb := fun y my => cs (a := y) (List.mem_flatMap.2 ⟨b, mb, my⟩)
  have e : (ksOf o E a.1 a).pk o P = (ksOf o E b.1 b).pk o P := e
  simp only [PK.pk, ChainCircuits.u_on o hP.on] at e
  have e1 := List.cons.inj (c.args (ca _ (.head _)) (cb _ (.head _)) e).2
  have e2 := List.cons.inj (c.args (ca _ (.tail _ (.head _))) (cb _ (.tail _ (.head _))) e1.1).2
  have e3 := List.cons.inj (c.args (ca _ (.tail _ (.tail _ (.head _)))) (cb _ (.tail _ (.tail _ (.head _)))) (List.cons.inj e2.2).1).2
  have e4 := List.cons.inj (c.args (ca _ (.tail _ (.tail _ (.tail _ (.head _))))) (cb _ (.tail _ (.tail _ (.tail _ (.head _))))) e3.1).2
  exact Prod.ext (sd a ma b mb e4.1) (ix a ma b mb (List.cons.inj (List.cons.inj e3.2).2).1)

/-! End forms. -/
omit [DecidableEq W] in
theorem zero_num : zero o = o.num 0 := rfl
variable {two : Bool} {R : Nat}
theorem meets_stateless : MeetsNC (design P two R) mde .stateless fun _ _ _ _ _ => [] :=
  fun _ _ _ _ _ _ _ _ _ => no_stateless
theorem meets_faithful (hP : P.Ok) : MeetsNC (design P two R) mde .faithful fun _ _ _ _ _ => [] :=
  fun _ _ _ _ _ _ _ r _ => no_faithful hP (run_inv r)
theorem run_pay [Flo P Hs] (hP : P.Ok) (hw : P.win.toNat < 2 ^ 63) (k : EnvOk o E) (ix : IdxInj o E) {ms}
    (r : LedgerRules.run E (World.start (core o P Hs low)) ms = some w) (c : NC o.H (o.num 0) (acctC o E ++ payC w)) :
    win mde E w .pay = false :=
  no_pay hP hw k.num (pkInj hP k.seed ix c (List.subset_append_left ..)) (run_inv r) c (List.subset_append_right ..)
theorem idxInj_sym {lt E} : IdxInj (symOps lt) E := fun _ _ _ _ e => by injection e with h; exact Int.ofNat_inj.1 h
theorem meets_pay (hP : P.Ok) (hw : P.win.toNat < 2 ^ 63) [Flo P (hGap P two R)] : LedgerRules.Solo (design P two R) mde .pay :=
  fun lt _ _ _ _ t r => run_pay hP hw (envOk_sym t) idxInj_sym r (nc_sym lt _)
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.meets_stateless
#print axioms LedgerRules.ChainCircuits.meets_faithful
#print axioms LedgerRules.ChainCircuits.run_pay
#print axioms LedgerRules.ChainCircuits.meets_pay
