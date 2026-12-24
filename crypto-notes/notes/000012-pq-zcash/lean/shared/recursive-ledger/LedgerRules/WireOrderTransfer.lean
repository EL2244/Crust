import LedgerRules.WireOrderSim
set_option linter.unusedSectionVars false
/-! PrivOn for the wire-order core from PrivOn for the games' core. -/
namespace LedgerRules.Criterion.PlanWorlds.WireOrder
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr instKeysDesignS kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {u v : KP P Hs accts roles} {p q : SP P Hs accts roles}
theorem Pair.ins (a : Pair u p) : LR (TI u.lt P) (u.ms.map Move.input) (p.ms.map Move.input) :=
  LR.map (Q := fun m n => TI u.lt P m.input n.input) ⟨a.len.1.symm, a.inp⟩ fun _ _ => id
instance : Keys (designSH P Hs) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_lr a.ins ti_nm]
theorem kind {j e} (l : j < u.ms.length) (y : u.x[j]? = some e) : Kind (inp u j) e (ent u j) := by
  obtain ⟨x, m, z, e', a⟩ := at_of l
  cases y.symm.trans a.ev.1
  obtain ⟨e0, d, p1, p2, c⟩ := (step_nx (run_inv a.pre) a.step).cs
  cases p1.symm.trans a.ev.2.1; cases p2.symm.trans a.view.1
  rw [Kind, inp_at a.mv, tag_eq']; generalize ent u j = d at c
  cases c with
  | other _ _ _ _ _ b t3 t4 q =>
    refine ⟨iff_of_false (fun h => ?_) t3, iff_of_false (fun h => ?_) t4, fun _ => b⟩ <;> cases e <;>
      first | (cases h; done) | (cases q; done) | (rename_i hon _ _ _ _; cases hon <;> first | (cases h; done) | cases q)
  | _ => exact ⟨by simp [kd, mtag], by simp [kd, mtag], nofun⟩
variable (a : Pair u p) (b : Pair v q) {i x s x' s'} (m : LR (TI u.lt P) x s) (m' : LR (TI v.lt P) x' s')
include a b m m'
theorem seen_tr {S} (o : OrdPair u.lt v.lt (C2 S)) : PR (C2 S) (u.seen i x) (v.seen i x') ↔ PR (C2 S) (p.seen i s) (q.seen i s') := by
  have A := a.ins.app m; have B := b.ins.app m'
  simp only [Play.seen, pr_cons, pr_list, a.lt, b.lt]
  rw [← lr_tr A.1 B.1 fun j _ _ _ _ c d e f => ti_iff (A.2 j _ _ c d) (B.2 j _ _ e f)]
  refine and_congr_right fun r => lr_rev.trans (Iff.trans (lr_tr (by simp [a.len.2, lens.2]) (by simp [b.len.2, lens.2]) fun j _ _ _ _ c0 d0 e0 f0 => ?_) lr_rev.symm)
  obtain ⟨_, c, rfl⟩ := rev_get c0; obtain ⟨_, d, rfl⟩ := rev_get d0; obtain ⟨_, e, rfl⟩ := rev_get e0; obtain ⟨_, f, rfl⟩ := rev_get f0
  have g : ∀ {u : KP P Hs accts roles} {y}, u.w.view.reverse[j]? = some y → y = ent u j ∧ j < u.ms.length ∧ ∃ e, u.x[j]? = some e := fun {u y} c =>
    have l : j < u.ms.length := by simpa [lens.2] using (List.getElem?_eq_some_iff.1 c).1
    ⟨by rw [ent, List.getD_eq_getElem?_getD, c]; rfl, l, _, List.getElem?_eq_getElem (lens.1 ▸ l)⟩
  obtain ⟨rfl, l, _, y⟩ := g c; obtain ⟨rfl, l', _, y'⟩ := g e
  have t := a.ent j _ _ y d; have t' := b.ent j _ _ y' f
  exact te_any v.ord o t t' (kind l y) (kind l' y') (r.2 j _ _ (by rw [List.getElem?_append_left (by simpa using l), RigidPlain.inp_get l])
    (by rw [List.getElem?_append_left (by simpa using l'), RigidPlain.inp_get l']))
theorem oeq_tr : OEq u.lt v.lt (u.seen i x) (v.seen i x') ↔ OEq p.lt q.lt (p.seen i s) (q.seen i s') := by
  rw [a.lt, b.lt]
  exact ⟨fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).1 ((oeq_pr e).mono fun _ _ _ _ => .base)),
    fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).2 ((oeq_pr e).mono fun _ _ _ _ => .base))⟩
omit a b m m'
/-- alike plays have equal frames in one core iff in the other -/
theorem frame_tr (a : Pair u p) (b : Pair v q) {i} (e : OEq u.lt v.lt (u.seen i) (v.seen i)) : u.seen i = v.seen i ↔ p.seen i = q.seen i := by
  have dg : ∀ {d d' : Doc Term}, d = d' → ∀ x y, C2 (Z d d') x y → x = y := fun z _ _ y => c2_eq (y.mono fun _ _ m => .base (by
    rw [← z] at m; obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    have := List.getElem?_zip_eq_some.1 m; exact Option.some.inj (this.1.symm.trans this.2)))
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  exact ⟨fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq,
    fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq⟩
variable (sim : Sim P Hs) {ok : Ords} {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_S (h : PrivAtO (designH P Hs) ok mde B L accts roles) : PrivAtO (designSH P Hs) ok mde B L accts roles := by
  intro p q kp kq g g' l
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.lt ▸ kp) (b.lt ▸ kq) g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, kr, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    obtain ⟨r', d⟩ := (sim accts roles).2 r
    exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.good ▸ x2, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
  · obtain ⟨n0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, t1, y1, z1⟩ := b.adm m1 f1
    rw [← z0, ← z1]
    exact Bc n0 n1 (List.all_eq_true.2 fun y m => List.all_eq_true.1 wf y (List.mem_append.2 ((List.mem_append.1 m).imp (ti_sub t0 y) (ti_sub t1 y)))) y0 y1
      ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
theorem count_S (h : CountAtO (designH P Hs) ok mde B L accts roles) : CountAtO (designSH P Hs) ok mde B L accts roles := by
  intro p q kp kq g g' l e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
  have : ∀ d, ∃ d', FrO ok mde B L p p d → FrO ok mde B L p q d' ∧ ∃ (r w : KP P Hs accts roles) (r' w' : SP P Hs accts roles),
      Pair r r' ∧ Pair w w' ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ FrO ok mde B L u u (r.seen 0) ∧
      OEq u.lt r.lt (u.seen 0) (r.seen 0) ∧ OEq u.lt w.lt (u.seen 0) (w.seen 0) := fun d => by
    refine (Classical.em _).elim (fun ⟨r', kr, x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨r, c⟩ := (sim accts roles).1 r'
    have x4 := (oeq_tr a c lr_nil lr_nil).2 x4
    have fr : FrO ok mde B L u u (r.seen 0) := ⟨r, c.lt ▸ kr, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, x4, rfl⟩
    obtain ⟨w, kw, y1, y2, y3, y4, y5⟩ := f1 _ fr
    obtain ⟨w', k⟩ := (sim accts roles).2 w
    exact ⟨_, fun _ => ⟨⟨w', k.lt ▸ kw, k.ev.2.1.trans (y1.trans b.ev.2.1.symm), k.good ▸ y2, by rw [b.ev.1, k.ev.1]; exact y3,
      (oeq_tr a k lr_nil lr_nil).1 y4, rfl⟩, r, w, r', w', c, k, x5, rfl, y5, fr, x4, y4⟩⟩
  obtain ⟨F, k⟩ := Classical.axiomOfChoice this
  refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
  exact (frame_tr a1 b1 (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
    (((frame_tr a2 b2 (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
theorem whole_S (h : WholeAtO (designH P Hs) ok mde B L accts roles) : WholeAtO (designSH P Hs) ok mde B L accts roles := by
  intro p q kp kq g g' l n i i'
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have nl : ∀ {u : KP P Hs accts roles} {p}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun {u p} a i m h => by
    obtain ⟨k, h⟩ := List.mem_iff_getElem?.1 h
    have z := List.getElem?_eq_getElem (a.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1 : k < p.ms.length)
    have t := a.inp k _ _ h z; rw [i _ (List.mem_of_getElem? z)] at t; generalize m.input = d at t; cases t; rfl
  obtain ⟨r, kr, x1, x2, x3⟩ := h u v (a.lt ▸ kp) (b.lt ▸ kq) g g' l (a.len.1.symm.trans (n.trans b.len.1)) (nl a i) (nl b i')
  obtain ⟨r', d⟩ := (sim accts roles).2 r
  exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.PlanWorlds.WireOrder
/-! Oblivious and Admit for the wire-order core. -/
namespace LedgerRules.Criterion.PlanWorlds.WireOrder
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr instKeysDesignS kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch TwoOrders
variable {P : Par} {Hs : Hist} {Ok : OrdC} (sim : Sim P Hs)
include sim
theorem admit_S (h : Admit (designH P Hs)) : Admit (designSH P Hs) := by
  intro accts roles p q g g' m0 m1 wf f0 f1 e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  obtain ⟨n0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, t1, y1, z1⟩ := b.adm m1 f1
  rw [← z0, ← z1]
  exact h _ _ u v (a.ev.1 ▸ g) (b.ev.1 ▸ g') n0 n1 (List.all_eq_true.2 fun y m => List.all_eq_true.1 wf y (List.mem_append.2 ((List.mem_append.1 m).imp (ti_sub t0 y) (ti_sub t1 y)))) y0 y1
    ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
theorem obl_S {ok} (h : ObliviousO (designH P Hs) ok) : ObliviousO (designSH P Hs) ok := by
  intro accts roles p q kp kq g ac s e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  have e0 := (oeq_tr a b lr_nil lr_nil).2 e
  have s0 := (frame_tr a b e0).2 s
  obtain ⟨x, w⟩ := h _ _ u v (a.lt ▸ kp) (b.lt ▸ kq) (a.good ▸ g) (a.ev.2.1.symm.trans (ac.trans b.ev.2.1)) s0 e0
  refine ⟨a.ev.1.trans (x.trans b.ev.1.symm), ?_⟩
  have n : u.ms.map Move.input = v.ms.map Move.input := by simpa using dlist_inj (Doc.cons.inj s0).1
  have nl : u.ms.length = v.ms.length := by simpa using congrArg List.length n
  have rf : ∀ d : Doc Term, PR (C2 Eq) d d := fun d => by induction d <;> constructor <;> first | assumption | exact .base rfl
  have t : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
    cases u : Term.lt a b <;> cases v : Term.lt b a <;> simp; exact Term.slt_total a b u v⟩
  rw [← List.reverse_inj, ← List.map_reverse, ← List.map_reverse] at w ⊢
  refine List.ext_getElem (by simp [a.len.2, b.len.2, nl]) fun j l l' => ?_
  simp only [List.length_map] at l l'
  have lj : j < u.ms.length := by simpa [a.len.2] using l
  have y := List.getElem?_eq_getElem (lens.1 ▸ lj : j < u.x.length)
  have en : (ent u j).wire Term.lt = (ent v j).wire Term.lt := by
    have := congrArg (·[j]?) w
    simp only [List.getElem?_map] at this
    rw [ent, ent, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    revert this; cases u.w.view.reverse[j]? <;> cases v.w.view.reverse[j]? <;> simp
  rw [List.getElem_map, List.getElem_map]
  refine (((te_iff (S := Eq) t (fun _ _ _ _ c d => by rw [c2_eq c, c2_eq d]) (te_re (a.ent j _ _ y (List.getElem?_eq_getElem l)))
    (te_re (b.ent j _ _ (x ▸ y) (List.getElem?_eq_getElem l'))) rfl ?_).1 (en ▸ rf _)).mono fun _ _ _ _ => c2_eq).eq
  rw [inp, inp, n]; exact rf _
end LedgerRules.Criterion.PlanWorlds.WireOrder
