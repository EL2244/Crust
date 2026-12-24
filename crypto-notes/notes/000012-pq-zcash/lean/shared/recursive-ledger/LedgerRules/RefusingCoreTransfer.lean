import LedgerRules.RefusingCoreSim
set_option linter.unusedSectionVars false
/-! Transfer from the recursive design as the games model it to the recursive design that refuses unsorted blocks. -/
namespace LedgerRules.Criterion.PlanWorlds.WireOrder.RefusingCore
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr instKeysDesignS kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.Criterion.UnseenMerges.RefuseUnsorted hiding Pair Rel SP Sim VT b_tr count_S dn_up door_moves fV frame_tr go instKeysDesignV jk nb next notT oeq_tr ok_of priv_S put_door runs seen_tr sim ti2 up whole_S
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {em : Bool} {accts : List Acct} {roles : List Role} {u v : KP P Hs accts roles} {p q : SP P Hs em accts roles}
theorem Pair.ins (a : Pair u p) : LR (TISort u.lt P em) (u.ms.map Move.input) (p.ms.map Move.input) :=
  LR.map (Q := fun m n => TISort u.lt P em m.input n.input) ⟨a.len.1.symm, a.inp⟩ fun _ _ => id
instance : Keys (designVH P Hs em) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_lr a.ins fun f x s h => h.elim (ti_nm f x s ·.1) fun ⟨_, _, _, _, e, e'⟩ => e ▸ e' ▸ rfl]
variable (a : Pair u p) (b : Pair v q) {i x s x' s'} (m : LR (TISort u.lt P em) x s) (m' : LR (TISort v.lt P em) x' s')
include a b m m'
theorem seen_tr {S} (o : OrdPair u.lt v.lt (C2 S)) : PR (C2 S) (u.seen i x) (v.seen i x') ↔ PR (C2 S) (p.seen i s) (q.seen i s') := by
  have A := a.ins.app m; have B := b.ins.app m'
  simp only [Play.seen, pr_cons, pr_list, a.lt, b.lt]
  rw [← lr_tr A.1 B.1 fun j _ _ _ _ c d e f => ti2_iff o (A.2 j _ _ c d) (B.2 j _ _ e f)]
  refine and_congr_right fun r => lr_rev.trans (Iff.trans (lr_tr (by simp [a.len.2, lens.2]) (by simp [b.len.2, lens.2]) fun j _ _ _ _ c0 d0 e0 f0 => ?_) lr_rev.symm)
  obtain ⟨_, c, rfl⟩ := rev_get c0; obtain ⟨_, d, rfl⟩ := rev_get d0; obtain ⟨_, e, rfl⟩ := rev_get e0; obtain ⟨_, f, rfl⟩ := rev_get f0
  have g : ∀ {u : KP P Hs accts roles} {y}, u.w.view.reverse[j]? = some y → y = ent u j ∧ j < u.ms.length ∧ ∃ e, u.x[j]? = some e := fun {u y} c =>
    have l : j < u.ms.length := by simpa [lens.2] using (List.getElem?_eq_some_iff.1 c).1
    ⟨by rw [ent, List.getD_eq_getElem?_getD, c]; rfl, l, _, List.getElem?_eq_getElem (lens.1 ▸ l)⟩
  obtain ⟨rfl, l, _, y⟩ := g c; obtain ⟨rfl, l', _, y'⟩ := g e
  have t := a.ent j _ _ y d; have t' := b.ent j _ _ y' f
  exact te2_any o v.ord t t' (kind l y) (kind l' y') (r.2 j _ _ (by rw [List.getElem?_append_left (by simpa using l), RigidPlain.inp_get l])
    (by rw [List.getElem?_append_left (by simpa using l'), RigidPlain.inp_get l']))
theorem oeq_tr : OEq u.lt v.lt (u.seen i x) (v.seen i x') ↔ OEq p.lt q.lt (p.seen i s) (q.seen i s') := by
  rw [a.lt, b.lt]
  exact ⟨fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).1 ((oeq_pr e).mono fun _ _ _ _ => .base)),
    fun e => let ⟨_, z, o⟩ := oeq_iff.1 e; oeq_of z o ((seen_tr a b m m' o).2 ((oeq_pr e).mono fun _ _ _ _ => .base))⟩
omit a b m m'
theorem b_tr (a : Pair u p) (b : Pair v q) (h : BAt u v) : BAt p q := by
  intro m0 m1 wf f0 f1 e
  have .cons i _ := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  have o := (oeq_iff.1 e).2.2; have i := i.last; generalize Z _ _ = S at o i; rw [a.lt, b.lt] at o
  rcases a.adm m0 f0 with ⟨n0, t0, y0, z0⟩ | ⟨z0, _, _, t0, y0⟩ <;> rcases b.adm m1 f1 with ⟨n1, t1, y1, z1⟩ | ⟨z1, _, _, t1, y1⟩
  · rw [← z0, ← z1]
    exact h n0 n1 (List.all_eq_true.2 fun y m => (List.mem_append.1 m).elim (ti_wf t0 (fun y m => List.all_eq_true.1 wf y (List.mem_append_left _ m)) y)
      (ti_wf t1 (fun y m => List.all_eq_true.1 wf y (List.mem_append_right _ m)) y)) y0 y1 ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
  · exact nomatch y1.symm.trans (mix4 o u.ord v.ord t0 (.inr (t1 ▸ i)))
  · exact nomatch y0.symm.trans (mix4 (flp o) v.ord u.ord t1 (.inr (t0 ▸ i.c2flip)))
  · rw [z0, z1]
theorem Pair.ok (a : Pair u p) (e : OEq u.lt v.lt (u.seen 0) (v.seen 0)) : ∀ m ∈ v.ms, okF v.lt P em m.input := fun m h => by
  obtain ⟨k, h⟩ := List.mem_iff_getElem?.1 h
  have g := seen_inp ((oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base)
  have z := List.getElem?_eq_getElem (g.1 ▸ (List.getElem?_eq_some_iff.1 (get_map Move.input h)).1 : k < (u.ms.map Move.input).length)
  exact let ⟨_, _, t⟩ := a.ins.get z; okF_tr (oeq_iff.1 e).2.2 u.ord v.ord (oeq_iff.1 e).2.1 t (g.2 k _ _ z (get_map _ h))
/-- alike plays have equal frames in one core iff in the other -/
theorem frame_tr (a : Pair u p) (b : Pair v q) {i} (e : OEq u.lt v.lt (u.seen i) (v.seen i)) : u.seen i = v.seen i ↔ p.seen i = q.seen i := by
  have dg : ∀ {d d' : Doc Term}, d = d' → ∀ x y, C2 (Z d d') x y → x = y := fun z _ _ y => c2_eq (y.mono fun _ _ m => .base (by
    rw [← z] at m; obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    have := List.getElem?_zip_eq_some.1 m; exact Option.some.inj (this.1.symm.trans this.2)))
  have e' := (oeq_tr a b lr_nil lr_nil).1 e; rw [a.lt, b.lt] at e'
  exact ⟨fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e).2.2).1 ((oeq_pr e).mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq,
    fun z => (((seen_tr a b lr_nil lr_nil (oeq_iff.1 e').2.2).2 ((oeq_pr e').mono fun _ _ _ _ => .base)).mono fun _ _ _ _ => dg z _ _).eq⟩
variable (sim : Sim P Hs em) {ok : Ords} {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_S (h : PrivAtO (designH P Hs) ok mde B L accts roles) : PrivAtO (designVH P Hs em) ok mde (fun x => B x && uncut em x) L accts roles := by
  intro p q kp kq g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.lt ▸ kp) (b.lt ▸ kq) g g' l
  refine ⟨fun e => ?_, b_tr a b Bc⟩
  · obtain ⟨r, kr, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2 (a.ok x4)
    exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
theorem count_S (h : CountAtO (designH P Hs) ok mde B L accts roles) : CountAtO (designVH P Hs em) ok mde (fun x => B x && uncut em x) L accts roles := by
  intro p q kp kq g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
  have : ∀ d, ∃ d', FrO ok mde (fun x => B x && uncut em x) L p p d → FrO ok mde (fun x => B x && uncut em x) L p q d' ∧ ∃ (r w : KP P Hs accts roles) (r' w' : SP P Hs em accts roles),
      Pair r r' ∧ Pair w w' ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ FrO ok mde B L u u (r.seen 0) ∧
      OEq u.lt r.lt (u.seen 0) (r.seen 0) ∧ OEq u.lt w.lt (u.seen 0) (w.seen 0) := fun d => by
    refine (Classical.em _).elim (fun ⟨r', kr, x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' o1
    have x4 := (oeq_tr a c lr_nil lr_nil).2 x4
    have fr : FrO ok mde B L u u (r.seen 0) := ⟨r, c.lt ▸ kr, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, x4, rfl⟩
    obtain ⟨w, kw, y1, y2, y3, y4, y5⟩ := f1 _ fr
    have o2 := (one_act (y1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨w', k⟩ := (sim accts roles).2 w o2 (a.ok y4)
    exact ⟨_, fun _ => ⟨⟨w', k.lt ▸ kw, k.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨k.good ▸ y2, k.ev.1 ▸ o2⟩, by rw [b.ev.1, k.ev.1]; exact y3,
      (oeq_tr a k lr_nil lr_nil).1 y4, rfl⟩, r, w, r', w', c, k, x5, rfl, y5, fr, x4, y4⟩⟩
  obtain ⟨F, k⟩ := Classical.axiomOfChoice this
  refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
  exact (frame_tr a1 b1 (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
    (((frame_tr a2 b2 (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
theorem whole_S (h : WholeAtO (designH P Hs) ok mde B L accts roles) : WholeAtO (designVH P Hs em) ok mde (fun x => B x && uncut em x) L accts roles := by
  intro p q kp kq g g' l n i i'
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have nl : ∀ {u : KP P Hs accts roles} {p : SP P Hs em accts roles}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun {u p} a i m h => by
    obtain ⟨k, h⟩ := List.mem_iff_getElem?.1 h
    have z := List.getElem?_eq_getElem (a.len.1 ▸ (List.getElem?_eq_some_iff.1 h).1 : k < p.ms.length)
    have t := a.inp k _ _ h z; rw [i _ (List.mem_of_getElem? z)] at t; generalize m.input = d at t
    rcases t with ⟨t, _⟩ | ⟨_, _, _, _, _, t⟩ <;> cases t; rfl
  obtain ⟨r, kr, x1, x2, x3⟩ := h u v (a.lt ▸ kp) (b.lt ▸ kq) g g' l (a.len.1.symm.trans (n.trans b.len.1)) (nl a i) (nl b i')
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o') (a.ok x3)
  exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.PlanWorlds.WireOrder.RefusingCore
