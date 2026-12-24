import Refine.GlazeLasting.Statement.Check
import Refine.GlazeLasting.Proof.Check.Columns
import Refine.GlazeLasting.Proof.Use.Ring
import Refine.MoulinCore.Proof.Secret
/-! # The weights of a call -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Moulin (secret_deref secret_deref_mut secret_new)

theorem fp_dot (a b : Slice U64) {u v : List F} (ha : Holding a.val u) (hb : Holding b.val v) (e : u.length = v.length) (few : u.length < 2 ^ 32) :
    moulin_core.field.Fp.dot a b ⦃ r => Word r (inner u v) ⦄ := by
  have la := held_length ha
  have lb := held_length hb
  have ok {l : List U64} {w : List F} (h : Holding l w) : (∀ x ∈ l, Moulin.FpOk x) ∧ l.map Moulin.fpOf = w := by
    have := held_iff.1 h
    clear h
    induction this with
    | nil => simp
    | cons p _ ih => simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, p.okp.2, ih.2, and_true]; exact ⟨p.okp.1, ih.1⟩
  refine spec_mono (Moulin.fp_dot_spec' a b (ok ha).1 (ok hb).1 (by omega)) fun r h => .ofp ⟨h.1, ?_⟩
  rw [h.2, Moulin.dotOf, (ok ha).2, (ok hb).2, la, lb, ← e, min_self, inner]
  exact sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]; rfl

variable [Arith.Laws]
theorem lifted_loop (phi : alloc.vec.Vec I64) (n : Usize) (h : phi.val.length = n.val) (g : alloc.vec.Vec zq.Zq) (hg : g.val = []) :
    check.Session.call_loop0_loop0 ⟨0#usize, n⟩ phi g ⦃ r => AreZ r.val ((phi.val.map (·.val)).map Int.cast) ⦄ := by
  unfold check.Session.call_loop0_loop0
  refine index_loop _ (fun k r => AreZ r.val (((phi.val.take k).map (·.val)).map Int.cast)) _ _ _ _ (by simp) (by simpa [hg] using AreZ.empty) ?_ ?_
  · intro i it it' y hi e t
    have hi' : i.val < phi.val.length := by omega
    have : y.val.length = i.val := by simpa [hi'.le] using t.length
    simp only [check.Session.call_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at phi i hi']
    step as ⟨z, hz⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, List.take_succ_eq_append_getElem hi', List.map_append, List.map_append]
    exact t.push hz
  · intro it it' y e t
    simp only [check.Session.call_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [← h, List.take_length] at t⟩

theorem negated_loop (b : alloc.vec.Vec zq.Zq) {v} (h : AreZ b.val v) :
    check.Session.call_loop0_loop1 ⟨0#usize, alloc.vec.Vec.len b⟩ b ⦃ r => AreZ r.val (v.map (-·)) ⦄ := by
  have e0 := h.length
  unfold check.Session.call_loop0_loop1
  refine index_loop _ (fun k r => AreZ r.val ((List.range v.length).map fun i => if i < k then -v[i]! else v[i]!)) _ _ _ _ (by simp) (h.congr ?_) ?_ ?_
  · exact List.ext_getElem (by simp) fun i h1 h2 => by simp [h1]
  · intro i it it' y hi e t
    have hi' : i.val < v.length := by simpa [e0] using hi
    have hy : i.val < y.val.length := by simpa [t.length] using hi'
    have := t.get hy
    rw [range_at _ hi', if_neg (by omega)] at this
    simp only [check.Session.call_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vec_at y i hy, vec_mut y i hy]
    refine spec_bind (Arith.Laws.neg this) fun z hz => (spec_ok _).2 ⟨_, rfl, (set_z t hz i).congr ?_⟩
    rw [range_set]
    refine List.map_congr_left fun j _ => ?_
    rw [Function.update_apply]
    split_ifs <;> first | omega | simp_all
  · intro it it' y e t
    simp only [check.Session.call_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, t.congr (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
    have : i < v.length := by simpa using h2
    simp [e0, this]

/-- The weights of lane l on the fresh values, from the start of their row. -/
def row (a n l : ℕ) (beta : List ZQ) : List ZQ :=
  .replicate (a % 12) 0 ++ (List.range n).map (if · = l then 1 else 0) ++ (List.range n).map fun m => (timesX^[m] beta)[l]!
theorem row_loop (s : session.Session) (a l : Usize) (p : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) {beta} (hp : PowersAre p.val beta)
    (hn : beta.length = s.plan.lanes.val) (five : beta.length ≤ 5) (hl : l.val < beta.length) (v : alloc.vec.Vec zq.Zq)
    (hv : AreZ v.val ((List.replicate (a.val % 12 + 2 * beta.length) 0).set (a.val % 12 + l.val) 1)) :
    check.Session.call_loop0_loop2 s ⟨0#usize, s.plan.lanes⟩ a p l v ⦃ r => AreZ r.val (row a.val beta.length l.val beta) ⦄ := by
  have := hp.1
  have := width_val
  unfold check.Session.call_loop0_loop2
  refine index_loop _ (fun k r => AreZ r.val ((List.range (a.val % 12 + 2 * beta.length)).map fun i =>
    if a.val % 12 + beta.length ≤ i ∧ i < a.val % 12 + beta.length + k then (timesX^[i - (a.val % 12 + beta.length)] beta)[l.val]!
    else if i = a.val % 12 + l.val then 1 else 0)) _ _ _ _ (by simp) (hv.congr ?_) ?_ ?_
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_set, List.getElem_replicate, List.getElem_map, List.getElem_range, UScalar.ofNatCore_val_eq]
    split_ifs <;> first | rfl | omega
  · intro i it it' y hi e t
    have hi' : i.val < p.val.length := by omega
    have u := hp.2 i.val (by omega)
    rw [getElem!_pos p.val _ hi'] at u
    have lu : l.val < p.val[i.val].val.length := by rw [u.length, powers_length]; exact hl
    have ly : y.val.length = a.val % 12 + 2 * beta.length := by simpa using t.length
    simp only [check.Session.call_loop0_loop2.body, e, bind_tc_ok, uncurry_apply_pair, vec_at p i hi', vec_at _ l lu]
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    have e2 : j2.val = a.val % 12 + beta.length + i.val := by rw [hj2, hj1, hj, hn]; simp
    simp only [vec_mut' y j2 (by omega), bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, (set_z t (u.get lu) j2).congr ?_⟩
    rw [range_set]
    refine List.map_congr_left fun k _ => ?_
    rw [Function.update_apply, e2]
    split_ifs <;> first | rfl | omega | (subst_vars; simp)
  · intro it it' y e t
    simp only [check.Session.call_loop0_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, t.congr (List.ext_getElem (by simp [row]; omega) fun i h1 h2 => ?_)⟩
    have : i < a.val % 12 + 2 * beta.length := by simpa using h1
    simp only [row, List.getElem_map, List.getElem_range, List.getElem_append, List.length_append, List.length_replicate, List.length_map,
      List.length_range, List.getElem_replicate, ← hn]
    split_ifs <;> first | rfl | omega

variable [Ext] [Code.Laws] [Ring.Slots] {R} [Ring.Laws R]
theorem call_loop {s σ} (h : SessionIs s σ) (ready : 2 ≤ σ.stage) (n a : Usize) (hn : n.val = σ.plan.n) {w : ℕ → List F} (W : alloc.vec.Vec (alloc.vec.Vec U64))
    (hW : List.Forall₂ (fun v w => Holding v.val w) W.val ((List.range σ.plan.lanes).map w)) (lw : ∀ l, (w l).length = σ.plan.n)
    (p : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) {beta} (hp : PowersAre p.val beta) (lb : beta.length = σ.plan.lanes)
    (pads : Slice zq.Zq) {both} (hb : AreZ pads.val both) (l2 : both.length = 2 * σ.plan.lanes) (own keyed : alloc.vec.Vec zq.Zq) (e1 : own.val = [])
    (e2 : keyed.val = []) (cl : alloc.vec.Vec U64) {t : ℕ → F} (ht : Holding cl.val ((List.range σ.plan.lanes).map t)) :
    check.Session.call_loop0 s ⟨0#usize, s.plan.lanes⟩ s.vectors s.keyed s.rest s.slots n a W p pads (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) own cl keyed ⦃ r =>
      let lane := List.range σ.plan.lanes; let phi l : List ZQ := (Ring.functional (w l)).map Int.cast
      List.Forall₂ IsGrouped r.1.val (lane.map fun l => Code.encode ((R.adjoint 32 σ.a (phi l)).map (-·))) ∧
      (∀ l < σ.plan.lanes, (R.adjoint 32 σ.a (phi l)).length = 8192) ∧
      List.Forall₂ IsTable r.2.1.val (lane.map fun l => Code.encode (row a.val σ.plan.lanes l beta)) ∧
      AreZ r.2.2.1.val (lane.map fun l => joined beta both l + inner (phi l) σ.rest) ∧
      Holding r.2.2.2.1.val (lane.map fun l => t l - inner (w l) σ.slots) ∧ AreZ r.2.2.2.2.val (lane.map fun l => inner (phi l) σ.keyed) ⦄ := by
  have el : s.plan.lanes.val = σ.plan.lanes := by rw [← h.plan]; rfl
  have fit := h.fine.plan
  have five : σ.plan.lanes ≤ 5 := by rcases fit.2.2.2.2 with c | c <;> omega
  have lr : σ.rest.length = σ.plan.n := by have := h.fine.keys; rw [if_neg (by omega)] at this; exact this.2.2
  have lW : W.val.length = σ.plan.lanes := by simpa using hW.length_eq
  have := width_val
  unfold check.Session.call_loop0
  refine index_loop _ (fun k r => let lane := List.range k; let phi l : List ZQ := (Ring.functional (w l)).map Int.cast
      List.Forall₂ IsGrouped r.1.val (lane.map fun l => Code.encode ((R.adjoint 32 σ.a (phi l)).map (-·))) ∧
      (∀ l < k, (R.adjoint 32 σ.a (phi l)).length = 8192) ∧
      List.Forall₂ IsTable r.2.1.val (lane.map fun l => Code.encode (row a.val σ.plan.lanes l beta)) ∧
      AreZ r.2.2.1.val (lane.map fun l => joined beta both l + inner (phi l) σ.rest) ∧
      Holding r.2.2.2.1.val ((List.range σ.plan.lanes).map fun l => if l < k then t l - inner (w l) σ.slots else t l) ∧
      AreZ r.2.2.2.2.val (lane.map fun l => inner (phi l) σ.keyed)) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simp, by simpa [e1] using AreZ.empty, by simpa using ht, by simpa [e2] using AreZ.empty⟩ ?_ ?_
  · rintro i it it' ⟨v1, v2, o, c, k⟩ hi e ⟨h1, h0, h2, h3, h4, h5⟩
    dsimp only at h1 h0 h2 h3 h4 h5
    have hi' : i.val < W.val.length := by omega
    have hw := rel_get hW hi'
    rw [range_at _ (by omega)] at hw
    have lc : i.val < c.val.length := by rw [held_length h4]; simp; omega
    have hc := held_get h4 lc
    rw [range_at _ (by omega), if_neg (by omega)] at hc
    have n1 : v1.val.length = i.val := by simpa using h1.length_eq
    have n2 : v2.val.length = i.val := by simpa using h2.length_eq
    have n3 : o.val.length = i.val := by simpa using h3.length
    have n5 : k.val.length = i.val := by simpa using h5.length
    simp only [check.Session.call_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at W i hi', secret_deref, secret_deref_mut, vec_at c i lc, vec_mut c i lc]
    refine spec_bind (Ring.Slots.functional _ (w i.val) (by simpa using hw) (by rw [lw]; exact fit.2.1) (by rw [lw]; have := fit.2.2.1; omega)) fun phi hphi => ?_
    have lphi : phi.val.length = n.val := by simpa [Ring.functional_length, lw, hn] using congrArg List.length hphi
    refine spec_bind (lifted_loop phi n lphi _ rfl) fun g hg => ?_
    rw [hphi] at hg
    have lg : g.val.length = σ.plan.n := by simpa [Ring.functional_length, lw] using hg.length
    have dot {x : alloc.vec.Vec zq.Zq} {u} (hx : AreZ x.val u) (lx : u.length = σ.plan.n) :
        zq.dot g.deref x.deref ⦃ r => IsZ r (inner ((Ring.functional (w i.val)).map Int.cast) u) ⦄ := by
      have := hx.length
      refine spec_mono (Arith.Laws.dot g.deref x.deref (by simpa using hg) (by simpa using hx) (by simp; omega) (by have := fit.2.2.1; simp; omega)) fun r hr => ?_
      simpa [inner, lg, Ring.functional_length, lw] using hr
    refine spec_bind (dot h.residues.2.1 h.fine.lasting.2.1) fun z hz => ?_
    refine spec_bind (MoulinUnaided.secret_push _ _ _ (by scalar_tac)) fun k1 hk1 => ?_
    refine spec_bind (joined_spec _ (by simpa using hp) pads hb (by omega) i (by omega)) fun z1 hz1 => ?_
    refine spec_bind (dot h.residues.2.2.1 lr) fun z2 hz2 => spec_bind (Arith.Laws.add hz1 hz2) fun z3 hz3 => ?_
    refine spec_bind (MoulinUnaided.secret_push _ _ _ (by scalar_tac)) fun o1 ho1 => ?_
    refine spec_bind (fp_dot _ _ (by simpa using hw) (by simpa using h.slots.1) (by rw [lw, h.fine.lasting.2.2.1]) (by rw [lw]; have := fit.2.2.1; omega)) fun f1 hf1 => ?_
    refine spec_bind (MoulinUnaided.fp_sub hc hf1) fun f2 hf2 => ?_
    refine spec_bind (Ring.Laws.adjoint _ 32 σ.a g.deref _ h.vectors (by simpa using hg)
      (by simp [Ring.functional_length, lw, h.fine.vectors])) fun b hb => ?_
    have lb' := hb.1.length.symm.trans hb.2
    refine spec_bind (negated_loop b hb.1) fun b1 hb1 => ?_
    refine spec_bind (Code.Laws.grouped _ _ (by simpa using hb1) (by simp [lb'])) fun g2 hg2 => ?_
    step as ⟨v11, e11⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ (zclone _)) fun fr hfr => ?_
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have e3 : i3.val = a.val % 12 + 2 * beta.length := by rw [hi3, hi2, hi1, lb, el]; simp
    have e5 : i5.val = a.val % 12 + i.val := by rw [hi5, hi4]; simp
    simp only [vec_mut' fr i5 (by rw [hfr.1]; simp; omega), bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (row_loop s a i p hp (by omega) (by omega) (by omega) _ (e3 ▸ e5 ▸ set_z (hfr.1 ▸ AreZ.replicate isZ_zero _) isZ_one i5)) fun f hf => ?_
    refine spec_bind (Code.Laws.encode _ _ (by simpa using hf) (by simp [row]; omega)) fun tb htb => ?_
    step as ⟨v12, e12⟩
    refine ⟨_, rfl, ?_⟩
    simp only [range_map_succ, e11, e12, ho1, hk1, alloc.vec.Vec.set_val_eq]
    refine ⟨rel_push h1 hg2, fun l hl => ?_, rel_push h2 (lb ▸ htb), h3.push hz3, ?_, h5.push hz⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with c | rfl
      exacts [h0 l c, lb']
    · have := held_set h4 i.val hf2
      rw [range_set] at this
      convert this using 2
      funext j
      rw [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; rfl)
  · rintro it it' ⟨v1, v2, o, c, k⟩ e ⟨h1, h0, h2, h3, h4, h5⟩
    simp only [check.Session.call_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [el] at h1 h0 h2 h3 h4 h5
    refine ⟨_, rfl, h1, h0, h2, h3, ?_, h5⟩
    convert h4 using 1
    exact List.map_congr_left fun l hl => (if_pos (List.mem_range.1 hl)).symm
end Refine.GlazeLasting.Check
