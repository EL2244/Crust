import Refine.GyreHelpedBatch.Proof.LevelsBase
import Refine.GyreHelpedBatch.Proof.Coin
import Refine.GyreHelpedBatch.Statement.Pack
import GyreHelped.Engine.Proof.Check.Field
import GyreHelped.Engine.Proof.Key.Products
/-! # The test of form -/
noncomputable section
namespace Refine.GyreHelpedBatch.Forms
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open Refine.GyreHelped.Hand (nats_at nats_len strings_at)

theorem throughPts_at {M : ℕ} (v : Fin M → Fq) (x : Fq) : (throughPts v).eval x = ∑ a, helperWeight univ a x * v a := by
  simp only [throughPts, helperWeight, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, prod_mul_distrib]
  exact sum_congr rfl fun a _ => by ring
variable [Wide]
omit [Wide] in
theorem column_step {M : ℕ} {L : Fin M → List Fq} {e : ℕ} (col : alloc.vec.Vec U32) (a : Usize) (ha : a.val < M) (y : U32)
    (hy : Is y ((L ⟨a.val, ha⟩).getD e 0)) (h : col.val.length = M ∧ ∀ b : Fin M, b.val < a.val → Is col.val[b.val]! ((L b).getD e 0)) :
    (col.set a y).val.length = M ∧ ∀ b : Fin M, b.val < a.val + 1 → Is (col.set a y).val[b.val]! ((L b).getD e 0) := by
  refine ⟨by simp [h.1], fun b hb => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, get_set (by omega)]
  split_ifs with d
  · rwa [show b = ⟨a.val, ha⟩ from Fin.ext d]
  · exact h.2 b (by omega)
theorem test_spec (hR : Reads) {geo M h} (hg : IsGeometry geo ⟨M, h, 1⟩) (l : Usize) (h1 : 1 ≤ l.val) (hl : l.val ≤ 128)
    (lists : Slice (alloc.vec.Vec U32)) {L : Fin M → List Fq} (hL : Rows lists.val (ofFn L)) (h32 : ∀ a, (L a).length = 32)
    (w : Slice (alloc.vec.Vec U32)) (hw : Rows w.val (ofFn fun s : Fin l => ofFn fun a : Fin M => helperWeight univ a (lanePt s))) :
    levels.test geo lists l w ⦃ r =>
      r = if ¬ FormFits h l L then .Err .Degree else if Key.LaneTest [l] (polysOf M 32 L) then .Ok () else .Err .Lane ⦄ := by
  have := Wide.max
  have sz : geo.m.val = M ∧ geo.h.val = h := by have := hg.shape; simp [nats] at this; exact ⟨this.1, this.2.1⟩
  have hM : h < M ∧ M ≤ 128 := by obtain ⟨⟨_, _, c, _⟩, _, f⟩ := hg.valid; simp [Geometry.D₀] at c f; omega
  have bl : levels.BLIND.val = 16 := by simp [levels.BLIND]
  have ll : lists.val.length = M := by simpa using hL.length
  have wl : w.val.length = l.val := by simpa using hw.length
  have tl : geo.to_lanes.val.length = 1 := by simpa using hg.toLanes.length
  have cell (a : Usize) (ha : a.val < M) (v : alloc.vec.Vec U32) (hv : v = lists.val[a.val]!) (k : Usize) (hk : k.val < 32) :
      v.index_usize k ⦃ y => Is y ((L ⟨a.val, ha⟩).getD k.val 0) ⦄ := by
    have row : Holds v.val (L ⟨a.val, ha⟩) := hv ▸ hL.ofFn_get ⟨a.val, ha⟩
    have := row.length
    rw [h32] at this
    exact spec_mono (vec_get v k (by omega)) fun y hy => hy ▸ row.getD (by omega)
  have c0 (col : alloc.vec.Vec U32) (hc : col.val.length = M) (e : Usize) (he : e.val < 16) :
      levels.test_loop0_loop0 ⟨0#usize, geo.m⟩ lists col e ⦃ r => Holds r.val (ofFn fun a => (L a).getD e.val 0) ⦄ := by
    unfold levels.test_loop0_loop0
    refine index_loop _ (fun k (x : alloc.vec.Vec U32) => x.val.length = M ∧ ∀ b : Fin M, b.val < k → Is x.val[b.val]! ((L b).getD e.val 0))
      _ _ _ _ (by simp) ⟨hc, by simp⟩ ?_ ?_
    · intro a it it' x ha en g
      have := g.1
      simp only [levels.test_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index,
        alloc.vec.Vec.index_slice_index]
      step with slice_get lists a (by omega) as ⟨v, hv⟩
      step with cell a (by omega) v hv e (by omega) as ⟨y, hy⟩
      step as ⟨_, back, _, hback⟩
      exact ⟨_, rfl, hback ▸ column_step x a (by omega) y hy g⟩
    · intro it it' x en g
      simp only [levels.test_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, holds_ofFn g.1 fun b => g.2 b (by have := b.2; omega)⟩
  have c1 (col : alloc.vec.Vec U32) (hc : col.val.length = M) (e : Usize) (he : e.val < 16) :
      levels.test_loop0_loop1 ⟨0#usize, geo.m⟩ lists col e ⦃ r => Holds r.val (ofFn fun a => (L a).getD (16 + e.val) 0) ⦄ := by
    unfold levels.test_loop0_loop1
    refine index_loop _ (fun k (x : alloc.vec.Vec U32) => x.val.length = M ∧
      ∀ b : Fin M, b.val < k → Is x.val[b.val]! ((L b).getD (16 + e.val) 0)) _ _ _ _ (by simp) ⟨hc, by simp⟩ ?_ ?_
    · intro a it it' x ha en g
      have := g.1
      simp only [levels.test_loop0_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index,
        alloc.vec.Vec.index_slice_index]
      step with slice_get lists a (by omega) as ⟨v, hv⟩
      step as ⟨k, hk⟩
      step with cell a (by omega) v hv k (by omega) as ⟨y, hy⟩
      step as ⟨_, back, _, hback⟩
      exact ⟨_, rfl, hback ▸ column_step x a (by omega) y (by rwa [show k.val = 16 + e.val by omega] at hy) g⟩
    · intro it it' x en g
      simp only [levels.test_loop0_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, holds_ofFn g.1 fun b => g.2 b (by have := b.2; omega)⟩
  have c2 (col : alloc.vec.Vec U32) {v : Fin M → Fq} (hc : Holds col.val (ofFn v)) (b : Bool) (z : U32) {x} (hz : Is z x) :
      levels.test_loop0_loop2 ⟨0#usize, l⟩ w col b z ⦃ r => r = true ↔ b = true ∧
        ∀ s, (0#usize).val ≤ s → s < l.val → (throughPts v).eval (-(s : Fq)) = x ⦄ := by
    unfold levels.test_loop0_loop2
    refine all_loop _ _ _ _ _ (by simp) ?_ ?_
    · intro s it it' r _ hs en
      simp only [levels.test_loop0_loop2.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      step with slice_get w s (by omega) as ⟨row, hrow⟩
      step with dot_ofFn row.deref col.deref (by rw [deref_val, hrow]; exact hw.ofFn_get ⟨s.val, hs⟩) (by rwa [deref_val]) as ⟨y, hy⟩
      rw [← throughPts_at] at hy
      have q : y = z ↔ (throughPts v).eval (-(s.val : Fq)) = x :=
        ⟨fun k => by rw [← hz.cast, ← k, hy.cast]; rfl, fun k => UScalar.eq_of_val_eq (by rw [hz, ← k]; exact hy)⟩
      split
      · rename_i d
        exact (spec_ok _).2 ⟨_, rfl, by simpa using fun _ k => by simp [q.2 k] at d⟩
      · rename_i d
        exact (spec_ok _).2 ⟨_, rfl, by simp [q.1 (UScalar.eq_of_val_eq (by simpa using d))]⟩
    · intro it it' r en
      simp [levels.test_loop0_loop2.body, en]
  unfold levels.test levels.test_loop0
  step as ⟨col, hcol⟩
  refine WP.spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U32 × Bool × Bool) => x.1.val.length = M ∧
      (x.2.1 = true ↔ ∀ e < k, FitsOn univ h (fun a => (L a).getD e 0) ∧ FitsOn univ (l + h - 1) fun a => (L a).getD (16 + e) 0) ∧
      (x.2.2 = true ↔ ∀ e < k, ∀ s < l.val, (throughPts fun a => (L a).getD (16 + e) 0).eval (-(s : Fq)) =
        (throughPts fun a => (L a).getD e 0).eval 0))
    (fun r : Bool × Bool => (r.1 = true ↔ FormFits h l L) ∧ (r.2 = true ↔ Key.LaneTest [l] (polysOf M 32 L))) _ _ _ (by simp)
    ⟨by simp [hcol, sz.1], by simp, by simp⟩ ?_ ?_) ?_
  · rintro e it it' ⟨x, d, n⟩ he en ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [levels.test_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with c0 x g1 e (by omega) as ⟨x1, f1⟩
    have a1 : (if d = true then pack.Geometry.fits geo x1.deref geo.h else ok false) ⦃ r =>
        r = true ↔ d = true ∧ FitsOn univ h fun a => (L a).getD e.val 0 ⦄ := by
      split
      · rename_i k
        exact spec_mono (((hR geo _ hg).1 x1.deref _ (by rwa [deref_val])).2 geo.h (by omega)) fun r hr => by rw [hr, sz.2]; simp [k]
      · rename_i k
        exact (spec_ok _).2 (by simp [k])
    step with a1 as ⟨d1, hd1⟩
    step with vec_get geo.to_lanes 0#usize (by simp [tl]) as ⟨row, hrow⟩
    step with dot_ofFn row.deref x1.deref (by rw [deref_val, hrow]; exact hg.toLanes.ofFn_get (0 : Fin 1)) (by rwa [deref_val]) as ⟨z, hz⟩
    rw [← throughPts_at, show lanePt (0 : Fin 1) = 0 by simp [lanePt]] at hz
    step with c1 x1 (by simpa using f1.length) e (by omega) as ⟨x2, f2⟩
    have a2 : (if d1 = true then do
        let i2 ← l + geo.h
        let i3 ← i2 - 1#usize
        pack.Geometry.fits geo x2.deref i3 else ok false) ⦃ r =>
        r = true ↔ d1 = true ∧ FitsOn univ (l + h - 1) fun a => (L a).getD (16 + e.val) 0 ⦄ := by
      split
      · rename_i k
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        exact spec_mono (((hR geo _ hg).1 x2.deref _ (by rwa [deref_val])).2 i3 (by omega)) fun r hr => by
          rw [hr, show i3.val = l.val + h - 1 by omega]; simp [k]
      · rename_i k
        exact (spec_ok _).2 (by simp [k])
    step with a2 as ⟨d2, hd2⟩
    step with c2 x2 f2 n z hz as ⟨n', hn⟩
    refine ⟨_, rfl, by simpa using f2.length, ?_, ?_⟩ <;> dsimp only
    · rw [hd2, hd1, g2, Nat.forall_lt_succ_right, and_assoc]
    · rw [hn, g3, Nat.forall_lt_succ_right]; simp
  · rintro it it' ⟨x, d, n⟩ en ⟨_, g2, g3⟩
    simp only [levels.test_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    rw [bl] at g2 g3
    refine (spec_ok _).2 ⟨_, rfl, g2, g3.trans ?_⟩
    have p (i : ℕ) (hi : i < 32) : (polysOf M 32 L).getD i 0 = throughPts fun a => (L a).getD i 0 := by
      rw [polysOf, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    refine forall₂_congr fun e he => ?_
    simp only [List.length_singleton, Nat.lt_one_iff, forall_eq, List.getD_cons_zero, mul_zero, add_zero, p e (by omega), p (16 + e) (by omega)]
  · rintro ⟨d, n⟩ ⟨g1, g2⟩
    simp only [Std.uncurry_apply_pair]
    dsimp only at g1 g2
    rw [← g1, ← g2]
    cases d <;> cases n <;> simp
theorem places_spec {M : ℕ} (m l : Usize) (hm : m.val = M) (hM : M ≤ 128) (hl : l.val ≤ 128) :
    levels.level_places l ⦃ p => levels.to_places m p.slice ⦃ w =>
      Rows w.val (ofFn fun s : Fin l => ofFn fun a : Fin M => helperWeight univ a (lanePt s)) ⦄ ⦄ := by
  have := Wide.max
  unfold levels.level_places levels.level_places_loop levels.to_places levels.to_places_loop
  refine spec_mono (push_loop _ (fun j r => Is r (-(j : Fq))) _ _ rfl ?_ ?_) fun p hp => ?_
  · intro i it it' x hi e hx
    simp only [levels.level_places_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with lane_spec i (by omega) as ⟨y, hy⟩
    step as ⟨x', hx'⟩
    exact ⟨y, x', hy, hx', rfl⟩
  · intro it it' x e
    simp [levels.level_places_loop.body, e]
  refine WP.spec_bind (push_loop _ (fun j r => Is r ((j + 1 : ℕ) : Fq)) _ _ rfl ?_ ?_) fun n hn => ?_
  · intro i it it' x hi e hx
    simp only [levels.to_places_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with point_spec i (by omega) as ⟨y, hy⟩
    step as ⟨x', hx'⟩
    exact ⟨y, x', hy, hx', rfl⟩
  · intro it it' x e
    simp [levels.to_places_loop.body, e]
  refine spec_mono (weights_at (Deal.helper_inj (M := M) (by omega)) (List.nodup_finRange M) (by simp [GyreHelped.Small]; omega)
    (y := ofFn (lanePt (κ := l))) n.deref p.slice ?_ (holds_ofFn hp.1 fun s => hp.2 s s.2) (by simp [GyreHelped.Small]; omega)) fun w hw => ?_
  · rw [deref_val, ← List.ofFn_eq_map]
    exact holds_ofFn (hn.1.trans hm) fun a => hn.2 a (hm ▸ a.2)
  · simp only [List.map_ofFn, Function.comp_def, ← List.ofFn_eq_map] at hw
    simp only [← List.toFinset_finRange]
    exact hw

/-! ## The two combinations -/
omit [Wide] in
theorem pairs_get {x y : List Fq} (h : x.length = y.length) (c : ℕ) :
    ((x.zip y).flatMap fun p => [p.1, p.2]).length = 2 * x.length ∧ ((x.zip y).flatMap fun p => [p.1, p.2]).getD (2 * c) 0 = x.getD c 0 ∧
      ((x.zip y).flatMap fun p => [p.1, p.2]).getD (2 * c + 1) 0 = y.getD c 0 := by
  induction x generalizing y c with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    obtain _ | ⟨b, y⟩ := y
    · simp at h
    have ih := fun c => ih (y := y) (by simpa using h) c
    refine ⟨by simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, (ih 0).1, List.length_cons, List.length_nil]; omega, ?_⟩
    cases c with
    | zero => simp
    | succ c => exact (ih c).2
theorem blind_spec {x y : List Fq} (s : Slice U32) (h : x.length = y.length) (hs : Holds s.val ((x.zip y).flatMap fun p => [p.1, p.2]))
    (a : Usize) (ha : a.val + 16 ≤ x.length) (small : a.val < 2 ^ 32) :
    levels.blind_of s a ⦃ u v => IsCoin u (Ext.read (x.getD · 0) a.val) ∧ IsCoin v (Ext.read (y.getD · 0) a.val) ⦄ := by
  have := Wide.max
  have bl : levels.BLIND.val = 16 := by simp [levels.BLIND]
  have ls := hs.length.trans (pairs_get h 0).1
  unfold levels.blind_of levels.blind_of_loop
  refine WP.spec_bind (index_loop _ (fun k (z : Array U32 16#usize × Array U32 16#usize) => ∀ j < k, Is z.1.val[j]! (x.getD (a.val + j) 0) ∧
    Is z.2.val[j]! (y.getD (a.val + j) 0)) (fun z : Array U32 16#usize × Array U32 16#usize => ∀ j < 16, Is z.1.val[j]! (x.getD (a.val + j) 0) ∧
    Is z.2.val[j]! (y.getD (a.val + j) 0)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro e it it' ⟨u, v⟩ he en g
    simp only [levels.blind_of_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step with slice_get s i1 (by omega) as ⟨p, hp⟩
    step as ⟨u', hu⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step with slice_get s i5 (by omega) as ⟨r, hr⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    rw [hu, hv, Array.set_val_eq, Array.set_val_eq, get_set (by simp; omega), get_set (by simp; omega)]
    split_ifs with d
    · subst d
      have p1 := hs.getD (i := i1.val) (by omega)
      have p2 := hs.getD (i := i5.val) (by omega)
      rw [← hp, show i1.val = 2 * (a.val + e.val) by omega, (pairs_get h _).2.1] at p1
      rw [← hr, show i5.val = 2 * (a.val + e.val) + 1 by omega, (pairs_get h _).2.2] at p2
      exact ⟨p1, p2⟩
    · exact g j (by omega)
  · rintro it it' ⟨u, v⟩ en g
    simp only [levels.blind_of_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [bl] at g⟩
  · rintro ⟨u, v⟩ g
    exact (spec_ok _).2 ⟨isCoin_of fun j => (g j j.2).1, isCoin_of fun j => (g j j.2).2⟩
theorem keyed_spec {x y : List Fq} (points : Slice (alloc.vec.Vec U32)) (d n : Usize) (hd : d.val < points.val.length) (h : x.length = y.length)
    (hs : Holds points.val[d.val]!.val ((x.zip y).flatMap fun p => [p.1, p.2])) (hn : n.val ≤ x.length) (small : n.val < 2 ^ 32)
    {c s v p γ S V} {o : ℕ} (hc : IsCoin c γ) (h1 : IsCoin s S) (h2 : IsCoin v V) (h3 : IsCoin p (γ.pow (o + 1))) :
    levels.combination_loop0_loop0 ⟨0#usize, n⟩ c points s v p d ⦃ s' v' p' =>
      IsCoin s' (S + ∑ u ∈ range n.val, (γ.pow (o + u + 1)).scale (x.getD u 0)) ∧
      IsCoin v' (V + ∑ u ∈ range n.val, (γ.pow (o + u + 1)).scale (y.getD u 0)) ∧ IsCoin p' (γ.pow (o + n.val + 1)) ⦄ := by
  have := Wide.max
  have ls := hs.length.trans (pairs_get h 0).1
  unfold levels.combination_loop0_loop0
  refine index_loop _ (fun k (z : extension.Ext 16#usize × extension.Ext 16#usize × extension.Ext 16#usize) =>
    IsCoin z.1 (S + ∑ u ∈ range k, (γ.pow (o + u + 1)).scale (x.getD u 0)) ∧
    IsCoin z.2.1 (V + ∑ u ∈ range k, (γ.pow (o + u + 1)).scale (y.getD u 0)) ∧ IsCoin z.2.2 (γ.pow (o + k + 1))) _ _ _ _ (by simp)
    ⟨by simpa using h1, by simpa using h2, h3⟩ ?_ ?_
  · rintro u it it' ⟨s, v, p⟩ hu en ⟨g1, g2, g3⟩
    simp only [levels.combination_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with slice_get points d hd as ⟨w, hw⟩
    step as ⟨i, hi⟩
    step with vec_get w i (by rw [hw]; omega) as ⟨a, ha⟩
    have p1 := hs.getD (i := i.val) (by omega)
    rw [← hw, ← ha, hi, (pairs_get h _).2.1] at p1
    step with coin_scale g3 p1 as ⟨e, he⟩
    step with coin_plus g1 he as ⟨s', f1⟩
    step with slice_get points d hd as ⟨w', hw'⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with vec_get w' i3 (by rw [hw']; omega) as ⟨b, hb⟩
    have p2 := hs.getD (i := i3.val) (by omega)
    rw [← hw', ← hb, h3, h2, (pairs_get h _).2.2] at p2
    step with coin_scale g3 p2 as ⟨e', he'⟩
    step with coin_plus g2 he' as ⟨v', f2⟩
    step with coin_times g3 hc as ⟨p', f3⟩
    exact ⟨_, rfl, by rwa [sum_range_succ, ← add_assoc], by rwa [sum_range_succ, ← add_assoc], f3⟩
  · rintro it it' ⟨s, v, p⟩ en g
    simp only [levels.combination_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
omit [Wide] in
theorem flat_get (k : Fin 284 → Fin 11 → Fq) : ((ofFn k).flatMap ofFn).length = 3124 ∧ ∀ (e : Fin 284) (c : Fin 11),
    ((ofFn k).flatMap ofFn).getD (e * 11 + c) 0 = k e c := by
  have all : ∀ l ∈ (ofFn k).map ofFn, l.length = 11 := by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact List.length_ofFn
  rw [List.flatMap_def]
  refine ⟨by rw [Key.length_flatten_const 11 _ all, List.length_map, List.length_ofFn], fun e c => ?_⟩
  rw [Key.getD_flatten 11 0 _ all _ _ c.2, List.getD_eq_getElem (d := []) _ (by rw [List.length_map, List.length_ofFn]; exact e.2),
    List.getElem_map, List.getElem_ofFn, getD_ofFn _ _ c.2]
omit [Wide] in
theorem flat_at {N : ℕ} (K : Fin N → Fin 284 → Fin 11 → Fq) (i : Fin N) {u : ℕ} (hu : u < 3124) :
    Key.flat K (3124 * i + u) = ((ofFn (K i)).flatMap ofFn).getD u 0 := by
  have := i.2
  have e := (flat_get (K i)).2 ⟨u / 11, by omega⟩ ⟨u % 11, by omega⟩
  rw [Nat.div_add_mod'] at e
  rw [e, Key.flat, dif_pos (by omega)]
  have f (a : Fin N) (b : Fin 284) (c : Fin 11) (h1 : a.val = i.val) (h2 : b.val = u / 11) (h3 : c.val = u % 11) :
      K a b c = K i ⟨u / 11, by omega⟩ ⟨u % 11, by omega⟩ := by
    obtain rfl := Fin.ext h1
    congr <;> exact Fin.ext ‹_›
  exact f _ _ _ (by simp [finProdFinEquiv, Fin.divNat]; omega) (by simp [finProdFinEquiv, Fin.divNat, Fin.modNat]; omega)
    (by simp [finProdFinEquiv, Fin.modNat]; omega)
/-- The combination over the first k parties, of which those from off on hold keys. -/
def upTo {N M : ℕ} (off : ℕ) (K : Fin N → Fin 284 → Fin 11 → Fq) (B : Fin M → Ext Fq) (γ : Ext Fq) (k : ℕ) : Ext Fq :=
  ∑ a : Fin M, (if a.val < k then B a else 0) + ∑ u ∈ range (3124 * (k - off)), (γ.pow (u + 1)).scale (Key.flat K u)
omit [Wide] in
theorem upTo_succ {N M : ℕ} (shared : Bool) (hs : shared → M = N) (K : Fin N → Fin 284 → Fin 11 → Fq) (B : Fin M → Ext Fq) (γ) {d : ℕ}
    (hd : d < if shared then N else M + N) :
    let off := if shared then 0 else M
    let n := if shared ∨ M ≤ d then 3124 else 0
    let x := dealtBy shared K B d
    x.length = n + (if d < M then 16 else 0) ∧ 3124 * (d + 1 - off) = 3124 * (d - off) + n ∧ upTo off K B γ (d + 1) =
      upTo off K B γ d + ∑ u ∈ range n, (γ.pow (3124 * (d - off) + u + 1)).scale (x.getD u 0) +
        if d < M then Ext.read (x.getD · 0) n else 0 := by
  intro off n x
  have hn : 3124 * (d + 1 - off) = 3124 * (d - off) + n := by
    cases shared <;> simp [off, n] <;> first | omega | (split_ifs <;> omega)
  obtain ⟨y, hy, ey, ex⟩ : ∃ y : List Fq, y.length = n ∧ (∀ u < n, y.getD u 0 = Key.flat K (3124 * (d - off) + u)) ∧
      x = y ++ if h : d < M then ofFn (B ⟨d, h⟩) else [] := by
    refine ⟨_, ?_, ?_, rfl⟩
    · by_cases c : (shared ∨ M ≤ d) ∧ d - (if shared then 0 else M) < N
      · rw [dif_pos c, (flat_get _).1]; exact (if_pos c.1).symm
      · rw [dif_neg c]
        refine (if_neg fun k => c ⟨k, ?_⟩).symm
        cases shared <;> simp at hd k hs ⊢ <;> omega
    · intro u hu
      have k : shared ∨ M ≤ d := by by_contra k; simp only [n, if_neg k] at hu; omega
      rw [dif_pos ⟨k, by cases shared <;> simp at hd k hs ⊢ <;> omega⟩, ← flat_at _ _ (by simpa only [n, if_pos k] using hu)]
  refine ⟨by rw [ex, List.length_append, hy]; split_ifs <;> simp, hn, ?_⟩
  unfold upTo
  have four (A A' S T T' R : Ext Fq) (h1 : A' = A + R) (h2 : T = T') : A' + (S + T) = A + S + T' + R := by rw [h1, h2]; abel
  rw [hn, sum_range_add]
  refine four _ _ _ _ _ _ ?_ ?_
  · split_ifs with c
    · rw [← add_sum_erase _ _ (mem_univ ⟨d, c⟩), ← add_sum_erase _ _ (mem_univ (⟨d, c⟩ : Fin M)), if_pos (Nat.lt_succ_self _),
        if_neg (lt_irrefl _), zero_add, add_comm]
      congr 1
      · exact sum_congr rfl fun a ha => if_congr (by have : a.val ≠ d := fun k => ne_of_mem_erase ha (Fin.ext k); omega) rfl rfl
      · funext e
        rw [Ext.read, ex, List.getD_append_right _ _ _ _ (by omega), dif_pos c, hy, Nat.add_sub_cancel_left, getD_ofFn _ _ e.2]
    · rw [add_zero]
      exact sum_congr rfl fun a _ => if_congr (by have := a.2; omega) rfl rfl
  · exact sum_congr rfl fun u hu => by rw [ex, List.getD_append _ _ _ _ (hy ▸ mem_range.1 hu), ey u (mem_range.1 hu)]
theorem combination_spec {N M : ℕ} (shared : Bool) (K K' : Fin N → Fin 284 → Fin 11 → Fq) (B B' : Fin M → Ext Fq) {c γ}
    (points : Slice (alloc.vec.Vec U32)) (keyed : Slice Usize) (blinds : Slice Bool) (hs : shared → M = N) (hc : IsCoin c γ) {n : ℕ}
    (hn : n = if shared then N else M + N)
    (hp : Rows points.val ((List.range n).map fun p => ((dealtBy shared K B p).zip (dealtBy shared K' B' p)).flatMap fun x => [x.1, x.2]))
    (hk : nats keyed.val = (List.range n).map fun p => if shared ∨ M ≤ p then 3124 else 0)
    (hb : blinds.val = (List.range n).map fun p => decide (p < M)) :
    levels.combination c points keyed blinds ⦃ s v => IsCoin s (combine (∑ a, B a) (Key.flat K) (N * 284 * 11) γ) ∧
      IsCoin v (combine (∑ a, B' a) (Key.flat K') (N * 284 * 11) γ) ⦄ := by
  have lp : points.val.length = n := by simpa using hp.length
  have lk : keyed.val.length = n := by simpa [nats] using congrArg List.length hk
  have lb : blinds.val.length = n := by simp [hb]
  generalize hoff : (if shared then 0 else M) = off
  have one : γ.pow (3124 * (0 - off) + 1) = γ := Ext.ev_injective (by simp)
  unfold levels.combination levels.combination_loop0
  refine index_loop _ (fun k (z : extension.Ext 16#usize × extension.Ext 16#usize × extension.Ext 16#usize) =>
    IsCoin z.1 (upTo off K B γ k) ∧ IsCoin z.2.1 (upTo off K' B' γ k) ∧ IsCoin z.2.2 (γ.pow (3124 * (k - off) + 1))) _ _ _ _ (by simp)
    ⟨by simpa [upTo] using coin_zero, by simpa [upTo] using coin_zero, one.symm ▸ hc⟩ ?_ ?_
  · rintro d it it' ⟨s, v, p⟩ hd en ⟨g1, g2, g3⟩
    have hd : d.val < n := by simpa [lp] using hd
    obtain ⟨a1, a2, a3⟩ := upTo_succ shared hs K B γ (hn ▸ hd)
    obtain ⟨b1, -, b3⟩ := upTo_succ shared hs K' B' γ (hn ▸ hd)
    rw [hoff] at a2 a3 b3
    have row := hp.get (i := d.val) (by simpa using hd)
    rw [List.getElem_map, List.getElem_range] at row
    have kd (i : Usize) (hi : i = keyed.val[d.val]!) : i.val = if shared ∨ M ≤ d.val then 3124 else 0 := by
      have := congrArg (·[d.val]?) hk
      simp only [nats, List.getElem?_map, List.getElem?_range hd, List.getElem?_eq_getElem (lk ▸ hd), Option.map_some, Option.some.injEq] at this
      rw [hi, getElem!_pos _ _ (lk ▸ hd), this]
    simp only [levels.combination_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get keyed d (by omega) as ⟨i, hi⟩
    have ei := kd i hi
    step with keyed_spec points d i (by omega) (a1.trans b1.symm) row (by omega) (by rw [ei]; split_ifs <;> omega) hc g1 g2 g3 as ⟨s1, v1, p1, f1, f2, f3⟩
    step with slice_get blinds d (by omega) as ⟨b, eb⟩
    rw [hb, getElem!_pos _ _ (by simpa using hd), List.getElem_map, List.getElem_range] at eb
    rw [ei] at f1 f2 f3
    rw [← a2] at f3
    split
    · rename_i k
      have k : d.val < M := by simpa [eb] using k
      rw [if_pos k] at a1 a3 b3
      step with slice_get points d (by omega) as ⟨w, hw⟩
      step with slice_get keyed d (by omega) as ⟨j, hj⟩
      have ej := kd j hj
      step with blind_spec w.deref (a1.trans (by rw [b1, if_pos k])) (by rw [deref_val, hw]; exact row) j (by omega)
        (by rw [ej]; split_ifs <;> omega) as ⟨x, y, f4, f5⟩
      step with coin_plus f1 f4 as ⟨s2, f6⟩
      step with coin_plus f2 f5 as ⟨v2, f7⟩
      exact ⟨_, rfl, by rw [a3, ← ej]; rwa [← ej] at f6, by rw [b3, ← ej]; rwa [← ej] at f7, f3⟩
    · rename_i k
      have k : ¬ d.val < M := by simpa [eb] using k
      rw [if_neg k, add_zero] at a3 b3
      exact (spec_ok _).2 ⟨_, rfl, a3 ▸ f1, b3 ▸ f2, f3⟩
  · rintro it it' ⟨s, v, p⟩ en ⟨g1, g2, _⟩
    simp only [levels.combination_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    have fin (K : Fin N → Fin 284 → Fin 11 → Fq) (B : Fin M → Ext Fq) :
        upTo off K B γ points.len.val = combine (∑ a, B a) (Key.flat K) (N * 284 * 11) γ := by
      have e : points.len.val = n := by simpa using lp
      have : n - off = N ∧ M ≤ n := by cases shared <;> simp at hn hoff hs <;> omega
      rw [upTo, combine, e, this.1, show 3124 * N = N * 284 * 11 by ring]
      exact congrArg (· + _) (sum_congr rfl fun a _ => if_pos (by have := a.2; omega))
    exact (spec_ok _).2 ⟨_, rfl, fin K B ▸ g1, fin K' B' ▸ g2⟩
theorem testsForms (hR : Reads) : TestsForms := ⟨fun _ _ l shared F _ _ points keyed blinds _ _ hs hc hp hk hb =>
    combination_spec shared F.key (F.keyAt l) F.blind (F.blindAt l) points keyed blinds hs hc rfl hp hk hb,
  fun geo M h l lists L hg h1 hl hL h32 => by
    have hm : geo.m.val = M := by have := hg.shape; simp [nats] at this; exact this.1
    exact WP.spec_bind (places_spec geo.m l hm hg.valid.2.2 hl) fun p hp => WP.spec_bind hp fun w hw =>
      test_spec hR hg l h1 hl lists hL h32 w.slice hw⟩
end Refine.GyreHelpedBatch.Forms
