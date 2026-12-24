import Refine.GlazeJoined.Proof.Commit.Reopen
import Refine.GlazeProof.Proof.Invert
/-! # Values at points and on cosets -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Sized)
open glaze_proof.pcs

theorem add_weighed_spec (out : Fps) (O : List F) (ho : Holds out.val O) (rows : Slice Fps) (count width : Usize) (pw : Slice Fp) {n L G W}
    (hr : Grid rows.val (n * L) width.val G) (hw : Fn pw.val L W) (hc : count.val ≤ n * width.val) (small : n ≤ 64 ∧ L ≤ 64 ∧ O.length + count.val ≤ 2 ^ 20) :
    add_weighed out rows count width pw ⦃ r => Holds r.val (O ++ (List.range count.val).map fun g =>
      ∑ r ∈ range L, W r * G (g / width.val * L + r) (g % width.val)) ⦄ := by
  unfold add_weighed add_weighed_loop
  have := usize_big
  have l1 := hr.1
  have l2 := hw.length
  refine index_loop _ (fun k (x : Fps) => Holds x.val (O ++ (List.range k).map fun g => ∑ r ∈ range L, W r * G (g / width.val * L + r) (g % width.val)))
    _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro g it it' x hg e hx
    have lx : x.val.length = O.length + g.val := by simpa using hx.length
    have pos : 0 < width.val := Nat.pos_of_ne_zero fun z => by simp [z] at hc; omega
    have lt : g.val / width.val < n := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    have up : g.val / width.val * L + L ≤ n * L := by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ lt
    have : n * L ≤ 64 * 64 := Nat.mul_le_mul small.1 small.2.1
    simp only [add_weighed_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i2, e2⟩
    have e2 : i2.val = g.val / width.val * L := by simpa [ei, l2] using e2
    step as ⟨i3, e3⟩
    have := Nat.mod_lt g.val pos
    refine spec_bind (Pₘ := fun y => Canon y ∧ fp y = ∑ r ∈ range L, W r * G (i2.val + r) i3.val) ?_ ?_
    · unfold weighed weighed_loop
      refine index_loop _ (fun k y => Canon y ∧ fp y = ∑ r ∈ range k, W r * G (i2.val + r) i3.val) _ _ _ _ (by simp)
        ⟨Glaze.zero_canon, by simp [Glaze.zero_fp]⟩ ?_ ?_
      · rintro r it it' y hr' e ⟨c0, d0⟩
        have hr' : r.val < L := by simpa [l2] using hr'
        simp only [weighed_loop.body, e, bind_tc_ok]
        step as ⟨f, ef⟩
        step as ⟨j, ej⟩
        step as ⟨v, ev⟩
        have fv := hr.2 j.val (by omega)
        rw [← ev] at fv
        have := fv.length
        step as ⟨f1, e1⟩
        obtain ⟨c1, d1⟩ := hw.get (i := r.val) (by omega)
        obtain ⟨c2, d2⟩ := fv.get (i := i3.val) (by omega)
        rw [← ef] at c1 d1
        rw [← e1] at c2 d2
        step as ⟨m, c3, d3⟩
        step as ⟨s, c4, d4⟩
        exact ⟨s, rfl, c4, by rw [d4, d3, d0, d1, d2, ej, sum_range_succ]⟩
      · intro it it' y e hy
        simp only [weighed_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [l2] using hy⟩
    · rintro y ⟨c, d⟩
      step as ⟨x', ex⟩
      exact ⟨x', rfl, by rw [ex, List.range_succ, List.map_append, ← List.append_assoc]; exact hx.push c (by rw [d, e2, e3])⟩
  · intro it it' x e hx
    simp only [add_weighed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem on_coset_spec (a : Slice Fp) (A : List F) (ha : Holds a.val A) (c z : Fp) (hc : Canon c) (hz : Canon z ∧ IsPrimitiveRoot (fp z) (2 ^ 5))
    (size : Usize) (hs : size.val = 2 ^ 5) : on_coset a c z size ⦃ r => Fn r.val.val 32 fun i => eval A (fp c * fp z ^ i) ⦄ := by
  unfold on_coset on_coset_loop
  have l := ha.length
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone Fp.ZERO size rfl as ⟨v, ev, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift]
  let I (k : ℕ) (x : Fps) : Prop := ∃ g, Fn x.val (2 ^ 5) g ∧ ∀ y : F, y ^ 32 = 1 → ∑ u ∈ range (2 ^ 5), g u * y ^ u = ∑ e ∈ range k, A.getD e 0 * (fp c * y) ^ e
  refine spec_bind (Pₘ := fun x : Z Fps => I A.length x.val) ?_ ?_
  · refine index_loop _ (fun k (x : Z Fps × Fp) => I k x.1.val ∧ Canon x.2 ∧ fp x.2 = fp c ^ k) _ _ _ _ (by simp)
      ⟨⟨0, by dsimp only; rw [ev, hs]; exact Fn.zero _, by simp⟩, Glaze.one_canon, by simp [Glaze.one_fp]⟩ ?_ ?_
    · rintro e it it' ⟨⟨x⟩, ck⟩ he n ⟨⟨g, h1, h2⟩, c0, d0⟩
      have he : e.val < a.val.length := by simpa using he
      have := h1.length
      dsimp only at *
      simp only [on_coset_loop.body, n, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨i, ei⟩
      rw [hs] at ei
      step as ⟨u, back, eu, eb⟩
      step as ⟨f1, e1⟩
      obtain ⟨c1, d1⟩ := h1.get (i := i.val) (by omega)
      rw [← eu] at c1 d1
      have c2 : Canon f1 := e1 ▸ ha.canon he
      step as ⟨f2, c3, d3⟩
      step as ⟨f3, c4, d4⟩
      step as ⟨k1, c5, d5⟩
      refine ⟨(⟨_⟩, k1), rfl, ⟨_, by simp only [eb, alloc.vec.Vec.set_val_eq]; exact h1.set i.val c4 rfl, fun y hy => ?_⟩, c5, by rw [d5, d0, pow_succ]⟩
      have up (u : ℕ) : Function.update g i.val (fp f3) u * y ^ u = g u * y ^ u + if u = i.val then fp f2 * y ^ i.val else 0 := by
        by_cases q : u = i.val
        · rw [q, Function.update_self, if_pos rfl, d4, d1, add_mul]
        · rw [Function.update_of_ne q, if_neg q, add_zero]
      simp only [up, sum_add_distrib, sum_ite_eq', mem_range]
      rw [if_pos (by omega), h2 y hy, sum_range_succ, d3, d0, e1, ha.get he, ei, show 2 ^ 5 = 32 from rfl, ← pow_eq_pow_mod _ hy, mul_pow, mul_assoc]
    · rintro it it' ⟨x, ck⟩ n h
      simp only [on_coset_loop.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [l] using h.1⟩
  · rintro x ⟨g, h1, h2⟩
    step with ntt_fn x.val.slice g 5 (by omega) h1 z hz.1 hz.2 as ⟨r, hr⟩
    exact Fn.congr hr fun i _ => by rw [h2 _ (by rw [← pow_mul, mul_comm, pow_mul, show 32 = 2 ^ 5 from rfl, hz.2.pow_eq_one, one_pow]), eval]
theorem place_of_spec (l : Slice Usize) (j : Usize) : place_of l j ⦃ r => r.val ≤ l.val.length ∧ (∀ h : r.val < l.val.length, l.val[r.val] = j) ∧
    (j ∈ l.val → r.val < l.val.length) ⦄ := by
  unfold place_of place_of_loop
  have := l.len.hBounds
  apply loop.spec_decr_nat (fun x => l.val.length - x.val) (fun x => x.val ≤ l.val.length ∧ ∀ i (h : i < l.val.length), i < x.val → l.val[i] ≠ j)
  · rintro x ⟨h1, h2⟩
    unfold place_of_loop.body
    dsimp only
    split
    · rename_i c
      have c : x.val < l.val.length := by scalar_tac
      step as ⟨y, ey⟩
      split
      · rename_i q
        step as ⟨x1, e1⟩
        refine ⟨by omega, fun i h lt => ?_, by omega⟩
        by_cases z : i = x.val
        · subst z; rw [← ey]; simpa using q
        · exact h2 i h (by omega)
      · rename_i q
        exact (spec_ok _).2 ⟨h1, fun _ => by rw [← ey]; exact UScalar.eq_of_val_eq (by simpa using q), fun _ => c⟩
    · rename_i c
      have c : l.val.length ≤ x.val := by scalar_tac
      refine (spec_ok _).2 ⟨h1, fun h => by omega, fun m => ?_⟩
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
      exact (h2 i hi (by omega) e).elim
  · exact ⟨by simp, by simp⟩

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem evals_spec (b : Batch) (C : ℕ → ℕ → F) (more : List (List F))
    (hm : Grid b.matrix.val S.lines S.across fun i k => C (i / S.layer * S.across + k) (i % S.layer)) (hx : Rows b.extra.val more ∧ Sized more S.lines S.positions)
    (points : Slice Fp) (e : List F) (he : Holds points.val e ∧ e.length = S.points) : b.evals su.shape points ⦃ v m =>
      Holds v.val (e.flatMap fun y => (List.range S.columns).map fun g => ∑ r ∈ range S.layer, y ^ r * C g r) ∧
      Holds m.val (e.flatMap fun y => (List.range S.layers).flatMap fun k => (List.range S.positions).map fun t =>
        ∑ r ∈ range S.layer, y ^ r * (more.getD (k * S.layer + r) []).getD t 0) ⦄ := by
  unfold Batch.evals Batch.evals_loop
  have fs := h.fine.facts
  have := usize_big
  have := fs.layer; have := fs.points; have := fs.fit; have := fs.layers; have := fs.positions; have := fs.across
  have := h.shape.mu; have := h.shape.lp; have vb := h.shape.beta; have vq := h.shape.queries
  have gx := Grid.of_rows hx.1 hx.2
  rw [fs.lines.1] at hm gx
  have lp := he.1.length
  have pq : S.layers * S.positions ≤ 3 * 26 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨layer, vl⟩
  have vl : layer.val = S.layer := by omega
  have lq : points.len.val ≤ 6 := by simp only [Slice.len_val, Slice.length]; omega
  have vn := h.shape.nu
  have m1 : points.len.val * su.shape.nu.val ≤ 6 * 128 := Nat.mul_le_mul lq (by omega)
  have m2 : points.len.val * su.shape.beta.val ≤ 6 * 3 := Nat.mul_le_mul lq (by omega)
  step as ⟨c1, _⟩
  step as ⟨c2, e2⟩
  have m3 : c2.val * su.shape.queries.val ≤ 18 * 26 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨c3, _⟩
  simp only [alloc.vec.Vec.with_capacity]
  generalize hV : (fun y : F => (List.range S.columns).map fun g => ∑ r ∈ range S.layer, y ^ r * C g r) = V
  generalize hW : (fun y : F => (List.range S.layers).flatMap fun k => (List.range S.positions).map fun t =>
    ∑ r ∈ range S.layer, y ^ r * (more.getD (k * S.layer + r) []).getD t 0) = W
  refine index_loop _ (fun k (x : Fps × Fps) => (Holds x.1.val ((e.take k).flatMap V) ∧ x.1.val.length ≤ 128 * k) ∧
    Holds x.2.val ((e.take k).flatMap W) ∧ x.2.val.length ≤ 128 * k) _ _ _ _ (by simp) ⟨⟨.nil, by simp⟩, .nil, by simp⟩ ?_ ?_
  · rintro k it it' ⟨v, m⟩ hk n ⟨⟨h1, l1⟩, h2, l2⟩
    have hk : k.val < points.val.length := by simpa using hk
    dsimp only at *
    simp only [Batch.evals_loop.body, n, bind_tc_ok]
    step as ⟨y, ey⟩
    step with Glaze.Argument.powers_spec y (ey ▸ he.1.canon hk) 0#usize layer as ⟨pw, hp⟩
    have hp : Fn pw.deref.val S.layer (e.getD k.val 0 ^ ·) := by
      rw [deref_val, ← vl]; exact Fn.congr hp fun _ _ => by simp [ey, he.1.get hk]
    step with add_weighed_spec v _ h1 b.matrix.deref su.shape.nu su.shape.nc pw.deref (by rw [deref_val, h.shape.nc]; exact hm) hp
      (by rw [h.shape.nu, h.shape.nc]; omega) ⟨by omega, by omega, by rw [← h1.length, h.shape.nu]; omega⟩ as ⟨v1, a1⟩
    step as ⟨i5, e5⟩
    rw [vb, vq] at e5
    step with add_weighed_spec m _ h2 b.extra.deref i5 su.shape.queries pw.deref (by rw [deref_val, vq]; exact gx) hp
      (by rw [e5, vq]) ⟨by omega, by omega, by rw [← h2.length]; omega⟩ as ⟨m1, a2⟩
    rw [h.shape.nu, h.shape.nc] at a1
    rw [e5, vq] at a2
    have b1 := a1.length
    have b2 := a2.length
    rw [List.length_append, List.length_map, List.length_range, ← h1.length] at b1
    rw [List.length_append, List.length_map, List.length_range, ← h2.length] at b2
    refine ⟨(v1, m1), rfl, ?_, by dsimp only; omega, ?_, by dsimp only; omega⟩ <;>
      rw [Glaze.Argument.take_push e (by omega), List.flatMap_append, List.flatMap_singleton]
    · rw [← hV] at a1 ⊢
      convert a1 using 2
      refine List.map_congr_left fun g _ => sum_congr rfl fun r hr => ?_
      rw [(split_at _ r (mem_range.1 hr)).1, (split_at _ r (mem_range.1 hr)).2, Nat.div_add_mod']
    · rw [← hW] at a2 ⊢
      beta_reduce
      rwa [flat_list]
  · rintro it it' ⟨v, m⟩ n h
    simp only [Batch.evals_loop.body, n, bind_tc_ok]
    rw [List.take_of_length_le (by simp; omega)] at h
    exact (spec_ok _).2 ⟨_, rfl, h.1.1, h.2.1⟩
theorem values_at_spec (b : Batch) {Q} (hq : Rows b.polys.val Q ∧ Q.length = S.lines + S.tests) (ht : b.table.val = []) (p : Usize) (hp : p.val < 2 ^ 14) :
    b.values_at su.shape p ⦃ r => Fn r.val (S.lines + S.tests) fun i => eval (Q.getD i []) (point p.val) ⦄ := by
  unfold Batch.values_at Batch.values_at_loop
  have := usize_big
  have := h.fine.facts.lines; have := h.fine.facts.tests; have := h.shape.nr; have := h.shape.eta
  have l : b.polys.len.val = S.lines + S.tests := by rw [← hq.2]; simpa using List.Forall₂.length_eq hq.1
  step as ⟨_, _⟩
  step as ⟨z, ez⟩
  rw [if_pos (by simp [ez, ht])]
  step with point_spec h p hp as ⟨x, cx, ex⟩
  rw [← l]
  refine push_loop _ _ _ _ rfl ?_ ?_
  · intro i it it' w hi e hw
    simp only [Batch.values_at_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    step with Glaze.Argument.eval_spec v.deref x _ (by rw [deref_val, ev]; exact Rows.at hq.1 _) cx as ⟨y, cy, ey⟩
    step as ⟨w', ew⟩
    exact ⟨y, w', cy, by rw [ey, ex], ew, rfl⟩
  · intro it it' w e
    simp [Batch.values_at_loop.body, e]

end Refine.GlazeJoined
