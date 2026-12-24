import Refine.GlazeJoined.Proof.Nonce.Build
/-! # The samplers of a row -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze (setOf pairs)
open Glaze.Nonce (KeyIn restOf fraction Ready)

theorem samplers_spec (d : glaze.params.Derived) (T : glaze.key.Tested)
    (hv : pairs (T.variances.val ++ [T.wide]) = (pairs [d.var1, d.var2, d.var0]).map fun v => (v.1 - 16 ^ 2 * v.2, v.2))
    (h : KeyIn (par (setOf d.format)).l (par (setOf d.format)).k (restOf T)) :
    glaze.nonce.Samplers.new d ⦃ s => Ready s (par (setOf d.format)).l (par (setOf d.format)).k (restOf T) ⦄ := by
  obtain ⟨⟨z1, z2⟩, ⟨w1, w2⟩, e2⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
  have v1 : (restOf T).v₁ = (z1.val.toNat, z2.val.toNat) ∧ (restOf T).v₂ = (w1.val.toNat, w2.val.toNat) ∧
      (restOf T).v₀ = (T.wide.1.val.toNat, T.wide.2.val.toNat) := by simp [restOf, fraction, e2]
  have a1 := h.fits.1; have a2 := h.fits.2.1; have a0 := h.allowed
  have b1 := h.variances (restOf T).v₁ (by simp); have b2 := h.variances (restOf T).v₂ (by simp); have b0 := h.variances (restOf T).v₀ (by simp)
  obtain ⟨p1, p2, p0⟩ := h.positive
  unfold Gauss.Allowed at a1 a2 a0
  simp only [v1.1, v1.2.1, v1.2.2] at a1 a2 a0 b1 b2 b0 p1 p2 p0
  simp only [pairs, e2, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at hv
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := hv
  have less (x y z : I64) (e : z.val = x.val - 16 ^ 2 * y.val) (hy : 0 ≤ y.val ∧ y.val < 2 ^ 31) (r : I64) (hr : r.val = 256) :
      ∃ m, r * y = ok m ∧ x - m = ok z := by
    obtain ⟨m, e1, e2⟩ := spec_imp_exists (I64.mul_spec (x := r) (y := y) (by scalar_tac) (by scalar_tac))
    obtain ⟨u, e3, e4⟩ := spec_imp_exists (I64.sub_spec (x := x) (y := m) (by scalar_tac) (by scalar_tac))
    exact ⟨m, e1, by rw [e3, IScalar.eq_of_val_eq (show u.val = z.val by rw [e4, e2, hr]; omega)]⟩
  have sq : (16#i64 * 16#i64 : Result I64) = ok 256#i64 := by
    obtain ⟨m, e1, e2⟩ := spec_imp_exists (I64.mul_spec (x := 16#i64) (y := 16#i64) (by scalar_tac) (by scalar_tac))
    rw [e1, IScalar.eq_of_val_eq (show m.val = (256#i64).val by rw [e2]; rfl)]
  have two : glaze.key.draw_variances d = ok (Array.make 2#usize [(z1, z2), (w1, w2)]) := by
    obtain ⟨m1, f1, f2⟩ := less d.var1.1 d.var1.2 z1 c1 (by omega) 256#i64 rfl
    obtain ⟨m2, f3, f4⟩ := less d.var2.1 d.var2.2 w1 c3 (by omega) 256#i64 rfl
    unfold glaze.key.draw_variances
    rw [IScalar.eq_of_val_eq c2, IScalar.eq_of_val_eq c4]
    generalize d.var1 = x at f1 f2 ⊢; generalize d.var2 = y at f3 f4 ⊢
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only [sq, bind_tc_ok, uncurry_apply_pair]
    simp only [f1, f2, f3, f4, bind_tc_ok, uncurry_apply_pair]
  have three : glaze.key.three_variances d = ok (Array.make 3#usize [(z1, z2), T.wide, (w1, w2)]) := by
    obtain ⟨m1, f1, f2⟩ := less d.var0.1 d.var0.2 T.wide.1 c5 (by omega) 256#i64 rfl
    unfold glaze.key.three_variances
    rw [show T.wide = (T.wide.1, d.var0.2) from Prod.ext rfl (IScalar.eq_of_val_eq c6)]
    rw [two]
    generalize d.var0 = x at f1 f2 ⊢
    obtain ⟨x1, x2⟩ := x
    dsimp only at f1 f2
    simp [sq, f1, f2, Array.index_usize, Array.make]
  have same : (d.var0.1.val, d.var0.2.val) = (d.var2.1.val, d.var2.2.val) ↔ (restOf T).v₀ = (restOf T).v₂ := by
    simp only [v1.2.1, v1.2.2, Prod.mk.injEq]; omega
  have cast (v : I64) (hv : 0 < v.val.toNat) : (IScalar.hcast .U64 v).val = v.val.toNat := by
    have : v.val < 2 ^ 63 := v.hBounds.2
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega)]
  unfold glaze.nonce.Samplers.new glaze.nonce.Samplers.with_variances
  rw [two, bind_tc_ok]
  step as ⟨L, eL⟩
  step as ⟨K, eK⟩
  have r0 : (Array.make 2#usize [(z1, z2), (w1, w2)]).index_usize 0#usize = ok (z1, z2) := by simp [Array.index_usize, Array.make]
  have r1 : (Array.make 2#usize [(z1, z2), (w1, w2)]).index_usize 1#usize = ok (w1, w2) := by simp [Array.index_usize, Array.make]
  simp only [r0, r1, lift, bind_tc_ok, uncurry_apply_pair]
  have fits := h.fits
  rw [v1.1, v1.2.1, ← cast z1 (by omega), ← cast z2 (by omega), ← cast w1 (by omega), ← cast w2 (by omega)] at fits
  step with Gauss.new_spec (IScalar.hcast .U64 z1, IScalar.hcast .U64 z2) (IScalar.hcast .U64 w1, IScalar.hcast .U64 w2) L K
    (by rw [eL, eK]; exact fits) as ⟨sh, es⟩
  step with Glaze.rounder_new_spec as ⟨r, er⟩
  rw [eL, eK, cast z1 (by omega), cast z2 (by omega), cast w1 (by omega), cast w2 (by omega), ← v1.1, ← v1.2.1] at es
  simp only [Glaze.Start.pair_ne, bind_tc_ok, same]
  by_cases c : (restOf T).v₀ = (restOf T).v₂
  · rw [if_neg (by simp [c])]
    exact (spec_ok _).2 ⟨es, er, by rw [if_pos c], eL, eK⟩
  rw [if_pos (by simp [c]), three, bind_tc_ok]
  obtain ⟨fp, k1⟩ := h.wide.resolve_left c
  have r2 : (Array.make 3#usize [(z1, z2), T.wide, (w1, w2)]).index_usize 1#usize = ok (T.wide.1, T.wide.2) := by simp [Array.index_usize, Array.make]
  simp only [r2, bind_tc_ok, uncurry_apply_pair]
  rw [v1.2.2, ← cast T.wide.1 (by omega), ← cast T.wide.2 (by omega)] at fp
  step with Gauss.planes_new_spec (IScalar.hcast .U64 T.wide.1, IScalar.hcast .U64 T.wide.2) 1#usize fp as ⟨pl, ep⟩
  refine ⟨es, er, ?_, eL, eK⟩
  rw [if_neg c, v1.2.2, ← cast T.wide.1 (by omega), ← cast T.wide.2 (by omega)]
  exact ⟨k1, pl, rfl, ep⟩

end Refine.GlazeJoined.Fast
