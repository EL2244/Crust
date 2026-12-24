import Refine.GlazeJoined.Proof.Relation.Shell
import Refine.GlazeJoined.Proof.Roots
/-! # The laws on the pad, on phi and on the last entry -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

/-- A law on the direction, from row t of a matrix. -/
def onRow (M : List ℤ) (t : ℕ) : Law := ∑ i ∈ range 257, (M[257 * t + i]! : F) • entry (272 + i)
/-- Adding on the places 272 to 528 of a sum. -/
theorem columns_at {pairs : List (ℕ × ℕ)} {quad : List Fp} {t : Fp} {G : Law} (v : Fps) (h : Parts v.val quad t 49 pairs G) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Fp) v ⟨relation.at.A, relation.at.MU⟩ ⦃ x back =>
      Has x.val 257 (fun i => G.1 (272 + i)) ∧ ∀ (y : Slice Fp) (a : ℕ → F), Has y.val 257 ((fun i => G.1 (272 + i)) + ∑ i ∈ range 257, a i • Pi.single i 1) →
        Parts (back y).val quad t 49 pairs (G + ∑ i ∈ range 257, a i • entry (272 + i)) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, pa, pm, -⟩ := places_val
  have l : v.slice.val.length = 833 := h.lin.length
  obtain ⟨⟨u, back⟩, e, h1, h2, h3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    ⟨relation.at.A, relation.at.MU⟩ v.slice (by scalar_tac) (by scalar_tac))
  have e2 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Fp) v ⟨relation.at.A, relation.at.MU⟩ = ok (u, fun t => ⟨back t⟩) := by
    simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, e, bind_tc_ok, pure]
  rw [e2]
  dsimp only at h1 h2 h3
  rw [pa, pm] at h1 h2
  replace h3 : ∀ y : Slice Fp, (back y).val = v.slice.val.setSlice! 272 y.val := fun y => by rw [h3, pa]; simp
  refine (spec_ok _).2 ⟨Has.of_at h2 fun i hi => ?_, fun y a hy => h.on_lins (Has.of_at ?_ fun j hj => ?_)⟩
  · simp only [h1, List.slice, List.getElem_take, List.getElem_drop]
    exact h.lin.at _
  · show (back y).val.length = _
    rw [h3, List.length_setSlice!, l]
  · have ly := hy.length
    have hj' : j < 833 := by rwa [show (alloc.vec.Vec.val ⟨back y⟩).length = (back y).val.length from rfl, h3, List.length_setSlice!, l] at hj
    have z : (∑ i ∈ range 257, a i • Pi.single (272 + i) (1 : F)) j = if 272 ≤ j ∧ j < 529 then (∑ i ∈ range 257, a i • Pi.single i (1 : F)) (j - 272) else 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      split
      · exact sum_congr rfl fun i _ => by rw [if_congr (show j = 272 + i ↔ j - 272 = i by omega) rfl rfl]
      · exact sum_eq_zero fun i m => by rw [if_neg (by have := mem_range.1 m; omega), smul_zero]
    have gv : (alloc.vec.Vec.val ⟨back y⟩)[j] = (v.slice.val.setSlice! 272 y.val)[j]! := by
      rw [← h3, getElem!_pos (back y).val j hj] <;> rfl
    rw [gv, Pi.add_apply, z]
    by_cases c : 272 ≤ j ∧ j < 529
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), if_pos c, getElem!_pos y.val _ (by omega)]
      have := hy.at (i := j - 272) (by omega)
      rwa [Pi.add_apply, show 272 + (j - 272) = j by omega] at this
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), if_neg c, add_zero, getElem!_pos v.slice.val _ (by omega)]
      exact h.lin.at _
theorem rows_sum (M : List ℤ) (n : ℕ) (W : ℕ → F) (s : F) : ∑ i ∈ range 257, (s * ∑ t ∈ range n, W t * (M[257 * t + i]! : ℤ)) • entry (272 + i) =
    s • ∑ t ∈ range n, W t • onRow M t := by
  simp only [onRow, smul_sum, mul_sum, sum_smul, smul_smul]
  exact sum_comm

def part : F := 256⁻¹
/-- The weights of the values at the roots. -/
def dualAt (γ c : ℕ → F) (j : ℕ) : F := if j < 128 then γ (224 + j) * c (255 - j) * part else γ (224 + (255 - j)) * c (255 - j) * part
variable {L : Layout} (sp : Spots L) (s : relation.Statement) (hf : (input s).Formed) (g : Slice Fp) {n : ℕ} {γ : ℕ → F} (hg : Has g.val n γ)
  (out : argument.Sum) {G : Law} (ho : Holding L out G) (on : Slice Fp) {B : ℕ → F} (hb : Has on.val 215 B)
include sp hf hg ho hb
set_option maxHeartbeats 800000 in
theorem sum_roots_spec (hn : 353 ≤ n) (c : Slice Fp) {C : ℕ → F} (hc : Has c.val 256 C) : let x := input s
    relation.sum_roots s c g out on ⦃ o b => Holding L o (G + ∑ j ∈ range 128, ((γ 222 * C j * C (255 - j) * (part + part)) • times j j + γ (224 + j) • entry (136 + j)) +
      γ 222 • times 132 132 - (γ 222 * x.row.b ^ 2) • const 1 + (γ 223 + γ 223) • entry 132 + γ 352 • entry 268 +
      (-1 : F) • ∑ t ∈ range 257, (if t < 256 then ∑ j ∈ range 256, dualAt γ C j * zeta j ^ t else γ 352) • onRow x.rotation t) ∧
    Has b.val 215 (B + spreadOn 106 17 (2 ^ 17 - 1) (γ 222 - γ 223) + spreadOn 123 17 (2 ^ 17 - 1) (-γ 223)) ⦄ := by
  intro x
  unfold relation.sum_roots relation.sum_roots_loop
  obtain ⟨nn, -, -, -, -, bb, -, lr⟩ := formed_numbers hf
  obtain ⟨pk, -, pd, -, -, pp, -, pl, -⟩ := places_val
  obtain ⟨k1, k2, -⟩ := constants
  have cnt := sp.count; have bt := sp.bits
  have big := @usize_big
  simp only [k1, k2, bind_tc_ok]
  step as ⟨i1, hi1⟩
  step with slice_get g i1 hg (by omega) as ⟨len, cl, vl⟩
  step as ⟨i3, hi3⟩
  step with slice_get g i3 hg (by omega) as ⟨root, cr, vr⟩
  rw [show i1.val = 222 by omega] at vl
  rw [show i3.val = 223 by omega] at vr
  step as ⟨f, c0, v0⟩
  step as ⟨pt, cp, vp⟩
  have vp : fp pt = part := by rw [vp, v0] <;> rfl
  step with zeros_spec 256#usize as ⟨h, hh⟩
  let I (k : ℕ) (w : argument.Sum × Fps) : Prop := Holding L w.1 (G + ∑ j ∈ range k, ((γ 222 * C j * C (255 - j) * (part + part)) • times j j +
    γ (224 + j) • entry (136 + j))) ∧ Has w.2.val 256 fun j => if j < k ∨ 255 - k < j then dualAt γ C j else 0
  refine spec_bind (index_loop _ I (I 128) _ _ _ (by simp) ⟨by simpa using ho, hh.congr fun j hj => (if_neg (by simp; omega)).symm⟩ ?_ ?_) ?_
  · rintro j it it' ⟨w, h⟩ hj e ⟨q, qh⟩
    have hj : j.val < 128 := hj
    dsimp only at q qh
    simp only [relation.sum_roots_loop.body, e, bind_tc_ok, k1]
    step as ⟨p, hp⟩
    step with quad_at sp.nodup w.quad p q.quad (by omega) (j.val, j.val) (by rw [hp, pk, Nat.zero_add]; exact sp.self _ (by omega)) as ⟨f, back, cf, put⟩
    step with slice_get c j hc (by omega) as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    step as ⟨a, ha⟩
    step with slice_get c a hc (by omega) as ⟨f3, c3, v3⟩
    step as ⟨f4, c4, v4⟩
    step as ⟨f5, c5, v5⟩
    step as ⟨f6, c6, v6⟩
    step as ⟨f7, c7, v7⟩
    have q := q.on_quad (put f7 (γ 222 * C j * C (255 - j) * (part + part)) c7 (by rw [v7, v6, v5, v4, v2, vl, v1, v3, vp, ha]))
    step as ⟨p2, hp2⟩
    step with vec_at w.lin p2 q.lin (by omega) as ⟨f8, back1, o⟩
    have := o.canon
    step as ⟨i4, hi4⟩
    step with slice_get g i4 hg (by omega) as ⟨f9, c9, v9⟩
    step as ⟨f10, c10, v10⟩
    have q := q.on_lin (p := 136 + j.val) ((show p2.val = 136 + j.val by omega) ▸ o.bump f10 (γ (224 + j)) c10 (by rw [v10, v9, hi4]))
    step as ⟨i6, hi6⟩
    step with slice_get g i6 hg (by omega) as ⟨f11, c11, v11⟩
    step with slice_get c j hc (by omega) as ⟨f12, c12, v12⟩
    step as ⟨f13, c13, v13⟩
    step as ⟨f14, c14, v14⟩
    step as ⟨i7, hi7⟩
    step with vec_at h i7 qh (by omega) as ⟨_, back2, o2⟩
    step as ⟨i9, hi9⟩
    step with slice_get g i9 hg (by omega) as ⟨f15, c15, v15⟩
    step as ⟨i10, hi10⟩
    step with slice_get c i10 hc (by omega) as ⟨f16, c16, v16⟩
    step as ⟨f17, c17, v17⟩
    step as ⟨f18, c18, v18⟩
    step with vec_at _ j (o2.put f14 c14) (by omega) as ⟨_, back3, o3⟩
    refine ⟨_, rfl, q.of_eq (by rw [sum_range_succ, add_assoc, add_assoc]), (o3.put f18 c18).congr fun t ht => ?_⟩
    by_cases e1 : t = j.val
    · rw [e1, Function.update_self, if_pos (by omega), dualAt, if_pos hj, v18, v17, v15, v16, vp, hi9, hi10]
    · rw [Function.update_of_ne e1]
      by_cases e2 : t = i7.val
      · rw [e2, Function.update_self, if_pos (by omega), dualAt, if_neg (by omega), v14, v13, v11, v12, vp, hi6, show 255 - i7.val = j.val by omega]
      · rw [Function.update_of_ne e2]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨w, h⟩ e q
    simp only [relation.sum_roots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
  rintro ⟨o, h1⟩ ⟨q, qh⟩
  dsimp only at q qh
  have qh : Has h1.val 256 (dualAt γ C) := qh.congr fun j hj => if_pos (by omega)
  step with quad_at sp.nodup o.quad relation.at.PAD q.quad (by omega) (132, 132) (by rw [pd]; exact sp.self _ (by omega)) as ⟨f1, back, c1, put⟩
  step as ⟨f2, c2, v2⟩
  have q := q.on_quad (put f2 (γ 222) c2 (by rw [v2, vl]))
  have sq : 0 ≤ s.numbers.b.val * s.numbers.b.val ∧ s.numbers.b.val * s.numbers.b.val ≤ 45200 * 45200 :=
    ⟨mul_self_nonneg _, mul_le_mul bb.2 bb.2 bb.1.le (by norm_num)⟩
  step as ⟨i4, hi4⟩
  step with Glaze.from_i64_spec i4 (by rw [abs_lt]; omega) as ⟨f3, c3, v3⟩
  step as ⟨f4, c4, v4⟩
  step with Glaze.add_assign_spec o.target f4 q.canon c4 as ⟨f5, c5, v5⟩
  have q := q.on_target (a := γ 222 * x.row.b ^ 2) c5 (by rw [v5, v4, vl, v3, hi4, Int.cast_mul, pow_two] <;> rfl)
  step with vec_at o.lin relation.at.PAD q.lin (by omega) as ⟨f6, back1, o1⟩
  have := o1.canon
  step as ⟨f7, c7, v7⟩
  step as ⟨f8, c8, v8⟩
  have q := q.on_lin (pd ▸ o1.bump f8 (γ 223 + γ 223) c8 (by rw [v8, v7, vr]))
  step as ⟨f9, c9, v9⟩
  step with add_range_spec on B hb s.numbers nn 4#usize (by decide) f9 c9 as ⟨b1, h1'⟩
  step as ⟨f10, c10, v10⟩
  step with add_range_spec b1 _ h1' s.numbers nn 5#usize (by decide) f10 c10 as ⟨b2, h2⟩
  step with back_from_roots_spec h1 _ qh (by simp) as ⟨w, hw⟩
  have lw : w.val.length = 256 := Has.length (f := fun t => _) hw
  step with slice_get g 352#usize hg (by simp; omega) as ⟨f11, c11, v11⟩
  step as ⟨w1, hw1⟩
  have q1 : Has w1.deref.val 257 fun t => if t < 256 then ∑ j ∈ range 256, dualAt γ C j * zeta j ^ t else γ 352 := by
    rw [deref_val, hw1, Has, List.range_succ, List.map_append]
    refine Holds.push (Has.congr (n := 256) hw fun t ht => ?_) c11 v11
    rw [if_pos ht]
    exact sum_congr rfl fun j m => by rw [getD_map_range _ (mem_range.1 m)]
  step with vec_at _ relation.at.LAST q.lin (by omega) as ⟨f12, back2, o2⟩
  have := o2.canon
  step with slice_get g 352#usize hg (by simp; omega) as ⟨f13, c13, v13⟩
  step as ⟨f14, c14, v14⟩
  have q := q.on_lin (pl ▸ o2.bump f14 (γ 352) c14 (by rw [v14, v13] <;> rfl))
  step with Glaze.neg_spec _ Glaze.one_canon as ⟨f15, c15, v15⟩
  step with columns_at _ q as ⟨s2, back3, a1, a2⟩
  step with add_columns_spec s.rotation.deref w1.deref 257 _ q1 ⟨le_rfl, by simp [lr]⟩ f15 c15 s2 _ a1 as ⟨s3, a3⟩
  have q := a2 s3 _ a3
  rw [rows_sum, v15, Glaze.one_fp, deref_val] at q
  rw [v10, v9, vl, vr] at h2
  refine ⟨?_, h2⟩
  simp only [x, input] at q ⊢
  exact q

end Refine.GlazeJoined.Rel
