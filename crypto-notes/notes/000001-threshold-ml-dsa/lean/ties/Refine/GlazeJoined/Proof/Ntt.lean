import Refine.GlazeJoined.Proof.Ntt.Basis
import Refine.GlazeJoined.Proof.Ntt.Transform
/-! # Transforms and interpolation -/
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

/-- The values at the powers of a root w whose order is the length. -/
theorem ntt_spec (a : Slice Fp) (A : List F) (ha : Holds a.val A) (k : ℕ) (hk : k ≤ 14 ∧ A.length = 2 ^ k) (w : Fp) (hw : Canon w)
    (ho : IsPrimitiveRoot (fp w) (2 ^ k)) : glaze_proof.poly.ntt a w ⦃ r => Holds r.val ((List.range (2 ^ k)).map fun i => eval A (fp w ^ i)) ⦄ :=
  spec_mono (ntt_fn a _ k hk.1 (Fn.holds' ha hk.2) w hw ho) fun _ h => h.congr fun i _ => by rw [eval, hk.2]
theorem intt_spec (a : Slice Fp) (A : List F) (k : ℕ) (hk : k ≤ 14 ∧ A.length = 2 ^ k) (w : Fp) (hw : Canon w) (ho : IsPrimitiveRoot (fp w) (2 ^ k))
    (ha : Holds a.val ((List.range (2 ^ k)).map fun i => eval A (fp w ^ i))) : glaze_proof.poly.intt a w ⦃ r => Holds r.val A ⦄ :=
  spec_mono (intt_fn a (A.getD · 0) k hk.1 w hw ho (Fn.congr ha fun i _ => by rw [eval, hk.2])) fun _ h => Fn.to (hk.2 ▸ h)
theorem root_primitive : IsPrimitiveRoot (148483674554 : F) (2 ^ 17) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have := Glaze.root_half
  exact orderOf_eq_prime_pow (p := 2) (n := 16) (by rw [this]; decide) (by rw [pow_succ 2, pow_mul, this]; simp)
theorem root_spec (n : Usize) (k : ℕ) (hk : k ≤ 17 ∧ n.val = 2 ^ k) : Fp.root_of_unity n ⦃ w => Canon w ∧ fp w = 148483674554 ^ 2 ^ (17 - k) ∧
    IsPrimitiveRoot (fp w) (2 ^ k) ⦄ := by
  have e : 2 ^ 17 = 2 ^ (17 - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk.1]
  refine spec_mono (Glaze.root_of_unity_spec n ⟨k, hk.2⟩ (hk.2 ▸ Nat.pow_le_pow_right two_pos hk.1)) fun w h => ?_
  have q : fp w = 148483674554 ^ 2 ^ (17 - k) := by rw [h.2, hk.2, e, Nat.mul_div_cancel _ (by positivity)]
  exact ⟨h.1, q, q ▸ root_primitive.pow (by positivity) e⟩
theorem coeffs_spec (ip : glaze_proof.poly.Interp) (n : ℕ) (hn : n ≤ 128) (h : InterpIs ip n) (hb : Based ip n) (v : Slice Fp) (V : List F) (hv : Holds v.val V)
    (hl : V.length ≤ n) : glaze_proof.poly.Interp.coeffs ip v ⦃ r => Holds r.val (coeffs n (through n V)) ⦄ := by
  unfold glaze_proof.poly.Interp.coeffs glaze_proof.poly.Interp.coeffs_loop0
  have lp : ip.points.len.val = n := by simpa using h.points.length
  have lv := hv.length
  have lb : ip.basis.val.length = n := by simpa using List.Forall₂.length_eq hb
  generalize ip.points.len = N at *
  step with alloc.vec.from_elem_spec glaze_proof.field.Fp.Insts.CoreCloneClone Fp.ZERO N rfl as ⟨c, hc, _⟩
  let g (i k : ℕ) := ∑ j ∈ range i, V.getD j 0 * (unit n j).coeff k
  refine index_loop _ (fun i (c : Fps) => Fn c.val n (g i)) _ _ _ _ (by simp) (by rw [hc, lp]; exact (Fn.zero n).congr fun _ _ => by simp [g]) ?_ ?_
  · intro i it it' c hi e hc
    have hi : i.val < v.val.length := by simpa using hi
    simp only [glaze_proof.poly.Interp.coeffs_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨b, eb⟩
    have cx : Canon x := hx ▸ hv.canon hi
    have ex : fp x = V.getD i.val 0 := hx ▸ hv.get hi
    have fb : Fn b.val n (unit n i.val).coeff := by
      have := Rows.at hb (i := i.val) (by omega)
      rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, ← eb] at this
    have := fb.length
    refine spec_bind (Pₘ := fun y : Fps => Fn y.val n (g (i.val + 1))) ?_ fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩
    unfold glaze_proof.poly.Interp.coeffs_loop0_loop0
    refine index_loop _ (fun k (y : Fps) => Fn y.val n fun t => if t < k then g (i.val + 1) t else g i.val t) _ _ _ _ (by simp)
      (hc.congr fun _ _ => by simp) ?_ ?_
    · intro k it it' y hk e hy
      have := hy.length
      simp only [glaze_proof.poly.Interp.coeffs_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨f, back, ef, eb⟩
      step as ⟨f1, e1⟩
      obtain ⟨c0, d0⟩ := hy.get (i := k.val) (by omega)
      obtain ⟨c1, d1⟩ := fb.get (i := k.val) (by omega)
      rw [← ef] at c0 d0
      rw [← e1] at c1 d1
      step as ⟨f2, c2, d2⟩
      step as ⟨f3, c3, d3⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq]
      refine (hy.set k.val c3 rfl).congr fun t _ => ?_
      by_cases q : t = k.val
      · rw [q, Function.update_self, if_pos (by omega), d3, d2, d0, d1, ex, if_neg (by omega)]; simp only [g, sum_range_succ]
      · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
    · intro it it' y e hy
      simp only [glaze_proof.poly.Interp.coeffs_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy.congr fun t ht => if_pos (by omega)⟩
  · intro it it' c e hc
    simp only [glaze_proof.poly.Interp.coeffs_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Fn.congr hc fun t _ => ?_⟩
    rw [through_sum (by omega) V v.len.val (by simp [lv]), Polynomial.finsetSum_coeff]
    simp only [g, Polynomial.coeff_C_mul]
theorem eval_poly (c : List F) (x : F) : (poly c).eval x = eval c x := Glaze.Argument.eval_pol c x

end Refine.GlazeJoined
