import Refine.LargeEngine.Proof.Huge.Matrix
import Refine.LargeEngine.Proof.Points.Inverse
/-! # The dual basis modulo 2^128 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Huge
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine Gauss Points

/-- The traces of the powers of z. -/
def traces (k : ℕ) : ℤ := [8, 0, 0, 0, -4, -5, 0, -7, -4, 9, 5, 11, 20, 0, -7].getD k 0
theorem traces_eq : ∀ k < 15, ∑ c ∈ range 8, powerAt (k + c) c = traces k := by decide +kernel
theorem traces_small : ∀ k < 15, -32 < traces k ∧ traces k < 32 := by decide
/-- The inverse of the matrix of traces, times an odd number. -/
def cofactors (r c : ℕ) : ℤ := ([
  [-475937, -1705228, 1831410, -6063625, 2931302, -2517571, 3149922, -3112866],
  [-1705228, 126182, -3756278, -2656386, 413731, 632351, 37056, -2636929],
  [1831410, -3756278, -951158, 2118959, 632351, 37056, -2636929, 1705228],
  [-6063625, -2656386, 2118959, -7262684, 2968358, -5154500, 4855150, -4944276],
  [2931302, 413731, 632351, 2968358, -2223198, 2337579, -1794354, 2950759],
  [-2517571, 632351, 37056, -5154500, 2337579, -1794354, 2950759, -2931302],
  [3149922, 37056, -2636929, 4855150, -1794354, 2950759, -2931302, 2517571],
  [-3112866, -2636929, 1705228, -4944276, 2950759, -2931302, 2517571, -3149922]].getD r []).getD c 0
theorem cofactors_spec : ∀ r < 8, ∀ c < 8, ∑ k ∈ range 8, cofactors r k * traces (k + c) = if r = c then 18845213 else 0 := by decide +kernel
theorem traces_unit : IsUnit (sq 8 fun r c => (traces (r + c) : ZMod (2 ^ 128))) := by
  obtain ⟨u, hu⟩ := ((two_zmod.unit 18845213).2 (by norm_num)).exists_left_inv
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse (B := sq 8 fun r c => u * cofactors r c) ?_)
  ext r c
  have := congrArg (fun x : ℤ => u * (x : ZMod (2 ^ 128))) (cofactors_spec r r.2 c c.2)
  simp only [Int.cast_sum, Int.cast_mul, mul_sum, ← mul_assoc] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Gauss.sq]
  rw [Fin.sum_univ_eq_sum_range (fun k => u * (cofactors r k : ZMod (2 ^ 128)) * (traces (k + c) : ZMod (2 ^ 128))), this]
  by_cases e : r = c
  · rw [if_pos e, if_pos (congrArg _ e), ← hu]; rfl
  · rw [if_neg e, if_neg fun q => e (Fin.ext q), Int.cast_zero, mul_zero]
theorem table_loop (t : Array U64 15#usize) (ht : IsRow .Wide t.val (traceOf .Wide)) (v : alloc.vec.Vec U128) (hv : v.val.length = 64) :
    huge.duals_loop ⟨0#usize, 64#usize⟩ t v ⦃ r => r.val.length = 64 ∧
      ∀ j < 64, ((r.val[j]!).val : ℤ) = traces (j / 8 + j % 8) % 2 ^ 128 ⦄ := by
  unfold huge.duals_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U128) => r.val.length = 64 ∧
      ∀ j < k, ((r.val[j]!).val : ℤ) = traces (j / 8 + j % 8) % 2 ^ 128) _ _ _ _ (by simp) ⟨hv, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hx, h⟩
    have hi : i.val < 64 := hi
    obtain ⟨a, e1, ha⟩ := spec_imp_exists (Usize.div_spec i (y := 8#usize) (by simp))
    obtain ⟨b, e2, hb⟩ := spec_imp_exists (Usize.rem_spec i (y := 8#usize) (by simp))
    have ha : a.val = i.val / 8 := ha
    have hb : b.val = i.val % 8 := hb
    obtain ⟨k, e3, hk⟩ := add_eq (a := a) (b := b) (by omega)
    have l : k.val < 15 := by omega
    simp only [huge.duals_loop.body, e, e1, e2, e3, aget t k l, vput x i (by omega), lift, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, by simp [hx], fun j hj => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, bang_set _ (by omega)]
    split
    · subst_vars
      have s := (row_iff.1 ht k.val (l.trans_eq t.property.symm)).2
      have lt : (t.val[k.val]!).val < 2 ^ 64 := UScalar.hBounds _
      have := traces_small _ l
      rw [show traceOf .Wide k.val = traces k.val from traces_eq _ l, ZMod.intCast_eq_intCast_iff'] at s
      rw [signed_val, ← ha, ← hb, ← hk]
      simp only [scalar, pub] at s ⊢
      split <;> omega
    · exact h j (by omega)
  · rintro it it' x e h
    simp only [huge.duals_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, h⟩
theorem unit_congr {n k N : ℕ} {f : ℕ → ℕ → ℤ} {g : ℕ → ℕ → ZMod N} (e : ∀ r < n, ∀ c < n, (f r c : ZMod N) = g r c)
    (h : IsUnit (sq n g)) : IsUnit ((⟨n, k, f⟩ : Mat).modulo N) :=
  (show sq n g = (⟨n, k, f⟩ : Mat).modulo N from Matrix.ext fun r c => (e r r.2 c c.2).symm) ▸ h
theorem inverse_congr {n k N : ℕ} {f g : ℕ → ℕ → ℤ} (e : ∀ r < n, ∀ c < n, (f r c : ZMod N) = g r c) :
    (⟨n, k, f⟩ : Mat).inverse N = (⟨n, k, g⟩ : Mat).inverse N := by
  have : (⟨n, k, f⟩ : Mat).modulo N = (⟨n, k, g⟩ : Mat).modulo N := Matrix.ext fun r c => e r r.2 c c.2
  simp only [Mat.inverse, this]
theorem duals_spec [Laws base.Wide.Insts.Large_engineBaseBaseU64 .Wide] : huge.duals ⦃ r => IsMat .Huge r duals ∧ IsMat .Wide r duals ⦄ := by
  unfold huge.duals
  refine spec_bind (traces_row (ρ := .Wide) nofun) fun t ht => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ =>
    spec_bind (table_loop t ht v (by simp [hv])) fun a ⟨ha, h⟩ =>
    spec_bind (invert_spec _ 8#usize (by simp) (by simpa using ha)) fun w ⟨hw, hi⟩ =>
    spec_mono (matrix_spec _ 8#usize 8 (by simpa using hw) (by norm_num) (by simp)) fun m hm => ?_
  have e1 : ∀ r < 8, ∀ c < 8, ((matOf (nats a.val) 8 8).val r c : ZMod (2 ^ 128)) = traces (r + c) := fun r hr c hc => by
    have := h (r * 8 + c) (by omega)
    rw [show (r * 8 + c) / 8 = r by omega, show (r * 8 + c) % 8 = c by omega] at this
    simp only [matOf, nats_getD, this, cast_emod two_zmod.zero]
  have e2 : ∀ r < 8, ∀ c < 8, (traceAt .Huge (r + c) 1 : ZMod (2 ^ 128)) = traces (r + c) := fun r hr c hc =>
    (traceOf_eq (ρ := .Huge) (N := pub .Huge) nofun).trans (congrArg _ (traces_eq _ (by omega)))
  rw [deref_val] at hi hm
  have e : ∀ r < 8, ∀ c < 8, (matOf (nats w.val) 8 8).val r c = duals.val r c := fun r hr c hc =>
    (hi (unit_congr e1 traces_unit) r hr c hc).trans
      (congrArg (·.val r c) (inverse_congr fun r hr c hc => (e1 r hr c hc).trans (e2 r hr c hc).symm))
  exact ⟨mat_congr hm.1 rfl rfl e, mat_congr hm.2 rfl rfl e⟩

end Refine.LargeEngine.Proof.Huge
