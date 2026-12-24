import Refine.GraupelKeygen.Statement.Meaning
import Refine.MoulinUnaided.Proof.Roots
/-! # Small integers modulo P, and products through the transform -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Sizes
open _root_.Moulin Refine.MoulinUnaided Finset

/-- x is an integer of size at most B, modulo P. -/
def Small (B : ℕ) (x : Fp) : Prop := ∃ z : ℤ, z.natAbs ≤ B ∧ x = z
variable {A B : ℕ} {x y : Fp}
theorem Small.abs (h : Small B x) : |x.valMinAbs| ≤ B := by
  obtain ⟨z, hz, rfl⟩ := h
  have := ZMod.natAbs_min_of_le_div_two Moulin.P ((z : Fp).valMinAbs) z (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans hz
theorem small_of (h : |x.valMinAbs| ≤ B) : Small B x :=
  ⟨x.valMinAbs, by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, (ZMod.coe_valMinAbs x).symm⟩
theorem Small.mono (h : Small A x) (e : A ≤ B) : Small B x := let ⟨z, hz, e'⟩ := h; ⟨z, hz.trans e, e'⟩
theorem small_zero (B : ℕ) : Small B 0 := ⟨0, by simp, by simp⟩
theorem small_int (z : ℤ) : Small z.natAbs z := ⟨z, le_rfl, rfl⟩
theorem Small.add (h : Small A x) (h' : Small B y) : Small (A + B) (x + y) := by
  obtain ⟨z, hz, rfl⟩ := h; obtain ⟨w, hw, rfl⟩ := h'
  exact ⟨z + w, (Int.natAbs_add_le z w).trans (add_le_add hz hw), by push_cast; rfl⟩
theorem Small.mul (h : Small A x) (h' : Small B y) : Small (A * B) (x * y) := by
  obtain ⟨z, hz, rfl⟩ := h; obtain ⟨w, hw, rfl⟩ := h'
  exact ⟨z * w, by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hz hw, by push_cast; rfl⟩
theorem small_sum {ι : Type} (s : Finset ι) {C : ι → ℕ} {f : ι → Fp} (h : ∀ i ∈ s, Small (C i) (f i)) :
    Small (∑ i ∈ s, C i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))
/-- A form with integer factors D. -/
theorem small_form {m M : ℕ} {D : ℕ → ℕ → ℤ} {Y : ℕ → ℕ → Fp} (hD : ∑ j ∈ range m, ∑ k ∈ range m, (D j k).natAbs ≤ M)
    (hY : ∀ j < m, ∀ k < m, Small B (Y j k)) : Small (M * B) (∑ j ∈ range m, ∑ k ∈ range m, D j k * Y j k) := by
  refine (small_sum _ fun j hj => small_sum _ fun k hk =>
    (small_int (D j k)).mul (hY j (mem_range.1 hj) k (mem_range.1 hk))).mono ?_
  simp only [← sum_mul]
  exact Nat.mul_le_mul_right B hD

/-! ## Sums -/
theorem swap (s t : Finset ℕ) (W : ℕ → Fp) (D : ℕ → ℕ → Fp) (Y : ℕ → ℕ → ℕ → Fp) :
    ∑ n ∈ s, W n * ∑ j ∈ t, ∑ k ∈ t, D j k * Y j k n = ∑ j ∈ t, ∑ k ∈ t, D j k * ∑ n ∈ s, W n * Y j k n := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun n _ => by ring
theorem bilinear {m q : ℕ} {F : ℕ → Fp} {T : ℕ → ℕ → Fp} {D : ℕ → ℕ → ℤ}
    (h : ∀ j < m, ∀ k < m, ∑ r ∈ range q, F r * (T r j * T r k) = D j k) (α β : ℕ → Fp) :
    ∑ r ∈ range q, F r * ((∑ j ∈ range m, T r j * α j) * ∑ k ∈ range m, T r k * β k) =
      ∑ j ∈ range m, ∑ k ∈ range m, D j k * (α j * β k) := by
  have e (r : ℕ) : (∑ j ∈ range m, T r j * α j) * ∑ k ∈ range m, T r k * β k =
      ∑ j ∈ range m, ∑ k ∈ range m, (α j * β k) * (T r j * T r k) := by
    rw [sum_mul_sum]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [swap]
  exact sum_congr rfl fun j hj => sum_congr rfl fun k hk => by rw [h j (mem_range.1 hj) k (mem_range.1 hk), mul_comm]
theorem sum_runs {S : Type} [AddCommMonoid S] (f : ℕ → S) (c m : ℕ) :
    ∑ j ∈ range (c * m), f j = ∑ b ∈ range m, ∑ k ∈ range c, f (c * b + k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-! ## The transform -/
def kernel (m : ℕ) : Fp := ∑ n ∈ range 256, (256 : Fp)⁻¹ * psi ^ ((2 * n + 1) * m)
theorem kernel_zero {m : ℕ} (h : ¬ 256 ∣ m) : kernel m = 0 := by
  have ne : psi ^ (2 * m) ≠ 1 := fun e => h (by have := (psi_root.pow_eq_one_iff_dvd _).1 e; omega)
  have one : (psi ^ (2 * m)) ^ 256 = 1 := by rw [← pow_mul, show 2 * m * 256 = 512 * m by ring, pow_mul, psi_full, one_pow]
  have e (n : ℕ) : (256 : Fp)⁻¹ * psi ^ ((2 * n + 1) * m) = (256 : Fp)⁻¹ * psi ^ m * (psi ^ (2 * m)) ^ n := by
    rw [← pow_mul, mul_assoc, ← pow_add, show (2 * n + 1) * m = m + 2 * m * n by ring]
  simp only [kernel, e, ← mul_sum]
  rw [geom_sum_eq ne, one, sub_self, zero_div, mul_zero]
theorem kernel_small (m : ℕ) : Small 1 (kernel m) := by
  by_cases h : 256 ∣ m
  · obtain ⟨q, rfl⟩ := h
    have e (n : ℕ) : psi ^ ((2 * n + 1) * (256 * q)) = (-1) ^ q := by
      rw [show (2 * n + 1) * (256 * q) = 512 * (n * q) + 256 * q by ring, pow_add, pow_mul, psi_full, one_pow, one_mul,
        pow_mul, psi_half]
    have ne : (256 : Fp) ≠ 0 := by decide +kernel
    refine ⟨(-1) ^ q, by simp [Int.natAbs_pow], ?_⟩
    rw [kernel, sum_congr rfl fun n _ => by rw [e n], sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc,
      mul_inv_cancel₀ ne, one_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · exact kernel_zero h ▸ small_zero 1
theorem pick {a : ℕ → Fp} (ha : ∀ u < 256, Small A (a u)) (h : ℕ) : Small A (∑ u ∈ range 256, kernel (h + u) * a u) := by
  rw [sum_eq_single ((256 - h % 256) % 256) (fun u hu ne => by
    rw [kernel_zero (by have := mem_range.1 hu; omega), zero_mul]) fun n => absurd (mem_range.2 (by omega)) n]
  simpa using (kernel_small _).mul (ha _ (by omega))
theorem psi_inv : psi⁻¹ = psi ^ 511 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', psi_full])
/-- A product of two transforms, mapped back: a convolution for c = 1, and a correlation for c = 511. -/
theorem conv {a b : ℕ → Fp} (ha : ∀ u < 256, Small A (a u)) (hb : ∀ v < 256, Small B (b v)) (t c : ℕ) :
    Small (256 * (A * B)) (∑ n ∈ range 256, ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * n + 1) * t)) *
      ((∑ u ∈ range 256, psi ^ ((2 * n + 1) * u) * a u) * ∑ v ∈ range 256, psi ^ ((2 * n + 1) * (c * v)) * b v)) := by
  have e (n : ℕ) : ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * n + 1) * t)) *
      ((∑ u ∈ range 256, psi ^ ((2 * n + 1) * u) * a u) * ∑ v ∈ range 256, psi ^ ((2 * n + 1) * (c * v)) * b v) =
      ∑ v ∈ range 256, ∑ u ∈ range 256, (256 : Fp)⁻¹ * psi ^ ((2 * n + 1) * (511 * t + c * v + u)) * a u * b v := by
    rw [sum_mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [psi_inv, ← pow_mul, show (2 * n + 1) * (511 * t + c * v + u) =
      511 * ((2 * n + 1) * t) + (2 * n + 1) * u + (2 * n + 1) * (c * v) by ring, pow_add, pow_add]
    generalize psi ^ (511 * _) = p₁
    generalize psi ^ (_ * u) = p₂
    generalize psi ^ (_ * (c * v)) = p₃
    ring
  have e' : ∑ n ∈ range 256, ∑ v ∈ range 256, ∑ u ∈ range 256,
      (256 : Fp)⁻¹ * psi ^ ((2 * n + 1) * (511 * t + c * v + u)) * a u * b v =
      ∑ v ∈ range 256, (∑ u ∈ range 256, kernel (511 * t + c * v + u) * a u) * b v := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [kernel, sum_mul, sum_mul]
  rw [sum_congr rfl fun n _ => e n, e']
  simpa using small_sum (range 256) fun v hv => (pick ha _).mul (hb v (mem_range.1 hv))
end Refine.GraupelKeygen.Program.Sizes
