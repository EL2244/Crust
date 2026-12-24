import Graupel.Statement.LockHides
import Graupel.LockHides.Proof.Each
import Common.Tools.GaussTheta
/-! # The lock's problem in the standard form of module-LWE with real errors -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Gauss
open scoped ENNReal
variable (N : ℕ) [NeZero N]

theorem map_apply_injective {α β : Type} (p : PMF α) {f : α → β} (h : Injective f) (a : α) : p.map f (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun b hb => if_neg fun e => hb (h e).symm, if_pos rfl]

/-! ## The format -/
theorem parts_eq {N : ℕ} {b b' r r' : ℕ} (h : r < N) (h' : r' < N) (e : N * b + r = N * b' + r') : b = b' ∧ r = r' := by
  have a := congrArg (· / N) e
  have c := congrArg (· % N) e
  have N0 : 0 < N := by omega
  simp only [Nat.mul_add_div N0, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', Nat.mul_add_mod, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt h', add_zero] at a c
  exact ⟨a, c⟩
theorem parts_lt (b : ZP) (r : Fin N) : N * b.val + r.val < N * P := by
  have := ZMod.val_lt b
  have := r.2
  calc N * b.val + r.val < N * (b.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ N * P := Nat.mul_le_mul_left _ (by omega)
theorem join_injective : Injective (join N) := by
  rintro ⟨a, r, b⟩ ⟨a', r', b'⟩ e
  obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
  have one (i) : (b i).val = (b' i).val ∧ (r i).val = (r' i).val := by
    have : ((N * (b i).val + (r i).val : ℕ) : ZMod (N * P)) = (N * (b' i).val + (r' i).val : ℕ) := by
      push_cast; exact congrFun e i
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (parts_lt N _ _), Nat.mod_eq_of_lt (parts_lt N _ _)] at this
    exact parts_eq (r i).2 (r' i).2 this
  obtain rfl : r = r' := funext fun i => Fin.ext (one i).2
  obtain rfl : b = b' := funext fun i => ZMod.val_injective _ (one i).1
  rfl
theorem join_bijective : Bijective (join N) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨join_injective N, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_pow]
omit [NeZero N] in
theorem carry (x : ZP) (k : ℤ) : ((N : ZMod (N * P)) * ((x + k).val : ℕ)) = N * (x.val : ℕ) + N * k := by
  have : (((x + k).val : ℤ) : ZP) = ((x.val + k : ℤ) : ZP) := by push_cast; simp
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
  have e : (x.val + k : ℤ) = (x + k).val + P * t := by linarith
  have z : ((N : ZMod (N * P)) * 769) = 0 := by
    have := ZMod.natCast_self (N * P)
    rwa [Nat.cast_mul] at this
  have := congrArg (fun y : ℤ => (N : ZMod (N * P)) * (y : ZMod (N * P))) e
  push_cast at this
  rw [mul_add, mul_add, ← mul_assoc, z, zero_mul, add_zero] at this
  exact this.symm
theorem isMlwe : IsMlwe := fun N _ => ⟨join_bijective N, fun real g => by
  cases real
  · exact unif_map_equiv (Equiv.ofBijective _ (join_bijective N))
  · simp only [gridSample, mlweSample, errorLaw, if_true, PMF.map_bind, each_pmf_map, PMF.map_comp]
    refine congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun w => Prod.ext rfl (funext fun i => ?_)))
    simp only [join, comp_apply]
    rw [carry]
    push_cast
    ring⟩

/-! ## The error -/
theorem realError_apply (r : Fin N) (k : ℤ) : realError N (r, k) = (N : ℝ≥0∞)⁻¹ * gauss 1.5 (-gridPoint r) k := by
  rw [realError, PMF.bind_apply, tsum_eq_single r fun r' h => ?_]
  · rw [map_apply_injective _ (f := fun k => (r, k)) (fun _ _ e => (Prod.ext_iff.1 e).2)]
    simp [unif, PMF.uniformOfFintype_apply]
  · rw [PMF.map_apply]
    exact mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun _ => if_neg fun e => h (congrArg Prod.fst e).symm)
theorem errorLaw_apply (r : Fin N) (k : ℤ) :
    errorLaw N (N * k + r.val) = .ofReal (rho (1.5 * N) ((N * k + r.val : ℤ) - (0 : ℝ)) / (N * theta 1.5 (-gridPoint r))) := by
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have inj : Injective fun w : Fin N × ℤ => (N * w.2 + w.1.val : ℤ) := by
    rintro ⟨r, k⟩ ⟨r', k'⟩ e
    have h := r.2; have h' := r'.2
    have a := congrArg (· % (N : ℤ)) e
    simp only [Int.mul_add_emod_self_left] at a
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at a
    obtain rfl : r = r' := Fin.ext (by omega)
    have : (N : ℤ) * k = N * k' := by simpa using e
    rw [mul_left_cancel₀ (by omega) this]
  rw [errorLaw, map_apply_injective _ inj (r, k), realError_apply, gauss_apply (by norm_num), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos N0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : rho (1.5 * N) ((N * k + r.val : ℤ) - (0 : ℝ)) = rho 1.5 (k - -gridPoint r) := by
    unfold rho gridPoint; congr 1; push_cast; field_simp; ring
  rw [this]; field_simp
theorem delta_small : delta 1.5 ≤ 1 / 2 ^ 63 := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have : delta 1.5 ≤ (2 : ℝ) ^ (-(63 : ℝ)) := by apply delta_le_rpow (by norm_num) <;> nlinarith
  rwa [Real.rpow_neg (by norm_num), show (63 : ℝ) = (63 : ℕ) by norm_num, Real.rpow_natCast, ← one_div] at this
theorem ratio_le {x a b c d : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hd : 0 ≤ d) (d1 : d ≤ 1 / 2 ^ 63) (ha : c * (1 - d) ≤ a)
    (hb0 : 0 < b) (hb : b ≤ c * (1 + d)) : ENNReal.ofReal (x / a) ≤ (1 + 1 / 2 ^ 61) * .ofReal (x / b) := by
  have e : (1 + 1 / 2 ^ 61 : ℝ≥0∞) = .ofReal (1 + 1 / 2 ^ 61) := by
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [e, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a0 : 0 < a := lt_of_lt_of_le (mul_pos hc (by linarith [show (1 : ℝ) / 2 ^ 63 < 1 by norm_num])) ha
  have : b ≤ (1 + 1 / 2 ^ 61) * a := by
    refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ha (by norm_num)))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le
  rw [← mul_div_assoc, div_le_div_iff₀ a0 hb0]
  nlinarith
theorem errorIsGaussian : ErrorIsGaussian := fun N _ => by
  have N1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
  have c0 : 0 < 1.5 * N * √(2 * Real.pi) := by positivity
  have both (z : ℤ) : errorLaw N z ≤ (1 + 1 / 2 ^ 61) * gauss (1.5 * N) 0 z ∧
      gauss (1.5 * N) 0 z ≤ (1 + 1 / 2 ^ 61) * errorLaw N z := by
    have N0 : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
    have m0 := Int.emod_nonneg z N0.ne'
    have m1 := Int.emod_lt_of_pos z N0
    obtain ⟨r, k, rfl⟩ : ∃ (r : Fin N) (k : ℤ), z = N * k + r.val :=
      ⟨⟨(z % N).toNat, by omega⟩, z / N, by simp only [Int.toNat_of_nonneg m0]; exact (Int.mul_ediv_add_emod z N).symm⟩
    have s := theta_mem (a := 1.5) (s := 1.5) (by norm_num) le_rfl (-gridPoint r)
    have t := theta_mem (a := 1.5) (s := 1.5 * N) (by norm_num) (by nlinarith) 0
    have s0 := theta_pos' (s := 1.5) (by norm_num) (-gridPoint r)
    have t0 := theta_pos' (s := 1.5 * N) (by positivity) 0
    rw [errorLaw_apply, gauss_apply (by positivity)]
    exact ⟨ratio_le (rho_pos ..).le c0 (delta_nonneg _) delta_small (by nlinarith [s.1]) t0 t.2,
      ratio_le (rho_pos ..).le c0 (delta_nonneg _) delta_small t.1 (by positivity) (by nlinarith [s.2])⟩
  exact ⟨fun z => (both z).1, fun z => (both z).2⟩
end Graupel.Lock
