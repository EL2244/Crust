import Graupel.Proof.NoiseRuleSpec
import Graupel.Proof.RowsLimbs
import Graupel.Statement.Circuit.LastStage
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Classical Finset Graupel.Proof.Rows

def values : RingSk →+ EuclideanSpace ℂ Emb where
  toFun x := WithLp.toLp 2 fun σ => σ x
  map_zero' := by ext σ; simp
  map_add' x y := by ext σ; simp
theorem wide_eq (x : RingSk) : wide x = ‖values x‖ := (EuclideanSpace.norm_eq (values x)).symm
theorem wide_nonneg (x : RingSk) : 0 ≤ wide x := Real.sqrt_nonneg _
theorem wide_sq (x : RingSk) : wide x ^ 2 = ∑ σ : Emb, ‖σ x‖ ^ 2 := Real.sq_sqrt (by positivity)
theorem wide_zero : wide 0 = 0 := by rw [wide_eq, map_zero, norm_zero]
theorem wide_add (x y : RingSk) : wide (x + y) ≤ wide x + wide y := by simp only [wide_eq, map_add, norm_add_le]
theorem wide_sub (x y : RingSk) : wide (x - y) ≤ wide x + wide y := by simp only [wide_eq, map_sub, norm_sub_le]
theorem wide_sum {ι : Type} (s : Finset ι) (f : ι → RingSk) : wide (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wide (f i) := by
  simp only [wide_eq, map_sum, norm_sum_le]
theorem wide_nat (n : ℕ) (x : RingSk) : wide (n * x) = n * wide x := by
  rw [← nsmul_eq_mul, wide_eq, wide_eq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
theorem wide_mul (x : RingSk) {a : RingSk} {B : ℝ} (hB : 0 ≤ B) (h : ∀ σ : Emb, ‖σ a‖ ≤ B) : wide (x * a) ≤ wide x * B := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (wide_nonneg x) hB) ?_
  rw [mul_pow, wide_sq, wide_sq, sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [map_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h σ) 2) (sq_nonneg _)
theorem wide_root (x : RingSk) {a : RingSk} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : wide (a * x) ≤ wide x := by
  rw [mul_comm]
  exact (wide_mul x zero_le_one fun σ => (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) hn).le).trans_eq
    (mul_one _)
theorem wide_map (φ : Auto) (x : RingSk) : wide (φ x) = wide x := by
  have inj : Function.Injective fun σ : Emb => after σ φ := fun σ τ e => RingHom.ext fun y => by
    simpa [after] using RingHom.congr_fun e (φ.symm y)
  exact congrArg Real.sqrt ((Finite.injective_iff_bijective.1 inj).sum_comp fun σ => ‖σ x‖ ^ 2)
def rho : ℝ := √(256 * 385 * 61440) * (1 / 2 + 1 / 2 ^ 30)
theorem rho_pos : 0 < rho := by unfold rho; positivity
theorem wide_rounded (hF : Frame) {x : RingSk} {q : ℕ} (h : Rounded x q) : wide x ≤ rho * q := by
  obtain ⟨v, rfl, hv⟩ := h
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg rho_pos.le (Nat.cast_nonneg q)) ?_
  have each (a k) : (v a k : ℝ) ^ 2 ≤ ((1 / 2 + 1 / 2 ^ 30) * q) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv a k) 2
  have all : size v ^ 2 ≤ 61440 * ((1 / 2 + 1 / 2 ^ 30) * q) ^ 2 := by
    rw [size, Real.sq_sqrt (by positivity)]
    refine (sum_le_sum fun a _ => sum_le_sum fun k _ => each a k).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [wide_sq, rho, mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
  exact (hF v).2.trans ((mul_le_mul_of_nonneg_left all (by norm_num)).trans_eq (by ring))
theorem rounded_one {x : RingSk} (h : Rounded x 1) : x = 0 := by
  obtain ⟨v, rfl, hv⟩ := h
  rw [← elt_zero]
  refine congrArg RingSk.element (funext fun a => funext fun k => Int.abs_lt_one_iff.1 ?_)
  have : (|v a k| : ℝ) < 1 := (hv a k).trans_lt (by norm_num)
  exact_mod_cast this

def key (h : Hidden) (sub : Bool) : RingSk := if sub then RingSk.ofOk h.S2 else h.S
def phase (h : Hidden) (sub : Bool) : RingSk × RingSk →ₗ[RingSk] RingSk := LinearMap.fst RingSk RingSk RingSk + key h sub • LinearMap.snd RingSk RingSk RingSk
theorem phase_apply (h : Hidden) (sub : Bool) (c : RingSk × RingSk) : phase h sub c = c.1 + c.2 * key h sub := by
  simp [phase, mul_comm]
theorem phase_eq (h : Hidden) (sub : Bool) (c : RingSk × RingSk) : h.phase sub c = phase h sub c := (phase_apply h sub c).symm
theorem Congs.phase {ps c d} (H : Congs ps c d) (h : Hidden) (sub : Bool) : Cong ps (Walk.phase h sub c) (Walk.phase h sub d) :=
  fun p hp => by
    rw [phase_apply, phase_apply]
    convert dvd_add (H.1 p hp) ((H.2 p hp).mul_right (key h sub)) using 1; ring
theorem cong_iff (x y : RingSk) : Cong (primes 6 0) x y ↔ ∃ k, x = y + Q * k := by
  have e : (primes 6 0).prod = Q := by decide +kernel
  rw [Cong, ← Rows.prod_dvd_iff _ _ (by decide +kernel) fun p hp => chain_prime p (by revert p; decide +kernel), e]
  exact exists_congr fun k => sub_eq_iff_eq_add'
end Graupel.Proof.Noise.Walk
