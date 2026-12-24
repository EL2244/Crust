import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.JointTest.Proof.SteerFit
import Ml87.Glaze.Common.Tools.ChallengeLaw
-- A copy of `Glaze.Game.Proof.Untested.NarrowRoots` at the constants of ML-DSA-87.
/-! # Admissible challenges have the same mean energy at each root -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Narrow
open Common hiding Vec
open Finset Classical JointTest JointTest.Proof Glaze.Proof Matrix Real
open scoped ENNReal
attribute [local irreducible] Challenge.ball Ball Challenge.sampleInBall sampleInBall

/-- The energy of a challenge at a root. -/
def energy (c : Chal) (j : Fin 256) : ℝ := ‖value (fun k => (c k : ℝ)) j‖ ^ 2
theorem quartic (c : Chal) : ((∑ t, polyMul c (conjugate c) t ^ 2 : ℤ) : ℝ) = avg fun j => energy c j * energy c j := by
  have e (t : Fin 256) : ((polyMul c (conjugate c) t : ℤ) : ℝ) = (times (fun i => (c i : ℝ)) *ᵥ fun i => (conjugate c i : ℝ)) t := by
    simp only [polyMul, times, mulVec, dotProduct]
    push_cast
    rfl
  push_cast
  simp only [e, sq_times, value_conjugate, Complex.norm_conj, energy]
theorem avg_energy {c : Chal} (h : Fit c) : ∑ j, energy c j = 256 * 60 := by
  have h1 : ∑ k, (c k : ℝ) ^ 2 = 60 := by exact_mod_cast h.1
  have p := (avg_value_sq _).trans h1
  rw [avg, div_eq_iff (by norm_num)] at p
  exact p.trans (mul_comm ..)
theorem sum_abs {c : Chal} (h : Fit c) : ∑ k, |c k| = 60 := h.1 ▸ sum_congr rfl fun k _ => by
  have := h.2.2 k
  rcases abs_cases (c k) with a | a <;> (have : c k = -1 ∨ c k = 0 ∨ c k = 1 := by omega) <;> rcases this with e | e | e <;> simp [e]
theorem energy_le {c : Chal} (h : Fit c) (j : Fin 256) : energy c j ≤ 3600 := by
  have : ‖value (fun k => (c k : ℝ)) j‖ ≤ 60 := by
    refine (norm_sum_le ..).trans (le_of_eq ?_)
    simp only [norm_mul, norm_pow, norm_root, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast sum_abs h
  exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (by norm_num)
theorem fit_mem {c : Chal} (h : Fit c) : c ∈ Ball := by
  have t (k) : c k = -1 ∨ c k = 0 ∨ c k = 1 := by have := abs_le.1 (h.2.2 k); omega
  rw [Challenge.ball_eq, Challenge.mem_ball]
  refine ⟨t, ?_⟩
  have : ((Challenge.weight c : ℕ) : ℤ) = 60 := by
    rw [← h.1, Challenge.weight, card_filter]
    push_cast
    exact sum_congr rfl fun k _ => by rcases t k with e | e | e <;> simp [e]
  exact_mod_cast this

/-! ## The map from `X` to an odd power of `X` -/
variable (j : Fin 256)
theorem step_inj (a : ℕ) : Function.Injective fun e : Fin 256 => (⟨((2 * j.val + 1) * e.val + a) % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256) :=
  fun e e' h => by
    have c : Nat.Coprime 256 (2 * j.val + 1) := Nat.Coprime.pow_left 8 (Nat.coprime_two_left.2 (odd_two_mul_add_one _))
    have m : (2 * j.val + 1) * e.val + a ≡ (2 * j.val + 1) * e'.val + a [MOD 256] := congrArg Fin.val h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime c (Nat.ModEq.add_right_cancel' a m)) e.2 e'.2)
/-- `e ↦ (2 j + 1) e + a` modulo 256. -/
def turn (a : ℕ) : Fin 256 ≃ Fin 256 := .ofBijective _ (Finite.injective_iff_bijective.1 (step_inj j a))
theorem turn_val (a : ℕ) (e : Fin 256) : (turn j a e).val = ((2 * j.val + 1) * e.val + a) % 256 := rfl
theorem root_base (i : Fin 256) : root i = root 0 ^ (2 * i.val + 1) := by
  rw [root, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  simp only [Fin.val_zero, Nat.cast_zero]
  ring
theorem root_turn (i : Fin 256) : root i ^ (2 * j.val + 1) = root (turn j j i) := by
  have z : root 0 ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, root_pow]; norm_num
  rw [root_base i, root_base (turn j j i), ← pow_mul, turn_val,
    show (2 * i.val + 1) * (2 * j.val + 1) = 2 * (((2 * j.val + 1) * i.val + j) % 256) + 1 + 512 * (((2 * j.val + 1) * i.val + j) / 256) by
      have := Nat.mod_add_div ((2 * j.val + 1) * i.val + j) 256
      linarith, pow_add, pow_mul _ 512, z, one_pow, mul_one]
/-- `c(X^(2 j + 1))`. -/
def lifted (c : Chal) : Chal := fun k => (-1) ^ ((2 * j.val + 1) * ((turn j 0).symm k).val / 256) * c ((turn j 0).symm k)
theorem value_lifted (c : Chal) (i : Fin 256) : value (fun k => (lifted j c k : ℝ)) i = value (fun k => (c k : ℝ)) (turn j j i) := by
  rw [value, value, ← (turn j 0).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  rw [← root_turn, ← pow_mul, lifted, Equiv.symm_apply_apply, turn_val, add_zero]
  conv_rhs => rw [← Nat.mod_add_div ((2 * j.val + 1) * e.val) 256, pow_add, pow_mul, root_pow]
  push_cast
  ring
theorem abs_lifted (c : Chal) (k) : |lifted j c k| = |c ((turn j 0).symm k)| := by simp [lifted, abs_mul]
theorem fit_lifted {c : Chal} (h : Fit c) : Fit (lifted j c) := by
  refine ⟨?_, ?_, fun k => (abs_lifted j c k).trans_le (h.2.2 _)⟩
  · rw [← h.1, ← (turn j 0).symm.sum_comp fun k => c k ^ 2]
    exact sum_congr rfl fun k _ => by rw [← sq_abs, abs_lifted, sq_abs]
  · have : ∑ t, polyMul (lifted j c) (conjugate (lifted j c)) t ^ 2 = ∑ t, polyMul c (conjugate c) t ^ 2 := by
      rw [← Int.cast_inj (α := ℝ), quartic, quartic, avg, avg, ← (turn j j).sum_comp fun i => energy c i * energy c i]
      simp only [energy, value_lifted]
    rw [this]; exact h.2.1
theorem lifted_inj : Function.Injective (lifted j) := fun c c' h => funext fun e => by
  have := congrFun h (turn j 0 e)
  simpa [lifted] using this
/-- The admissible challenges. -/
def fits : Finset Chal := Ball.filter Fit
theorem mem_fits {c : Chal} : c ∈ fits ↔ Fit c := ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨fit_mem h, h⟩⟩
theorem sum_root : ∑ c ∈ fits, energy c j = ∑ c ∈ fits, energy c 0 := by
  have e : fits.image (lifted j) = fits := eq_of_subset_of_card_le
    (image_subset_iff.2 fun c h => mem_fits.2 (fit_lifted j (mem_fits.1 h))) (card_image_of_injective _ (lifted_inj j)).ge
  conv_rhs => rw [← e, sum_image fun _ _ _ _ h => lifted_inj j h]
  refine sum_congr rfl fun c _ => ?_
  rw [energy, energy, value_lifted]
  congr 3
  exact Fin.ext (by rw [turn_val]; simp [Nat.mod_eq_of_lt j.2])
theorem sum_energy : ∑ c ∈ fits, energy c j = 60 * #fits := by
  have a : ∑ i, ∑ c ∈ fits, energy c i = ∑ c ∈ fits, (256 * 60 : ℝ) := by
    rw [sum_comm]; exact sum_congr rfl fun c h => avg_energy (mem_fits.1 h)
  simp only [fun i => sum_root i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  rw [sum_root]
  push_cast at a
  linarith

/-! ## A uniform answer of the hash -/
open Challenge in
theorem mean_fits (h : Chal → ℝ≥0∞) : mean (Common.unif Out) (fun o => ind (Suffices o ∧ Fit (Common.sampleInBall o)) * h (Common.sampleInBall o)) =
    (mean (Common.unif Out) (fun o => ind (Suffices o)) * (#Ball : ℝ≥0∞)⁻¹) * ∑ c ∈ fits, h c := by
  have hb0 : (#Ball : ℝ≥0∞) ≠ 0 := by exact_mod_cast Ball_nonempty.card_pos.ne'
  have e (o : Out) : ind (Suffices o ∧ Fit (Common.sampleInBall o)) * h (Common.sampleInBall o) =
      ∑ c ∈ fits, ind (Suffices o ∧ Common.sampleInBall o = c) * h c := by
    by_cases f : Fit (Common.sampleInBall o)
    · rw [sum_eq_single_of_mem _ (mem_fits.2 f) fun c _ ne => by rw [ind_neg fun x => ne x.2.symm, zero_mul]]
      simp only [f, and_true]
    · rw [ind_neg fun x => f x.2, zero_mul, sum_eq_zero fun c hc => by rw [ind_neg fun x : _ ∧ _ => f (by rw [x.2]; exact mem_fits.1 hc), zero_mul]]
  simp only [e]
  rw [mean_sum, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [mean_mul_const, ← mass_suffices (mem_filter.1 hc).1, mul_assoc _ _ (_ : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel hb0 (by simp), mul_one]
/-- The mean energy of an admissible challenge is 60 at each root. -/
theorem mean_energy : 60 * .ofReal admissible ≤
    mean (Common.unif Out) (fun o => ind (Fit (sampleInBall o)) * .ofReal (energy (sampleInBall o) j)) + 60 * (1 / 2 ^ 300) := by
  have a := mean_fits fun c => .ofReal (energy c j)
  have b := mean_fits fun _ => 1
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun c => energy c j) fun c _ => sq_nonneg _, sum_energy, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat, mul_left_comm] at a
  simp only [mul_one, sum_const, nsmul_eq_mul] at b
  rw [← b] at a
  rw [admissible, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  calc _ ≤ 60 * (mean (Common.unif Out) (fun o => ind (Challenge.Suffices o ∧ Fit (sampleInBall o))) + 1 / 2 ^ 300) := by
        gcongr
        refine (mean_ind_mono _ fun o _ f => ?_).trans ((mean_ind_or_le _ _ _).trans (add_le_add le_rfl runs_out))
        by_cases s : Challenge.Suffices o
        exacts [.inl ⟨s, f⟩, .inr s]
    _ ≤ _ := by
        rw [mul_add, ← a]
        gcongr
        exact mean_mono _ fun o _ => mul_le_mul_left (ind_mono And.right) _

end Glaze.Game.Untested.Proof.Narrow
