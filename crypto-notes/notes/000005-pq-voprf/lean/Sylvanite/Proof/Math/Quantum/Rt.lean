import Sylvanite.Spec.Lemmas.Math.Quantum.Rt
import Sylvanite.Proof.Math.Quantum.Defs
import Sylvanite.Proof.Math.Oracle.Basic
/-! Square roots in `ℝ≥0∞`, Minkowski's inequality, and squared lengths. -/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} [Fintype B] {α ι : Type}

@[simp] theorem rt_top : rt ∞ = ∞ := by simp [rt]
theorem rt_mul_self (x : ℝ≥0∞) : rt x * rt x = x := by rw [← sq, rt_sq]
theorem rt_le_iff {x y : ℝ≥0∞} : rt x ≤ y ↔ x ≤ y ^ 2 := ⟨le_sq_of_rt_le, rt_le_of_le_sq⟩
theorem le_rt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) : x ≤ rt y := (rt_of_sq x).ge.trans (rt_mono h)
theorem rt_le_rt_iff {x y : ℝ≥0∞} : rt x ≤ rt y ↔ x ≤ y := by rw [rt_le_iff, rt_sq]
theorem rt_le_one {x : ℝ≥0∞} (h : x ≤ 1) : rt x ≤ 1 := (rt_mono h).trans_eq rt_one
theorem two_mul_le_sq (u v : ℝ≥0∞) : 2 * u * v ≤ u ^ 2 + v ^ 2 := by
  rcases eq_or_ne u ∞ with rfl | hu
  · simp
  rcases eq_or_ne v ∞ with rfl | hv
  · simp
  lift u to NNReal using hu
  lift v to NNReal using hv
  norm_cast
  exact_mod_cast two_mul_le_add_sq (u : ℝ) v

/-- Cauchy-Schwarz for two terms. -/
theorem rt_mul_add_le (m n a b : ℝ≥0∞) : rt (m * a) + rt (n * b) ≤ rt ((m + n) * (a + b)) := by
  refine le_rt_of_sq_le ?_
  have h := two_mul_le_sq (rt (n * a)) (rt (m * b))
  rw [rt_sq, rt_sq] at h
  have e : rt (m * a) * rt (n * b) = rt (n * a) * rt (m * b) := by
    rw [← rt_mul, ← rt_mul]; congr 1; ring
  calc (rt (m * a) + rt (n * b)) ^ 2
      = m * a + 2 * rt (n * a) * rt (m * b) + n * b := by
        rw [add_sq, rt_sq, rt_sq, mul_assoc 2, mul_assoc 2, e]
    _ ≤ m * a + (n * a + m * b) + n * b := by gcongr
    _ = _ := by ring

/-- From amplitude to probability. -/
theorem le_add_of_rt {p p' d : ℝ≥0∞} (h : rt p ≤ rt p' + d) (hp : p ≤ 1) : p ≤ p' + 2 * d := by
  rcases le_total p p' with h' | h'
  · exact h'.trans le_self_add
  have h1 := rt_le_one hp
  calc p = rt p * rt p := (rt_mul_self p).symm
    _ ≤ rt p * rt p' + rt p * d := by rw [← mul_add]; gcongr
    _ ≤ (rt p' + d) * rt p' + 1 * d := by gcongr
    _ = p' + (d * rt p' + d) := by rw [add_mul, rt_mul_self, one_mul, add_assoc]
    _ ≤ p' + (d * 1 + d) := by gcongr; exact (rt_mono h').trans h1
    _ = _ := by ring

/-! ### Squared lengths -/

@[simp] theorem nsq_zero : nsq (0 : Vec B) = 0 := by simp [nsq]
theorem nsq_ne_top (ψ : Vec B) : nsq ψ ≠ ∞ := by simp [nsq]
@[simp] theorem nsq_neg (ψ : Vec B) : nsq (-ψ) = nsq ψ := by simp [nsq]
theorem rt_nsq_sub (ψ φ : Vec B) : rt (nsq (ψ - φ)) ≤ rt (nsq ψ) + rt (nsq φ) := by
  rw [sub_eq_add_neg, ← nsq_neg φ]; exact rt_nsq_add _ _

theorem nsq_comp_equiv {B' : Type} [Fintype B'] (e : B' ≃ B) (ψ : Vec B) :
    nsq (fun b => ψ (e b)) = nsq ψ := Equiv.sum_comp e fun b => ‖ψ b‖ₑ ^ 2

end Sylvanite.Quantum
