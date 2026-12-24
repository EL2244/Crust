import Signer.Lattice
import Signer.Seeds
/-! One attempt against its simulation, with the bound named through Δ; the laws have mass 1; Δ is not small for the zero matrix. -/
namespace MlDsa.Signer
open Skel Classical Finset Skel.Dist Lat Rejected.Lat
open Problems (Mat matLaw)
open Problems.PF (draws_mass unifNat_mass mass_map)

theorem maskLaw_mass : maskLaw.mass = 1 := draws_mass ((mass_map _ _).trans (unifNat_mass (by decide))) _ _
theorem passLaw_mass (r : Req) : (passLaw r.b).mass = 1 :=
  draws_mass ((mass_map _ _).trans (unifNat_mass (by have := r.b.2; omega))) _ _
theorem simView_mass (A : Mat) (chal t r y) : (simView A chal t r y).mass = 1 := by
  unfold simView mass
  rw [E_bind, E_congr _ (g := fun _ => 1) fun m => by rw [E_map]; exact passLaw_mass r]
  exact maskLaw_mass
attribute [local irreducible] D matLaw rejA simView
theorem above {n : Nat} (m : Rejected.avg univ D ≤ 1 / 2 ^ n) :
    ∃ χ : Mat → Rat, (∀ A, 2 * D (rejA A) ≤ χ A) ∧ matLaw.E χ ≤ 4 / 2 ^ n := by
  have pos := pos_pow2 n
  have e : ((4 / 2 ^ n : ℚ) : ℝ) = 4 * (1 / 2 ^ n) := by rw [cast_pow2, mul_one_div]; rfl
  generalize (1 : ℝ) / 2 ^ n = x at pos m e
  choose d h1 h2 using fun M => exists_rat_btwn (lt_add_of_pos_right (2 * D M) pos)
  refine ⟨fun A => d (rejA A), fun A => (h1 _).le, (Rat.cast_le (K := ℝ)).1 ?_⟩
  rw [mat_avg d, e]
  refine le_trans (avg_mono _ fun M => (h2 M).le) ?_
  rw [avg_lin ⟨fun _ _ _ => 0, mem_univ _⟩]
  generalize Rejected.avg univ D = a at m
  linarith
theorem guessed (A : Mat) (chal t r y) (f : View → List Int) :
    (simView A chal t r y).Pr (fun p => decide (p.1.z = none ∧ f p.1 = p.2)) ≤ 1 / 2 ^ 6000 := by
  have g := guess A chal t r y (fun v z => if f v = z then 1 else 0) 1 (fun v z => by split <;> decide) fun v l hl => by
    by_cases c : f v ∈ l
    · rw [lsum_ite_eq hl c fun _ => 1]
    · rw [lsum_congr (g := fun _ => 0) fun x hx => if_neg fun (e : f v = x) => c (e ▸ hx), lsum_zero]; decide
  generalize (1 : Rat) / 2 ^ 6000 = c at g ⊢
  refine Rat.le_trans (E_mono _ fun p => ?_) g
  by_cases a : p.1.z = none <;> by_cases b : f p.1 = p.2 <;> simp [a, b]
end MlDsa.Signer

namespace Rejected
open Finset Real
theorem w_one {a : ℝ} (h0 : 0 < a) (h : a ≤ 2 ^ 20) : w a (1 : Zq) = 1 := by
  have e : |(1 : Zq).valMinAbs| = 1 := by decide +kernel
  have hq : ((q : ℕ) : ℝ) = 8380417 := by unfold q; norm_num
  unfold w
  rw [if_neg (by decide +kernel), e, hq, Int.cast_one, mul_one]
  have p := pi_le_four
  have x0 : 0 < π / 8380417 := div_pos pi_pos (by norm_num)
  have s0 := sin_pos_of_pos_of_le_two x0 (by rw [div_le_iff₀ (by norm_num)]; linarith)
  have s1 : sin (π / 8380417) ≤ 1 / 2 ^ 20 := (sin_lt x0).le.trans (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith)
  refine min_eq_left ?_
  rw [le_div_iff₀ (mul_pos h0 s0), one_mul]
  have := mul_le_mul h s1 s0.le (by norm_num)
  linarith
theorem one_le_Delta {k l : ℕ} {a b : ℝ} (h0 : 0 < a) (h : a ≤ 2 ^ 20) (hb : 0 < b) :
    1 ≤ Delta a b (flat (fun _ _ _ => 0 : Mat (k + 1) l)) := by
  have z : ∀ κ : Vec (k + 1), W b (app (fun i j => flat (fun _ _ _ => 0 : Mat (k + 1) l) j i) κ) = 1 := fun κ =>
    prod_eq_one fun i _ => by
      have : app (fun i j => flat (fun _ _ _ => 0 : Mat (k + 1) l) j i) κ i = 0 := sum_eq_zero fun j _ => by
        dsimp only [flat, nega]; split <;> simp
      rw [this]; exact if_pos rfl
  have m : (fun _ => 1 : Vec (k + 1)) ∈ univ.erase (0 : Vec (k + 1)) :=
    mem_erase.2 ⟨fun e => absurd (congrFun e (0, 0)) (show ¬ (1 : Zq) = 0 by decide +kernel), mem_univ _⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun κ => W a κ * W b (app (fun i j => flat (fun _ _ _ => 0 : Mat (k + 1) l) j i) κ))
    (fun _ _ => mul_nonneg (prod_nonneg fun _ _ => w_nonneg h0 _) (prod_nonneg fun _ _ => w_nonneg hb _)) (by convert m))
  rw [z, mul_one]
  exact (prod_eq_one fun _ _ => w_one h0 h).symm
theorem Lat.D_zero : 1 ≤ Lat.D fun _ _ _ => 0 := one_le_Delta (by norm_num) (by norm_num) (by norm_num)
end Rejected
