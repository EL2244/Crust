import Graupel.Proof.HeadThetaCheck
import Graupel.Proof.HeadThetaNode
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Theta
open Finset Complex Real

theorem nat_eq : natScale = 93954437972059348050 / 1488938569 := by norm_num [natScale, natUnits]
theorem nat_pos : 0 < natScale := by rw [nat_eq]; norm_num

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by rw [cis, mul_comm]; exact norm_exp_ofReal_mul_I x

theorem hasSum_mass (n : ℕ) (f : ℤ → ℂ) :
    HasSum (fun y => (mass n y : ℂ) * f y) (uniformMean fun φ : UnitDraws n => f (unitSum φ)) := by
  have h := (hasSum_sum (s := (univ : Finset (UnitDraws n))) fun φ _ =>
    hasSum_ite_eq (unitSum φ) (f (unitSum φ))).div_const (Fintype.card (UnitDraws n) : ℂ)
  have e : ∀ y, (mass n y : ℂ) * f y =
      (∑ φ : UnitDraws n, if y = unitSum φ then f (unitSum φ) else 0) / (Fintype.card (UnitDraws n) : ℂ) := fun y => by
    rw [mass, uniformMean, ofReal_div, ofReal_sum, ofReal_natCast, div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun φ _ => ?_
    by_cases h : unitSum φ = y
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [e]
  exact h

theorem norm_square (n A : ℕ) (x : ℝ) : ‖squareTransform n A x‖ ≤ 1 := by
  rw [squareTransform, uniformMean, norm_div, Complex.norm_natCast]
  refine div_le_one_of_le₀ ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  simp [norm_cis]

theorem square_close {n A : ℕ} {g : ℤ → ℝ} {x ε : ℝ} {M : ℂ} (h : ∀ s : Finset ℤ, ∑ y ∈ s, |mass n y - g y| ≤ ε)
    (hM : HasSum (fun y : ℤ => (g y : ℂ) * cis (x * (A * y ^ 2))) M) : ‖squareTransform n A x - M‖ ≤ ε := by
  have s := (hasSum_mass n fun y : ℤ => cis (x * (A * y ^ 2))).sub hM
  refine le_of_tendsto' s.norm fun t => (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (h t))
  refine sum_congr rfl fun y _ => ?_
  rw [← sub_mul, norm_mul, norm_cis, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]

theorem mix_sum {cs : List ℤ} {C : ℚ} (hd : MixData cs C) {A : ℕ} (hA : 0 < A) {x Y : ℝ} {q : ℂ}
    (hy : 47 / 10 ≤ Y / (11 / 10 + (x * natScale) ^ 2)) (hb : Y ≤ π ^ 2 / (A / natScale) * (123 / 128))
    (hq : q ^ 2 = (1 - I * (x * natScale : ℝ))⁻¹) (hq' : 0 < q.re) :
    ∃ m, HasSum (fun y : ℤ => (mix cs A y : ℂ) * cis (x * (A * y ^ 2))) (q * m) ∧
      ‖m - ev (1 - I * (x * natScale : ℝ))⁻¹ (mixed cs)‖ ≤
        33 / 10 ^ 20 + C * (2061 / 1000) * rexp (-(Y / (11 / 10 + (x * natScale) ^ 2))) := by
  obtain ⟨d1, d2, d3, -⟩ := hd
  have hn := nat_pos
  have hz : ‖(1 - I * (x * natScale : ℝ))⁻¹‖ ≤ ((1 : ℚ) : ℝ) := by simpa using norm_zed_le (x * natScale)
  have one : ∀ r ∈ range 11, _ := fun r hr => node_bound (l := A / natScale) (s := (node r : ℚ)) (g := (gap r : ℚ))
    (T := ev (1 - I * (x * natScale : ℝ))⁻¹ (cut r)) (by positivity)
    (by
      have : (r : ℝ) ≤ 10 := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      rw [node, abs_le]; push_cast; constructor <;> linarith) hy hb hq hq'
    (by simpa [ev_sub, ev] using ev_le_of hz (d1 r (mem_range.1 hr)))
    (by simpa [ev_sub, ev_mul, ev, gap] using ev_le hz (sub (mul (mul (cut r) (cut r)) [1, node r]) [1]))
  choose! m h1 h2 using one
  have s := hasSum_sum fun r hr => (h1 r hr).mul_left (co cs r : ℂ)
  refine ⟨∑ r ∈ range 11, co cs r * m r, ?_, ?_⟩
  · have e : ∀ y : ℤ, (mix cs A y : ℂ) * cis (x * (A * y ^ 2)) = ∑ r ∈ range 11, (co cs r : ℂ) *
        (((√(π / (A / natScale)))⁻¹ : ℝ) * cexp (-((A / natScale : ℝ) * (1 + ((node r : ℚ) : ℝ) - I * (x * natScale : ℝ))) * y ^ 2)) := by
      intro y
      rw [mix, ofReal_mul, ofReal_sum, mul_assoc, sum_mul, mul_sum, div_div_eq_mul_div]
      refine sum_congr rfl fun r _ => ?_
      have hn' : (natScale : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [cis, ofReal_mul, ofReal_exp, mul_assoc, ← Complex.exp_add, mul_left_comm, ofReal_ratCast]
      congr 3
      generalize natScale = N at hn' ⊢
      rw [node]; push_cast; field_simp; ring
    simp only [e]
    rw [mul_sum]
    simpa only [mul_left_comm] using s
  · rw [mixed, ev_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have e1 : ∑ r ∈ range 11, |(co cs r : ℝ)| ≤ C := by exact_mod_cast d2
    have e2 : ∑ r ∈ range 11, |(co cs r : ℝ)| * gap r ≤ 3 / 10 ^ 19 := by
      have := (Rat.cast_le (K := ℝ)).2 d3
      push_cast at this; exact this
    have hr := Real.exp_pos (-(Y / (11 / 10 + (x * natScale) ^ 2)))
    generalize rexp (-(Y / (11 / 10 + (x * natScale) ^ 2))) = ρ at *
    calc _ ≤ ∑ r ∈ range 11, (11 / 10 * (|(co cs r : ℝ)| * gap r) + |(co cs r : ℝ)| * (2061 / 1000 * ρ)) := by
          refine sum_le_sum fun r hr => ?_
          rw [ev_smul, ← mul_sub, norm_mul, ← ofReal_ratCast, norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (h2 r hr) (abs_nonneg _)).trans (le_of_eq (by ring))
      _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul, mul_assoc]
          exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right e1 (by positivity))
end Graupel.Proof.Head.Theta
