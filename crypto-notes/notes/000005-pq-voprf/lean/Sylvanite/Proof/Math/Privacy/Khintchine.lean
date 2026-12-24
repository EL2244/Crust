import Sylvanite.Proof.Math.Privacy.Defs
import Sylvanite.Spec.Math.Projection.Defs

/-!
# Khintchine inequality for Bin_1 sums

The even moments of ∑ a i * e i, with independent Bin_1 entries e i, are at most those of a
centred Gaussian of variance (∑ a i ²) / 2.
-/

namespace Sylvanite.Privacy

open Finset Math.Projection

/-- Moment m of a centred Gaussian of variance v, divided by m!. -/
noncomputable def gcoef (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | m + 2 => v * gcoef v m / (m + 2)

theorem gcoef_conv (u v : ℝ) : ∀ m : ℕ,
    ∑ p ∈ antidiagonal m, gcoef u p.1 * gcoef v p.2 = gcoef (u + v) m
  | 0 => by simp [gcoef]
  | 1 => by simp [Finset.Nat.antidiagonal_succ, gcoef]
  | m + 2 => by
    have ih := gcoef_conv u v m
    have hm : ((m : ℝ) + 2) ≠ 0 := by positivity
    have step : ∀ (w : ℝ) (i : ℕ), ((i + 1 + 1 : ℕ) : ℝ) * gcoef w (i + 1 + 1) = w * gcoef w i := by
      intro w i
      have : ((i : ℝ) + 2) ≠ 0 := by positivity
      show _ * (w * gcoef w i / (i + 2)) = _
      push_cast; field_simp; ring
    have h1 : ∑ p ∈ antidiagonal (m + 2), (p.1 : ℝ) * gcoef u p.1 * gcoef v p.2
        = u * gcoef (u + v) m := by
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, ← ih, mul_sum]
      simp only [step]
      simp [gcoef, mul_assoc]
    have h2 : ∑ p ∈ antidiagonal (m + 2), gcoef u p.1 * ((p.2 : ℝ) * gcoef v p.2)
        = v * gcoef (u + v) m := by
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', ← ih, mul_sum]
      simp only [step]
      simp [gcoef, mul_left_comm]
    have h3 : ((m : ℝ) + 2) * ∑ p ∈ antidiagonal (m + 2), gcoef u p.1 * gcoef v p.2
        = (u + v) * gcoef (u + v) m := by
      rw [add_mul u, ← h1, ← h2, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have : (m : ℝ) + 2 = p.1 + p.2 := by exact_mod_cast (mem_antidiagonal.mp hp).symm
      rw [this]; ring
    show _ = (u + v) * gcoef (u + v) m / (m + 2)
    rw [← h3]; field_simp

theorem gcoef_even (v : ℝ) (k : ℕ) :
    gcoef v (2 * k) * (2 * k).factorial = (∏ i ∈ range k, (1 + 2 * (i : ℝ))) * v ^ k := by
  induction k with
  | zero => simp [gcoef]
  | succ k ih =>
    have : ((2 * k : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    show v * gcoef v (2 * k) / ((2 * k : ℕ) + 2) * ((2 * k + 1 + 1).factorial : ℕ) = _
    rw [Nat.factorial_succ, Nat.factorial_succ, prod_range_succ, pow_succ, mul_right_comm _ _ (_ * v),
      ← mul_assoc _ (v ^ k) v, ← ih]
    push_cast at this ⊢
    field_simp; ring

theorem gcoef_odd (v : ℝ) (k : ℕ) : gcoef v (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show v * gcoef v (2 * k + 1) / _ = 0
    simp [ih]

theorem add_pow_div_fact (x y : ℝ) (m : ℕ) : (x + y) ^ m / m.factorial
    = ∑ p ∈ antidiagonal m, x ^ p.1 / p.1.factorial * (y ^ p.2 / p.2.factorial) := by
  rw [(Commute.all x y).add_pow', sum_div]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.mp hp
  subst h
  rw [nsmul_eq_mul, Nat.cast_add_choose]
  have : ((p.1 + p.2).factorial : ℝ) ≠ 0 := by positivity
  field_simp

variable {Ω : Type*} [Fintype Ω] {e : Ω → ℤ}

theorem sum_bin1 (he : IsBin1 e) (f : ℤ → ℝ) :
    ∑ ω, f (e ω) = Fintype.card Ω * (f 0 / 2 + f 1 / 4 + f (-1) / 4) := by
  classical
  have h0 := he.zero
  have h1 := he.pos
  have h2 := he.neg
  have hall : ∀ ω, e ω = 0 ∨ e ω = 1 ∨ e ω = -1 := by
    have hd1 : Disjoint (univ.filter fun ω => e ω = 1) (univ.filter fun ω => e ω = -1) :=
      disjoint_filter.mpr fun ω _ a b => by omega
    have hd0 : Disjoint (univ.filter fun ω => e ω = 0)
        ((univ.filter fun ω => e ω = 1) ∪ (univ.filter fun ω => e ω = -1)) := by
      rw [disjoint_union_right]
      exact ⟨disjoint_filter.mpr fun ω _ a b => by omega, disjoint_filter.mpr fun ω _ a b => by omega⟩
    have hu : (univ.filter fun ω => e ω = 0) ∪
        ((univ.filter fun ω => e ω = 1) ∪ (univ.filter fun ω => e ω = -1)) = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint hd0, card_union_of_disjoint hd1]; omega
    intro ω
    have := hu ▸ mem_univ ω
    simpa using this
  have : ∀ ω, f (e ω) = (if e ω = 0 then f 0 else 0) + (if e ω = 1 then f 1 else 0)
      + (if e ω = -1 then f (-1) else 0) := by
    intro ω; rcases hall ω with h | h | h <;> simp [h]
  simp only [this, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have c0 : (#{ω | e ω = 0} : ℝ) = Fintype.card Ω / 2 := by
    rw [← h0]; push_cast; ring
  have c1 : (#{ω | e ω = 1} : ℝ) = Fintype.card Ω / 4 := by
    rw [← h1]; push_cast; ring
  have c2 : (#{ω | e ω = -1} : ℝ) = Fintype.card Ω / 4 := by
    rw [← h2]; push_cast; ring
  rw [c0, c1, c2]; ring

theorem two_pow_le_prod (k : ℕ) : (2 : ℝ) ^ (k + 1) ≤ 2 * ∏ i ∈ range (k + 1), (1 + 2 * (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ, ← mul_assoc]
    have : (0 : ℝ) ≤ k := by positivity
    apply mul_le_mul ih (by push_cast; linarith) (by norm_num) (by positivity)

theorem bin1_moment (he : IsBin1 e) (a : ℝ) (m : ℕ) :
    0 ≤ ∑ ω, (a * e ω) ^ m / m.factorial ∧
      ∑ ω, (a * e ω) ^ m / m.factorial ≤ Fintype.card Ω * gcoef (a ^ 2 / 2) m := by
  rw [sum_bin1 he fun z => (a * z) ^ m / m.factorial]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp [gcoef]; norm_num
    · have hf : (0 : ℝ) < (2 * (k + 1)).factorial := by positivity
      have hg : gcoef (a ^ 2 / 2) (2 * (k + 1)) =
          (∏ i ∈ range (k + 1), (1 + 2 * (i : ℝ))) * (a ^ 2 / 2) ^ (k + 1) /
            (2 * (k + 1)).factorial := by
        rw [← gcoef_even]; field_simp
      have hv : ((a * ((0 : ℤ) : ℝ)) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial / 2 +
          (a * ((1 : ℤ) : ℝ)) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial / 4 +
          (a * ((-1 : ℤ) : ℝ)) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial / 4)
          = (a ^ 2) ^ (k + 1) / 2 / (2 * (k + 1)).factorial := by
        simp only [pow_mul]; simp; ring
      rw [hv, hg]
      refine ⟨by positivity, ?_⟩
      gcongr
      have := two_pow_le_prod k
      have hA : 0 ≤ (a ^ 2) ^ (k + 1) := by positivity
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
  · simp [gcoef_odd, Odd.neg_pow (odd_two_mul_add_one k)]
    constructor <;> apply le_of_eq <;> ring

theorem bin1_sum_moment (he : IsBin1 e) (κ : Type) [Fintype κ] :
    ∀ [DecidableEq κ] (a : κ → ℝ) (m : ℕ),
    0 ≤ ∑ r : κ → Ω, (∑ i, a i * e (r i)) ^ m / m.factorial ∧
      ∑ r : κ → Ω, (∑ i, a i * e (r i)) ^ m / m.factorial
        ≤ (Fintype.card Ω : ℝ) ^ Fintype.card κ * gcoef ((∑ i, a i ^ 2) / 2) m := by
  refine Fintype.induction_empty_option (P := fun κ _ => ∀ [DecidableEq κ] (a : κ → ℝ) (m : ℕ),
    0 ≤ ∑ r : κ → Ω, (∑ i, a i * e (r i)) ^ m / m.factorial ∧
      ∑ r : κ → Ω, (∑ i, a i * e (r i)) ^ m / m.factorial
        ≤ (Fintype.card Ω : ℝ) ^ Fintype.card κ * gcoef ((∑ i, a i ^ 2) / 2) m) ?_ ?_ ?_ κ
  · intro ι κ _ φ ih _ a m
    classical
    let _ : Fintype ι := Fintype.ofEquiv κ φ.symm
    have h := ih (fun i => a (φ i)) m
    have e1 : ∑ r : κ → Ω, (∑ i, a i * e (r i)) ^ m / m.factorial
        = ∑ r : ι → Ω, (∑ i, a (φ i) * e (r i)) ^ m / (m.factorial : ℝ) := by
      rw [← (φ.arrowCongr (Equiv.refl Ω)).sum_comp]
      refine sum_congr rfl fun r _ => ?_
      rw [← φ.sum_comp]; simp
    rw [e1, ← φ.sum_comp fun i => a i ^ 2, ← Fintype.card_congr φ]
    exact h
  · intro _ a m
    rcases m with _ | _ | m <;> simp [gcoef]
  · intro ι _ ih _ a m
    classical
    have e1 : ∑ r : Option ι → Ω, (∑ i, a i * e (r i)) ^ m / m.factorial
        = ∑ p ∈ antidiagonal m, (∑ ω, (a none * e ω) ^ p.1 / (p.1.factorial : ℝ)) *
          ∑ r : ι → Ω, (∑ i, a (some i) * e (r i)) ^ p.2 / (p.2.factorial : ℝ) := by
      rw [← (Equiv.piOptionEquivProd (β := fun _ : Option ι => Ω)).symm.sum_comp,
        Fintype.sum_prod_type]
      simp only [Fintype.sum_option, add_pow_div_fact, sum_mul_sum]
      simp only [Equiv.piOptionEquivProd_symm_apply]
      rw [sum_comm (s := antidiagonal m)]
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_comm]
    rw [e1]
    refine ⟨sum_nonneg fun p _ => mul_nonneg (bin1_moment he _ _).1 (ih _ _).1, ?_⟩
    rw [Fintype.sum_option, add_div, ← gcoef_conv, mul_sum, Fintype.card_option]
    refine sum_le_sum fun p _ => ?_
    refine (mul_le_mul (bin1_moment he _ _).2 (ih _ _).2 (ih _ _).1
      ((bin1_moment he _ _).1.trans (bin1_moment he _ _).2)).trans_eq ?_
    ring

/-- Khintchine's inequality with the Gaussian constant, for Bin_1 entries (variance 1/2). -/
theorem khintchine (he : IsBin1 e) {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ℝ) (k : ℕ) :
    ∑ r : κ → Ω, (∑ i, a i * e (r i)) ^ (2 * k) ≤ Fintype.card (κ → Ω) *
      ((∏ i ∈ range k, (1 + 2 * (i : ℝ))) * ((∑ i, a i ^ 2) / 2) ^ k) := by
  let φ := (Fintype.equivFin κ).symm
  have h := (bin1_sum_moment he (Fin (Fintype.card κ)) (fun i => a (φ i)) (2 * k)).2
  have e1 : ∑ r : κ → Ω, (∑ i, a i * e (r i)) ^ (2 * k)
      = ∑ r : Fin (Fintype.card κ) → Ω, (∑ i, a (φ i) * e (r i)) ^ (2 * k) := by
    rw [← (φ.arrowCongr (Equiv.refl Ω)).sum_comp]
    refine sum_congr rfl fun r _ => ?_
    rw [← φ.sum_comp]; simp
  rw [← sum_div, div_le_iff₀ (by positivity), mul_assoc, gcoef_even, φ.sum_comp fun i => a i ^ 2,
    Fintype.card_fin] at h
  rw [e1, Fintype.card_fun]; push_cast; exact h

end Sylvanite.Privacy
