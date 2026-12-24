import MoulinMajority.Live.Hints.Proof.PairsPlan
/-! # One pair of low offsets

A share of the places can be read as drawn from one law that does not depend on the pair. Their sum is spread out, so the
total is seldom near the bound. -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games Polynomial
open scoped ENNReal BigOperators

namespace Subsets
/-- The sum of the coefficients of a polynomial, weighted by G. -/
def weigh (G : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.lsum fun j => LinearMap.mulRight ℝ (G j)
theorem weigh_eq (G : ℕ → ℝ) (P : ℝ[X]) : weigh G P = ∑ j ∈ P.support, P.coeff j * G j := rfl
theorem weigh_monomial (G : ℕ → ℝ) (j : ℕ) (a : ℝ) : weigh G (monomial j a) = a * G j := by
  rw [weigh, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]; rfl
theorem weigh_shift (G : ℕ → ℝ) (y : ℕ) (a : ℝ) (P : ℝ[X]) : weigh G (monomial y a * P) = a * weigh (fun j => G (y + j)) P := by
  induction P using Polynomial.induction_on' with
  | add p r hp hr => rw [mul_add, map_add, map_add, hp, hr, mul_add]
  | monomial j b => rw [monomial_mul_monomial, weigh_monomial, weigh_monomial, mul_assoc]
/-- No coefficient is negative. -/
def Plus (P : ℝ[X]) : Prop := ∀ j, 0 ≤ P.coeff j
theorem Plus.mul {P R : ℝ[X]} (h : Plus P) (h' : Plus R) : Plus (P * R) := fun j => by
  rw [coeff_mul]; exact sum_nonneg fun _ _ => mul_nonneg (h _) (h' _)
theorem plus_one : Plus 1 := fun j => by rw [coeff_one]; split_ifs <;> norm_num
theorem plus_prod {ι : Type} (s : Finset ι) {P : ι → ℝ[X]} (h : ∀ i, Plus (P i)) : Plus (∏ i ∈ s, P i) :=
  prod_induction _ Plus (fun _ _ => Plus.mul) plus_one fun i _ => h i
theorem Plus.pow {P : ℝ[X]} (h : Plus P) : ∀ n, Plus (P ^ n)
  | 0 => by rw [pow_zero]; exact plus_one
  | n + 1 => by rw [pow_succ]; exact (h.pow n).mul h
theorem plus_sum {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (s : α → ℕ) : Plus (∑ x, monomial (s x) (f x)) := fun j => by
  rw [finsetSum_coeff]
  exact sum_nonneg fun x _ => by rw [coeff_monomial]; split_ifs; exacts [h x, le_rfl]
theorem weigh_mul_le {G : ℕ → ℝ} {W P : ℝ[X]} {Q : ℝ} (hW : Plus W) (h : ∀ y, weigh (fun j => G (y + j)) P ≤ Q) :
    weigh G (W * P) ≤ Q * W.eval 1 := by
  have e : W.eval 1 = ∑ y ∈ W.support, W.coeff y := by rw [eval_eq_sum, Polynomial.sum_def]; simp
  conv_lhs => rw [W.as_sum_support]
  rw [e, sum_mul, map_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [weigh_shift, mul_comm Q]
  exact mul_le_mul_of_nonneg_left (h y) (hW y)
theorem weigh_le {G : ℕ → ℝ} {W : ℝ[X]} (hW : Plus W) (h : ∀ t, G t ≤ 1) : weigh G W ≤ W.eval 1 := by
  have := weigh_mul_le (G := G) (P := 1) (Q := 1) hW fun y => by
    rw [← monomial_zero_one, weigh_monomial, one_mul]; exact h _
  rwa [mul_one, one_mul] at this
theorem prod_sum_monomial {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (μ : ι → α → ℝ) (s : ι → α → ℕ) :
    ∏ i, ∑ x, monomial (s i x) (μ i x) = ∑ r : ι → α, monomial (∑ i, s i (r i)) (∏ i, μ i (r i)) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun r _ => ?_
  simp only [← C_mul_X_pow_eq_monomial, prod_mul_distrib, prod_pow_eq_pow_sum, map_prod]

theorem spread_out {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (μ ν : ι → α → ℝ) (s : ι → α → ℕ) {N : ℝ[X]}
    {g γ z Q : ℝ} (H : ι → ℝ) {G : ℕ → ℝ} {m₀ : ℕ} (hN : Plus N) (N1 : N.eval 1 = 1)
    (hν : ∀ i, ∑ x, monomial (s i x) (ν i x) = N) (g0 : 0 ≤ g) (hr : ∀ i x, g * ν i x ≤ μ i x) (hH : ∀ i, ∑ x, μ i x ≤ H i)
    (hγ : ∀ i, γ * H i ≤ g) (G1 : ∀ t, G t ≤ 1) (Q0 : 0 ≤ Q) (hQ : ∀ y, weigh (fun j => G (y + j)) (N ^ m₀) ≤ Q)
    (z0 : 0 < z) (z1 : z ≤ 1) :
    ∑ r : ι → α, (∏ i, μ i (r i)) * G (∑ i, s i (r i)) ≤ (Q + z⁻¹ ^ m₀ * (1 - γ * (1 - z)) ^ Fintype.card ι) * ∏ i, H i := by
  let R (i : ι) : ℝ[X] := ∑ x, monomial (s i x) (μ i x - g * ν i x)
  have hR (i) : Plus (R i) := plus_sum (fun x => sub_nonneg.2 (hr i x)) _
  have split (i) : ∑ x, monomial (s i x) (μ i x) = C g * N + R i := by
    rw [← hν i, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [C_mul_monomial, ← map_add]; congr 1; ring
  have ev (f : α → ℝ) (i) : (∑ x, monomial (s i x) (f x) : ℝ[X]).eval 1 = ∑ x, f x := by simp [eval_finsetSum]
  have e0 (i) : 0 ≤ (R i).eval 1 := by rw [ev]; exact sum_nonneg fun x _ => sub_nonneg.2 (hr i x)
  have e1 (i) : g + (R i).eval 1 ≤ H i := by
    have := congrArg (eval 1) (split i)
    rw [ev, eval_add, eval_mul, eval_C, N1, mul_one] at this
    linarith [hH i]
  have one (T : Finset ι) : weigh G ((∏ _i ∈ T, C g * N) * ∏ i ∈ univ \ T, R i) ≤
      Q * ((∏ _i ∈ T, g) * ∏ i ∈ univ \ T, (R i).eval 1) + z⁻¹ ^ m₀ * ((∏ _i ∈ T, z * g) * ∏ i ∈ univ \ T, (R i).eval 1) := by
    have p0 : 0 ≤ ∏ i ∈ univ \ T, (R i).eval 1 := prod_nonneg fun i _ => e0 i
    have pC : Plus (C g ^ #T) := Plus.pow (fun j => by rw [coeff_C]; split_ifs; exacts [g0, le_rfl]) _
    simp only [prod_const, mul_pow]
    rcases le_or_gt m₀ #T with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      have e : C g ^ #T * N ^ #T * ∏ i ∈ univ \ T, R i = (C g ^ #T * N ^ d * ∏ i ∈ univ \ T, R i) * N ^ m₀ := by
        rw [show N ^ #T = N ^ m₀ * N ^ d by rw [hd, pow_add]]; ring
      rw [e]
      refine (weigh_mul_le ((pC.mul (hN.pow d)).mul (plus_prod _ hR)) hQ).trans ?_
      simp only [eval_mul, eval_pow, eval_C, N1, one_pow, mul_one, eval_prod]
      exact le_add_of_nonneg_right (by positivity)
    · refine (weigh_le ((pC.mul (hN.pow _)).mul (plus_prod _ hR)) G1).trans ?_
      simp only [eval_mul, eval_pow, eval_C, N1, one_pow, mul_one, eval_prod]
      have a : 1 ≤ z⁻¹ ^ m₀ * z ^ #T := by
        rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_of_le_one z0.le z1 h.le
      have b : 0 ≤ g ^ #T * ∏ i ∈ univ \ T, (R i).eval 1 := by positivity
      nlinarith [mul_nonneg Q0 b, mul_le_mul_of_nonneg_right a b]
  have lhs : ∑ r : ι → α, (∏ i, μ i (r i)) * G (∑ i, s i (r i)) = weigh G (∏ i, (C g * N + R i)) := by
    simp only [← split, prod_sum_monomial, map_sum, weigh_monomial]
  rw [lhs, prod_add, map_sum]
  refine (sum_le_sum fun T _ => one T).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_add (fun _ => g), ← prod_add (fun _ => z * g), add_mul, mul_assoc, ← card_univ,
    ← prod_const, ← prod_mul_distrib]
  refine add_le_add (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => add_nonneg g0 (e0 i)) fun i _ => e1 i) Q0)
    (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => add_nonneg (by positivity) (e0 i)) fun i _ => ?_) (by positivity))
  nlinarith [e1 i, mul_le_mul_of_nonneg_left (hγ i) (sub_nonneg.2 z1)]

/-- The square of the factor that Chernoff's bound drops. -/
def bump (ρ : ℝ) (m t : ℕ) : ℝ := if t ≤ m then (ρ ^ 2) ^ (m - t) else 0
theorem weigh_bump {ρ c : ℝ} {m : ℕ} {P : ℝ[X]} (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (c0 : 0 ≤ c) (h : ∀ j ≤ m, P.coeff j ≤ c) (y : ℕ) :
    weigh (fun j => bump ρ m (y + j)) P ≤ c / (1 - ρ ^ 2) := by
  have r1 : ρ ^ 2 < 1 := pow_lt_one₀ ρ0.le ρ1 two_ne_zero
  calc _ ≤ ∑ j ∈ P.support, if y + j ≤ m then c * (ρ ^ 2) ^ (m - y - j) else 0 := by
        rw [weigh_eq]
        refine sum_le_sum fun j _ => ?_
        unfold bump
        split_ifs with a
        · rw [Nat.sub_sub]; exact mul_le_mul_of_nonneg_right (h j (by omega)) (by positivity)
        · rw [mul_zero]
    _ ≤ ∑ j ∈ range (m - y + 1), c * (ρ ^ 2) ^ (m - y + 1 - 1 - j) := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (by have := (mem_filter.1 hj).2; omega)) fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [sum_range_reflect (fun i => c * (ρ ^ 2) ^ i), ← mul_sum, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one (by positivity) r1)) c0
theorem dn_le (r : ZMod 1024) : dn r ≤ 930 := by
  have h : r.val < 1024 := ZMod.val_lt r
  have a : (|(r.val : ℤ) - 512| - 390).toNat ≤ 122 := by
    rcases abs_cases ((r.val : ℤ) - 512) with e | e <;> omega
  have : ψ r ≤ 122 ^ 2 := Nat.pow_le_pow_left a 2
  unfold dn; omega
theorem point {ρ : ℝ} (ρ0 : 0 < ρ) (m S S' : ℕ) : (if S ≤ m ∧ S' ≤ m then 1 else 0 : ℝ) ≤
    ρ⁻¹ ^ (2 * m) * ((ρ ^ S * ρ ^ S' * bump ρ m S + ρ ^ S * ρ ^ S' * bump ρ m S') / 2) := by
  unfold bump
  split_ifs with h a b
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨u', e⟩ := Nat.exists_eq_add_of_le b
    have k : ρ ^ (2 * (S + u)) = ρ ^ S * ρ ^ S' * (ρ ^ u * ρ ^ u') := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity), k, Nat.add_sub_cancel_left, e, Nat.add_sub_cancel_left, ← pow_mul, ← pow_mul,
      mul_comm 2 u, mul_comm 2 u', pow_mul, pow_mul]
    nlinarith [mul_nonneg (show 0 ≤ ρ ^ S * ρ ^ S' by positivity) (sq_nonneg (ρ ^ u - ρ ^ u'))]
  · exact absurd h.2 b
  · exact absurd h.1 a
  · exact absurd h.1 a
  all_goals positivity
end Subsets
open Subsets

theorem onePair : OnePair := fun ρ γ c z m₀ m H ρ0 ρ1 z0 z1 γ0 c0 hH hγ hc a b b' => by
  have q0 : (0 : ℝ) < q := by norm_num [q]
  set V : ℝ := ∑ r, ρ ^ dn r with hV
  have V0 : 0 < V := sum_pos (fun _ _ => by positivity) univ_nonempty
  let w (i : Fin (6 * 256)) (x : ZMod 1024) : ℝ := ((8184 + if x = a i then 1 else 0 : ℕ) : ℝ) / q
  let μ (i : Fin (6 * 256)) (x : ZMod 1024) : ℝ := w i x * (ρ ^ dn (x + b i) * ρ ^ dn (x + b' i))
  have w0 (i x) : 8184 / q ≤ w i x := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right ..) q0.le
  have w1 (i x) : 0 ≤ w i x := le_trans (by positivity) (w0 i x)
  have mass (i) : ∑ x, μ i x ≤ H (b' i - b i) := by
    refine le_trans ?_ (hH _)
    have e : ∑ x, ρ ^ dn (x + b i) * ρ ^ dn (x + b' i) = ∑ r, ρ ^ dn r * ρ ^ dn (r + (b' i - b i)) :=
      Fintype.sum_equiv (Equiv.addRight (b i)) _ _ fun x => by rw [Equiv.coe_addRight, add_add_sub_cancel]
    rw [← e, mul_sum, le_div_iff₀ q0, sum_mul, ← (show ∑ x : ZMod 1024, (if x = a i then 1 else 0 : ℝ) = 1 by simp), ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have p : ρ ^ dn (x + b i) * ρ ^ dn (x + b' i) ≤ 1 := mul_le_one₀ (pow_le_one₀ ρ0.le ρ1.le) (by positivity) (pow_le_one₀ ρ0.le ρ1.le)
    simp only [μ, w]
    rw [mul_right_comm, div_mul_cancel₀ _ q0.ne']
    split_ifs <;> push_cast <;> linarith
  have half (d : Fin (6 * 256) → ZMod 1024) (hd : ∀ i x, 8184 / q * ρ ^ 930 * ρ ^ dn (x + d i) ≤ μ i x) :
      ∑ r : Fin (6 * 256) → ZMod 1024, (∏ i, μ i (r i)) * bump ρ m (∑ i, dn (r i + d i)) ≤
        (c / (1 - ρ ^ 2) + z⁻¹ ^ m₀ * (1 - γ * (1 - z)) ^ 1536) * ∏ i, H (b' i - b i) := by
    have r1 : ρ ^ 2 < 1 := pow_lt_one₀ ρ0.le ρ1 two_ne_zero
    have := spread_out (N := tiltedLaw ρ) (g := 8184 / q * ρ ^ 930 * V) (γ := γ) (z := z) (Q := c / (1 - ρ ^ 2)) (G := bump ρ m) (m₀ := m₀) μ
      (fun i x => ρ ^ dn (x + d i) / V) (fun i x => dn (x + d i)) (fun i => H (b' i - b i))
      (by unfold tiltedLaw; exact plus_sum (fun x => div_nonneg (pow_pos ρ0 _).le V0.le) dn) (by
        simp only [tiltedLaw, eval_finsetSum, eval_monomial, one_pow, mul_one]
        rw [← sum_div, div_self V0.ne'])
      (fun i => Fintype.sum_equiv (Equiv.addRight (d i)) _ _ fun x => rfl)
      (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) q0.le) (pow_pos ρ0 _).le) V0.le)
      (fun i x => le_trans (le_of_eq (by field_simp)) (hd i x)) mass (fun i => hγ _)
      (fun t => by unfold bump; split_ifs; exacts [pow_le_one₀ (by positivity) r1.le, zero_le_one])
      (div_nonneg c0 (sub_nonneg.2 r1.le)) (weigh_bump ρ0 ρ1 c0 hc) z0 z1
    rwa [Fintype.card_fin] at this
  have low (x : ZMod 1024) : ρ ^ 930 ≤ ρ ^ dn x := pow_le_pow_of_le_one ρ0.le ρ1.le (dn_le x)
  have h1 := half b fun i x => by
    rw [mul_assoc, mul_comm (ρ ^ 930)]
    exact mul_le_mul (w0 i x) (mul_le_mul_of_nonneg_left (low _) (by positivity)) (by positivity) (w1 i x)
  have h2 := half b' fun i x => by
    rw [mul_assoc]
    exact mul_le_mul (w0 i x) (mul_le_mul_of_nonneg_right (low _) (by positivity)) (by positivity) (w1 i x)
  have real : under a (fun r => ind (∑ i, dn ((r + b) i) ≤ m ∧ ∑ i, dn ((r + b') i) ≤ m)) = .ofReal
      (∑ r : Fin (6 * 256) → ZMod 1024, (∏ i, w i (r i)) * if ∑ i, dn (r i + b i) ≤ m ∧ ∑ i, dn (r i + b' i) ≤ m then 1 else 0) := by
    rw [under, ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (prod_nonneg fun i _ => w1 i _) (by split_ifs <;> norm_num)]
    refine sum_congr rfl fun r _ => ?_
    rw [ENNReal.ofReal_mul (prod_nonneg fun i _ => w1 i _), ENNReal.ofReal_prod_of_nonneg fun i _ => w1 i _]
    refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) ?_
    · rw [ENNReal.ofReal_div_of_pos q0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    · simp only [ind, Pi.add_apply]; split_ifs <;> simp
  rw [real]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (point ρ0 m _ _) (prod_nonneg fun i _ => w1 i _)).trans ?_
  have e (r : Fin (6 * 256) → ZMod 1024) : ∏ i, μ i (r i) = (∏ i, w i (r i)) * (ρ ^ (∑ i, dn (r i + b i)) * ρ ^ ∑ i, dn (r i + b' i)) := by
    simp only [μ, prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [e] at h1 h2
  rw [mul_assoc]
  generalize (c / (1 - ρ ^ 2) + z⁻¹ ^ m₀ * (1 - γ * (1 - z)) ^ 1536) * ∏ i, H (b' i - b i) = B at h1 h2 ⊢
  calc _ = ρ⁻¹ ^ (2 * m) * ((∑ r : Fin (6 * 256) → ZMod 1024, (∏ i, w i (r i)) * (ρ ^ (∑ i, dn (r i + b i)) * ρ ^ ∑ i, dn (r i + b' i)) *
          bump ρ m (∑ i, dn (r i + b i)) + ∑ r : Fin (6 * 256) → ZMod 1024, (∏ i, w i (r i)) *
          (ρ ^ (∑ i, dn (r i + b i)) * ρ ^ ∑ i, dn (r i + b' i)) * bump ρ m (∑ i, dn (r i + b' i))) / 2) := by
        rw [← sum_add_distrib, sum_div, mul_sum]
        exact sum_congr rfl fun r _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end MoulinMajority.Live.Hints
