import Cost.Proof.Leak.Exp
/-! # A draw from weights -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Gauss Real
open scoped ENNReal
open Cost.Ladder (both_tails)
theorem count_place : ∀ (l : List ℕ) (i : ℕ), ∑ r ∈ range l.sum, (if i = place l r then 1 else 0) = l.getD i 0
  | [], _ => by simp
  | w :: l, i => by
    rw [List.sum_cons, sum_range_add]
    have a : ∑ r ∈ range w, (if i = place (w :: l) r then 1 else 0) = if i = 0 then w else 0 := by
      rw [sum_congr rfl fun r hr => by rw [place, if_pos (mem_range.1 hr)]]; split_ifs <;> simp
    have b : ∑ r ∈ range l.sum, (if i = place (w :: l) (w + r) then 1 else 0) = ∑ r ∈ range l.sum, if i = place l r + 1 then 1 else 0 :=
      sum_congr rfl fun r _ => by rw [place, if_neg (show ¬ w + r < w by omega), Nat.add_sub_cancel_left]
    rw [a, b]
    cases i with
    | zero => simp
    | succ i => simp only [Nat.add_right_cancel_iff, count_place l i, List.getD_cons_succ]; simp
theorem pick_apply {l : List ℕ} (h : 0 < l.sum) (i : ℕ) : pick l i = ENNReal.ofReal ((l.getD i 0 : ℝ) / l.sum) := by
  have e : l.sum - 1 + 1 = l.sum := by omega
  rw [pick, PMF.map_apply, tsum_fintype]
  have u (r : Fin (l.sum - 1 + 1)) : unif (Fin (l.sum - 1 + 1)) r = (l.sum : ℝ≥0∞)⁻¹ := by
    rw [unif, PMF.uniformOfFintype_apply, Fintype.card_fin, e]
  simp only [u]
  rw [Fin.sum_univ_eq_sum_range (fun r => if i = place l r then (l.sum : ℝ≥0∞)⁻¹ else 0), e, ← count_place l i,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast h), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun r _ => by split_ifs <;> simp
theorem place_le : ∀ (l : List ℕ) (r : ℕ), place l r ≤ l.length
  | [], _ => le_rfl
  | w :: l, r => by rw [place]; split_ifs; exacts [Nat.zero_le _, Nat.succ_le_succ (place_le l _)]
theorem sum_getD (l : List ℕ) : l.sum = ∑ i ∈ range l.length, l.getD i 0 := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.length_cons, sum_range_succ', List.sum_cons, ih, add_comm]; rfl
theorem exp_392 : exp (-392) ≤ 1 / 2 ^ 565 := by
  have h := Real.log_two_lt_d9
  rw [show (1 : ℝ) / 2 ^ 565 = exp (-(565 * log 2)) by
    rw [exp_neg, show (565 : ℝ) = (565 : ℕ) by norm_num, exp_nat_mul, exp_log two_pos, one_div]]
  exact exp_le_exp.2 (by nlinarith)
theorem rho_far {a : ℝ} (ha : 0 < a) {T : ℕ} (hT : 28 * a ≤ T) : rho a T ≤ 1 / 2 ^ 565 := by
  refine le_trans ?_ exp_392
  rw [rho]
  refine exp_le_exp.2 ?_
  rw [div_le_iff₀ (by positivity)]
  have : (28 * a) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  nlinarith
theorem rho_half {σ u : ℝ} (hσ : 2 ≤ σ) (hu : |u| ≤ 1) : 1 / 2 ≤ rho σ (0 - u) := by
  have : -(1 / 2 : ℝ) ≤ -(0 - u) ^ 2 / (2 * σ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; rw [abs_le] at hu; nlinarith
  exact le_trans (by linarith [add_one_le_exp (-(1 / 2 : ℝ))]) (exp_le_exp.2 this)
/-- Weights near a multiple of the density give a draw near the Gaussian. -/
theorem near_weights {σ u K ε : ℝ} {T : ℕ} {l : List ℕ} (hσ : 2 ≤ σ) (hu : |u| ≤ 1) (hT : 28 * σ ≤ T) (hl : l.length = 2 * T + 1)
    (hK : 4 * ε ≤ K) (hε : 0 < ε) (h : ∀ i < 2 * T + 1, |(l.getD i 0 : ℝ) - K * rho σ ((i : ℝ) - T - u)| ≤ ε) :
    statDist (gauss σ u) (centred T l) ≤ 2 / 2 ^ 565 + 4 * (2 * T + 1) * ε / K := by
  have σ0 : 0 < σ := by linarith
  have K0 : 0 < K := by linarith
  let n := 2 * T + 1
  let r (i : ℕ) : ℝ := rho σ ((i : ℝ) - T - u)
  have r0 (i) : 0 < r i := rho_pos _ _
  have θ0 := theta_pos σ0 u
  have inj : Set.InjOn (fun i : ℕ => (i : ℤ) - T) (range n) := fun i _ j _ e => by simpa using e
  have sumr : ∑ i ∈ range n, r i ≤ theta σ u := by
    have := (summable_rho σ0 u).sum_le_tsum ((range n).image fun i : ℕ => (i : ℤ) - T) fun _ _ => (rho_pos _ _).le
    rw [sum_image inj] at this
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) this
    push_cast; rfl
  have half : 1 / 2 ≤ r T := by simpa [r] using rho_half hσ hu
  have θh : 1 / 2 ≤ theta σ u := half.trans ((single_le_sum (f := r) (fun i _ => (r0 i).le) (mem_range.2 (by omega))).trans sumr)
  have S : (l.sum : ℝ) = ∑ i ∈ range n, (l.getD i 0 : ℝ) := by rw [sum_getD, hl]; push_cast; rfl
  have Shi : (l.sum : ℝ) ≤ K * theta σ u + n * ε := by
    rw [S]
    calc _ ≤ ∑ i ∈ range n, (K * r i + ε) := sum_le_sum fun i hi => by linarith [(abs_le.1 (h i (mem_range.1 hi))).2]
      _ = K * ∑ i ∈ range n, r i + n * ε := by rw [sum_add_distrib, ← mul_sum]; simp
      _ ≤ _ := by gcongr
  have Slo : (0 : ℝ) < l.sum := by
    rw [S]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => (l.getD i 0 : ℝ)) (fun i _ => Nat.cast_nonneg _) (mem_range.2 (show T < n by omega)))
    have := (abs_le.1 (h T (by omega))).1; have : K * (1 / 2) ≤ K * r T := by gcongr
    simp only [r] at *; linarith
  let c (i : ℕ) : ℝ := ε * (n * r i + theta σ u) / (K * theta σ u ^ 2)
  have c0 (i) : 0 ≤ c i := by have := r0 i; positivity
  have point (i : ℕ) (hi : i < n) : gauss σ u ((i : ℤ) - T) - centred T l ((i : ℤ) - T) ≤ ENNReal.ofReal (c i) := by
    have q : ENNReal.ofReal ((l.getD i 0 : ℝ) / l.sum) ≤ centred T l ((i : ℤ) - T) := by
      rw [← pick_apply (by exact_mod_cast Slo), centred, PMF.map_apply]
      exact le_trans (by rw [if_pos rfl]) (ENNReal.le_tsum i)
    refine (tsub_le_tsub_left q _).trans ?_
    rw [gauss_apply σ0.ne', tsub_le_iff_right, ← ENNReal.ofReal_add (c0 i) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have lo := (abs_le.1 (h i hi)).1
    have e : rho σ ((((i : ℤ) - T : ℤ) : ℝ) - u) = r i := by simp only [r]; push_cast; rfl
    rw [e]
    change _ ≤ _ - K * r i at lo
    have n0 : (0 : ℝ) ≤ n * ε := by positivity
    have B0 : 0 < K * theta σ u + n * ε := by positivity
    have a₁ : (K * r i - ε) / (K * theta σ u + n * ε) ≤ (l.getD i 0 : ℝ) / l.sum :=
      (div_le_div_of_nonneg_right (by linarith) B0.le).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) Slo Shi)
    have a₂ : r i / theta σ u = ε * (n * r i + theta σ u) / (theta σ u * (K * theta σ u + n * ε)) + (K * r i - ε) / (K * theta σ u + n * ε) := by
      field_simp; ring
    have a₃ : ε * (n * r i + theta σ u) / (theta σ u * (K * theta σ u + n * ε)) ≤ c i :=
      div_le_div_of_nonneg_left (by have := r0 i; positivity) (by positivity) (by nlinarith)
    linarith
  have total : ∑ i ∈ range n, c i ≤ 4 * n * ε / K := by
    simp only [c]
    rw [← sum_div, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, div_le_div_iff₀ (by positivity) K0]
    have : (n : ℝ) * ∑ i ∈ range n, r i ≤ n * theta σ u := by gcongr
    have k : (0 : ℝ) ≤ ε * n * K * theta σ u := by positivity
    calc _ ≤ ε * (n * theta σ u + n * theta σ u) * K := by gcongr
      _ ≤ _ := by nlinarith
  let A := (range n).image fun i : ℕ => (i : ℤ) - T
  have key : excess (gauss σ u) (centred T l) ≤ 2 * .ofReal (rho σ T) + .ofReal (4 * n * ε / K) := by
    calc _ ≤ ∑' x : ℤ, ({x : ℤ | T < x.natAbs}.indicator (gauss σ u) x + if x ∈ A then ENNReal.ofReal (c (x + T).toNat) else 0) :=
          ENNReal.tsum_le_tsum fun x => by
            by_cases e : T < x.natAbs
            · rw [Set.indicator_of_mem (show x ∈ {x : ℤ | T < x.natAbs} from e)]; exact tsub_le_self.trans le_self_add
            · have x' : x = ((x + T).toNat : ℤ) - T := by omega
              rw [if_pos (mem_image.2 ⟨(x + T).toNat, mem_range.2 (by omega), x'.symm⟩)]
              have := point (x + T).toNat (by omega)
              rw [← x'] at this
              exact this.trans le_add_self
      _ ≤ _ := by
          rw [ENNReal.tsum_add]
          refine add_le_add (both_tails σ0.ne' hu T) ?_
          rw [tsum_eq_sum (s := A) fun x hx => if_neg hx, sum_congr rfl fun x hx => if_pos hx, sum_image inj]
          simp only [sub_add_cancel, Int.toNat_natCast]
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => c0 i]
          exact ENNReal.ofReal_le_ofReal total
  rw [statDist_eq_excess]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (key.trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ) / 2 ^ 565 = 2 * (1 / 2 ^ 565) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (rho_far σ0 hT))) (le_of_eq ?_)
  simp only [n]; push_cast; rfl
end Cost.Leak
