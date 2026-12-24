import Common.Regularity.Proof.FourierCount
/-! # A view of a shifted vector, over any finite ring with a primitive character

A view names one piece for each place. Its mass under a shifted distribution is a sum over frequencies. One set of
frequencies is bounded by moduli, and the other in the mean square over the shift, on the views that a test keeps. -/
noncomputable section
namespace ExactSeeds.Proof.Kept.Core
open Finset Common.Regularity.Chars
open scoped BigOperators ComplexConjugate

variable {F K C : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [Fintype C]
  {ψ : AddChar F ℂ}

/-- The character of the frequency ν at the vector b. -/
def wave (ψ : AddChar F ℂ) (ν b : K → F) : ℂ := ψ (-∑ k, ν k * b k)
/-- The Fourier coefficient of a product of sets. -/
def coef (ψ : AddChar F ℂ) (P : K → Finset F) (ν : K → F) : ℂ := ∏ k, sumAt ψ (P k) (ν k) / Fintype.card F

omit [Fintype F] [DecidableEq F] in
theorem wave_eq (ν b : K → F) : wave ψ ν b = ∏ k, ψ (-(ν k * b k)) := by
  rw [wave, ← char_sum, sum_neg_distrib]

omit [Fintype F] [DecidableEq F] [DecidableEq K] in
theorem wave_add (ν b w : K → F) : wave ψ ν (b + w) = wave ψ ν b * wave ψ ν w := by
  simp only [wave, Pi.add_apply, mul_add, sum_add_distrib, neg_add, AddChar.map_add_eq_mul]

omit [DecidableEq F] [DecidableEq K] in
theorem norm_wave (ν b : K → F) : ‖wave ψ ν b‖ = 1 := AddChar.norm_apply _ _

theorem indicator_prod (hψ : ψ.IsPrimitive) (P : K → Finset F) (w : K → F) :
    (if ∀ k, w k ∈ P k then 1 else 0 : ℂ) = ∑ ν, coef ψ P ν * wave ψ ν w := by
  have hc : (Fintype.card F : ℂ) ≠ 0 := by simp
  have h := prod_univ_sum (fun _ : K => (univ : Finset F))
    fun k v => sumAt ψ (P k) v / Fintype.card F * ψ (-(v * w k))
  have one (k : K) : ∑ v, sumAt ψ (P k) v / Fintype.card F * ψ (-(v * w k)) = if w k ∈ P k then 1 else 0 := by
    simp only [div_mul_eq_mul_div, ← sum_div, indicator_eq hψ]
    split_ifs <;> simp
  rw [Fintype.piFinset_univ] at h
  simp only [one, Fintype.prod_ite_zero, prod_const_one] at h
  refine Eq.trans (by congr) (h.trans (sum_congr rfl fun v _ => ?_))
  rw [prod_mul_distrib, wave_eq, coef]

theorem wave_orth (hψ : ψ.IsPrimitive) (ν μ : K → F) :
    ∑ b, wave ψ ν b * conj (wave ψ μ b) = if ν = μ then (Fintype.card (K → F) : ℂ) else 0 := by
  have h := prod_univ_sum (fun _ : K => (univ : Finset F)) fun k x => ψ (x * (μ k - ν k))
  rw [Fintype.piFinset_univ] at h
  have e (b : K → F) : wave ψ ν b * conj (wave ψ μ b) = ∏ k, ψ (b k * (μ k - ν k)) := by
    rw [wave_eq, wave_eq, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [e]
  rw [← h]
  simp only [AddChar.sum_mulShift _ hψ, Nat.cast_ite, Nat.cast_zero, Fintype.prod_ite_zero, prod_const, card_univ,
    sub_eq_zero, Fintype.card_fun, Nat.cast_pow]
  exact if_congr ⟨fun h => funext fun k => (h k).symm, fun h k => by rw [h]⟩ rfl rfl

/-- Parseval's identity on a set of frequencies. -/
theorem parseval (hψ : ψ.IsPrimitive) (T : Finset (K → F)) (a : (K → F) → ℂ) :
    𝔼 b, ‖∑ ν ∈ T, a ν * wave ψ ν b‖ ^ 2 = ∑ ν ∈ T, ‖a ν‖ ^ 2 := by
  have hc : (Fintype.card (K → F) : ℝ) ≠ 0 := by simp
  rw [expect_eq_sum_div_card, card_univ, div_eq_iff hc]
  refine Complex.ofReal_injective ?_
  have one (b : K → F) : ((‖∑ ν ∈ T, a ν * wave ψ ν b‖ ^ 2 : ℝ) : ℂ) =
      ∑ ν ∈ T, ∑ μ ∈ T, a ν * conj (a μ) * (wave ψ ν b * conj (wave ψ μ b)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    exact sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => by rw [map_mul]; ring
  rw [Complex.ofReal_sum, sum_congr rfl fun b _ => one b, sum_comm, Complex.ofReal_mul, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun ν hν => ?_
  rw [sum_comm]
  simp only [← mul_sum, wave_orth hψ, mul_ite, mul_zero, sum_ite_eq, if_pos hν]
  rw [Complex.mul_conj', Complex.ofReal_pow, Complex.ofReal_natCast]

omit [DecidableEq F] [DecidableEq K] in
theorem norm_coef (P : K → Finset F) (ν : K → F) :
    ‖coef ψ P ν‖ = ∏ k, ‖sumAt ψ (P k) (ν k)‖ / Fintype.card F := by
  simp only [coef, norm_prod, norm_div, Complex.norm_natCast]

/-- A sum over views of a product over places is a product of sums over pieces. -/
theorem sum_views (p : K → C → ℝ) : ∑ v : K → C, ∏ k, p k (v k) = ∏ k, ∑ c, p k c := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

variable (piece : C → Finset F) (γ : (K → F) → ℂ)

/-- The part of the mass of the view v that the frequencies in T give. -/
def share (ψ : AddChar F ℂ) (T : Finset (K → F)) (b : K → F) (v : K → C) : ℂ :=
  ∑ ν ∈ T, coef ψ (fun k => piece (v k)) ν * γ ν * wave ψ ν b

theorem moduli {f : F → ℝ} (hf : ∀ x, ∑ c, ‖sumAt ψ (piece c) x‖ / Fintype.card F ≤ f x) (S : Finset (K → F))
    (b : K → F) : ∑ v, ‖share piece γ ψ S b v‖ ≤ ∑ ν ∈ S, (∏ k, f (ν k)) * ‖γ ν‖ := by
  refine (sum_le_sum fun v _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ν _ => ?_
  simp only [norm_mul, norm_wave, mul_one, norm_coef, ← sum_mul]
  rw [sum_views fun k c => ‖sumAt ψ (piece c) (ν k)‖ / Fintype.card F]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun k _ => sum_nonneg fun _ _ => by positivity) fun k _ => hf _)
    (norm_nonneg _)

theorem squares (hψ : ψ.IsPrimitive) {ω : C → ℝ} (ω0 : ∀ c, 0 ≤ ω c) (hω : ∀ c, ω c = 0 → piece c = ∅) {g : F → ℝ}
    (hg : ∀ x, ∑ c, (‖sumAt ψ (piece c) x‖ / Fintype.card F) ^ 2 / ω c ≤ g x) (T : Finset (K → F))
    (good : Finset (K → C)) :
    𝔼 b, (∑ v ∈ good, ‖share piece γ ψ T b v‖) ^ 2 ≤
      (∑ v ∈ good, ∏ k, ω (v k)) * ∑ ν ∈ T, (∏ k, g (ν k)) * ‖γ ν‖ ^ 2 := by
  have Ω0 (v : K → C) : 0 ≤ ∏ k, ω (v k) := prod_nonneg fun k _ => ω0 _
  have cs (b : K → F) : (∑ v ∈ good, ‖share piece γ ψ T b v‖) ^ 2 ≤
      (∑ v ∈ good, ∏ k, ω (v k)) * ∑ v ∈ good, ‖share piece γ ψ T b v‖ ^ 2 / ∏ k, ω (v k) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun v _ => Ω0 v) (fun v _ => div_nonneg (sq_nonneg _) (Ω0 v))
      fun v _ => ?_
    by_cases h : ∏ k, ω (v k) = 0
    · obtain ⟨k, -, hk⟩ := prod_eq_zero_iff.1 h
      have : share piece γ ψ T b v = 0 := sum_eq_zero fun ν _ => by
        rw [coef, prod_eq_zero (mem_univ k) (by rw [hω _ hk, sumAt, sum_empty, zero_div]), zero_mul, zero_mul]
      rw [this, h]
      simp
    · rw [mul_div_cancel₀ _ h]
  refine (expect_le_expect fun b _ => cs b).trans ?_
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun v _ => Ω0 v)
  rw [expect_sum_comm]
  simp only [← expect_div, share, parseval hψ, sum_div]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ good) fun v _ _ =>
    sum_nonneg fun ν _ => div_nonneg (sq_nonneg _) (Ω0 v)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ν _ => ?_
  simp only [norm_mul, norm_coef, mul_pow, ← prod_pow, mul_div_right_comm, ← prod_div_distrib, ← sum_mul]
  rw [sum_views fun k c => (‖sumAt ψ (piece c) (ν k)‖ / Fintype.card F) ^ 2 / ω c]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun k _ => sum_nonneg fun c _ => div_nonneg (sq_nonneg _) (ω0 c))
    fun k _ => hg _) (sq_nonneg _)

omit [DecidableEq F] in
/-- The excess of the uniform masses over the masses R is at most the uniform mass of the views that are dropped, the
moduli on S, and the part of T on the views that are kept. -/
theorem excess_le {S T : Finset (K → F)} (split : ∀ f : (K → F) → ℂ, ∑ ν, f ν = f 0 + ∑ ν ∈ S, f ν + ∑ ν ∈ T, f ν)
    (γ0 : γ 0 = 1) (b : K → F) {R : (K → C) → ℝ} (R0 : ∀ v, 0 ≤ R v) (hR : ∀ v, (R v : ℂ) = share piece γ ψ univ b v)
    (good : (K → C) → Prop) [DecidablePred good] :
    ∑ v, max (∏ k, (#(piece (v k)) / Fintype.card F : ℝ) - R v) 0 ≤
      ∑ v with ¬ good v, ∏ k, (#(piece (v k)) / Fintype.card F : ℝ) + ∑ v, ‖share piece γ ψ S b v‖ +
        ∑ v with good v, ‖share piece γ ψ T b v‖ := by
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have M0 : 0 ≤ ∏ k, (#(piece (v k)) / Fintype.card F : ℝ) := prod_nonneg fun _ _ => by positivity
  have e : ((R v - ∏ k, (#(piece (v k)) / Fintype.card F : ℝ) : ℝ) : ℂ) =
      share piece γ ψ S b v + share piece γ ψ T b v := by
    rw [Complex.ofReal_sub, hR, share, split, γ0, share, share]
    simp [coef, wave, sumAt_zero]
    ring
  have le := (congrArg norm e).trans_le (norm_add_le _ _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at le
  have n1 := norm_nonneg (share piece γ ψ S b v)
  have n2 := norm_nonneg (share piece γ ψ T b v)
  have := le_abs_self (∏ k, (#(piece (v k)) / Fintype.card F : ℝ) - R v)
  have := R0 v
  by_cases h : good v
  · rw [if_neg (not_not.2 h), if_pos h]
    exact max_le (by linarith) (by linarith)
  · rw [if_pos h, if_neg h]
    exact max_le (by linarith) (by linarith)

omit [Fintype C] in
/-- The mass of a view of b + L u, for a uniform u. -/
theorem mass_eq (hψ : ψ.IsPrimitive) {U : Type} [Fintype U] (L : U → K → F) (b : K → F) (v : K → C) (p : U → Prop)
    [DecidablePred p] (hp : ∀ u, p u ↔ ∀ k, (b + L u) k ∈ piece (v k)) :
    ((𝔼 u, if p u then 1 else 0 : ℝ) : ℂ) = share piece (fun ν => 𝔼 u, wave ψ ν (L u)) ψ univ b v := by
  have one (u : U) : ((if p u then 1 else 0 : ℝ) : ℂ) =
      ∑ ν, coef ψ (fun k => piece (v k)) ν * wave ψ ν (L u) * wave ψ ν b := by
    have := indicator_prod hψ (fun k => piece (v k)) (b + L u)
    simp only [wave_add, mul_comm (wave ψ _ b), ← mul_assoc] at this
    rw [← this, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero]
    exact if_congr (hp u) rfl rfl
  rw [Complex.ofReal_expect, expect_congr rfl fun u _ => one u, expect_sum_comm, share]
  simp only [← expect_mul, ← mul_expect]

omit [DecidableEq F] [Fintype F] in
/-- The mean of a character over independent digits is a product. -/
theorem expect_wave {D : Type} [Fintype D] (val : D → F) (x : K → F) :
    𝔼 u : K → D, wave ψ x (fun i => val (u i)) = ∏ i, (∑ t, ψ (-(x i * val t))) / Fintype.card D := by
  rw [expect_eq_sum_div_card, prod_div_distrib, prod_const, prod_univ_sum, Fintype.piFinset_univ, card_univ,
    card_univ, Fintype.card_fun, Nat.cast_pow]
  simp only [wave_eq]

theorem split_of {V M : Type} [Fintype V] [DecidableEq V] [AddCommMonoid M] {o : V} {S T : Finset V}
    (h : ∀ v, v ≠ o ↔ v ∈ S ∨ v ∈ T) (hd : ∀ v ∈ S, v ∉ T) (f : V → M) :
    ∑ v, f v = f o + ∑ v ∈ S, f v + ∑ v ∈ T, f v := by
  rw [← add_sum_erase _ _ (mem_univ o), add_assoc, ← sum_union (disjoint_left.2 hd)]
  congr 2
  ext v
  simp only [mem_erase, mem_univ, and_true, mem_union, h]

variable {n : C → ℝ} (near : C → Prop) [DecidablePred near]

omit [DecidableEq K] [Fintype C] in
theorem prod_weight (u : ℝ) (v : K → C) :
    ∏ k, (n (v k) * if near (v k) then u else 1) = (∏ k, n (v k)) * u ^ #{k | near (v k)} := by
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]

/-- The mass of the views with more than N near places, by Markov's inequality. -/
theorem tail_le (n0 : ∀ c, 0 ≤ n c) {u : ℝ} (u1 : 1 ≤ u) (N : ℕ) :
    ∑ v : K → C with ¬ #{k | near (v k)} ≤ N, ∏ k, n (v k) ≤
      (∑ c, n c * if near c then u else 1) ^ Fintype.card K / u ^ (N + 1) := by
  have p (v : K → C) : 0 ≤ ∏ k, n (v k) := prod_nonneg fun _ _ => n0 _
  rw [le_div_iff₀ (by positivity), ← card_univ, ← prod_const, ← sum_views fun _ c => n c * if near c then u else 1,
    sum_mul]
  simp only [prod_weight]
  refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
    mul_nonneg (p v) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u1 (not_le.1 (mem_filter.1 hv).2)) (p v)

/-- The weight of the views with at most N near places. -/
theorem weight_le (n0 : ∀ c, 0 ≤ n c) (n1 : ∑ c, n c = 1) {u : ℝ} (u1 : 1 ≤ u) (N : ℕ) :
    ∑ v : K → C with #{k | near (v k)} ≤ N, ∏ k, (n (v k) * if near (v k) then u else 1) ≤ u ^ N := by
  have p (v : K → C) : 0 ≤ ∏ k, n (v k) := prod_nonneg fun _ _ => n0 _
  have one : ∑ v : K → C, ∏ k, n (v k) = 1 := by rw [sum_views fun _ c => n c, n1, prod_const_one]
  simp only [prod_weight]
  refine (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u1 (mem_filter.1 hv).2) (p v)).trans ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left (by positivity) (le_trans ?_ one.le)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => p v

end ExactSeeds.Proof.Kept.Core
