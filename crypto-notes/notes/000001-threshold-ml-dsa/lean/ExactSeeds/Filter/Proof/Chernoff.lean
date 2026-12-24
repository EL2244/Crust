import ExactSeeds.Filter.Proof.Counts
/-! # Means of many independent bounded values, in two stages -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common Function
open scoped BigOperators ENNReal

/-- A uniform table read at distinct places is uniform. -/
theorem mean_unif_comp {I P V : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V] {f : I → P}
    (hf : Injective f) (G : (I → V) → ℝ≥0∞) : mean (unif (P → V)) (fun a => G (a ∘ f)) = mean (unif (I → V)) G := by
  let e : (P → V) ≃ (Set.range f → V) × ({y // y ∉ Set.range f} → V) := Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) fun _ => V
  let e' : (Set.range f → V) ≃ (I → V) := Equiv.arrowCongr (Equiv.ofInjective f hf).symm (Equiv.refl V)
  have key (a : P → V) : a ∘ f = e' (e a).1 := by
    funext i; simp [e, e', Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]
  simp only [key]
  rw [mean_unif_congr e (fun x => G (e' x.1)), mean_unif_prod]
  simp only [mean_const]
  exact mean_unif_congr e' G
theorem mean_ofReal {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) (h : ∀ a, 0 ≤ g a) :
    mean (unif α) (fun a => .ofReal (g a)) = .ofReal (𝔼 a, g a) := by
  rw [mean_unif, expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (card_pos.2 univ_nonempty)),
    ENNReal.ofReal_sum_of_nonneg fun a _ => h a, ENNReal.ofReal_natCast, card_univ]

theorem exp_le_line {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : Real.exp (0.002 * z) ≤ Real.exp 0 + 0.002004 * z := by
  have c := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 0.002) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 z)
  have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 0.002) (by rw [abs_of_pos] <;> norm_num))).2
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at c ⊢
  rw [mul_comm]; nlinarith
/-- **Chernoff's bound** for values in `[0, 2^103 b]` with mean at most `b`. -/
theorem chernoff {ι β : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype β] [Nonempty β] (g : β → ℝ) {b : ℝ} (h0 : ∀ o, 0 ≤ g o)
    (hM : ∀ o, g o ≤ 2 ^ 103 * b) (hb : 𝔼 o, g o ≤ b) :
    mean (unif (ι → β)) (fun T => ind (1.004 * b < 𝔼 i, g (T i))) ≤ .ofReal (Real.exp (-(Fintype.card ι / 2 ^ 121))) := by
  rcases ((expect_nonneg fun o _ => h0 o).trans hb).eq_or_lt with z | z
  · refine le_trans (le_of_eq ((mean_ind_eq_zero _ _).2 fun T _ => not_lt.2 ?_)) zero_le
    exact expect_le univ_nonempty fun i _ => (hM _).trans (by rw [← z]; norm_num)
  have M0 : 0 < 2 ^ 103 * b := by positivity
  have n0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  let u : β → ℝ := fun o => Real.exp (0.002 * (g o / (2 ^ 103 * b)))
  let s : ℝ := Real.exp (-(0.002008 * Fintype.card ι / 2 ^ 103))
  have one : 𝔼 o, u o ≤ Real.exp (0.002004 / 2 ^ 103) := by
    refine (expect_le_expect fun o _ => exp_le_line (div_nonneg (h0 o) M0.le) ((div_le_one M0).2 (hM o))).trans ?_
    rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ← expect_div, Real.exp_zero, add_comm]
    refine le_trans (add_le_add_left ?_ _) (Real.add_one_le_exp _)
    rw [div_eq_mul_one_div (0.002004 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ M0 (by positivity)]; linarith
  refine (mean_mono _ (g' := fun T => .ofReal (s * ∏ i, u (T i))) fun T _ => ?_).trans ?_
  · unfold ind
    split_ifs with h
    · rw [ENNReal.one_le_ofReal, ← Real.exp_sum, ← Real.exp_add, ← mul_sum, ← sum_div, Real.one_le_exp_iff]
      rw [expect_eq_sum_div_card, card_univ, lt_div_iff₀ n0] at h
      have : 1.004 * Fintype.card ι / 2 ^ 103 ≤ (∑ i, g (T i)) / (2 ^ 103 * b) := by
        rw [div_le_div_iff₀ (by positivity) M0]; nlinarith
      have e : 0.002008 * (Fintype.card ι : ℝ) / 2 ^ 103 = 0.002 * (1.004 * Fintype.card ι / 2 ^ 103) := by ring
      linarith
    · exact zero_le
  rw [mean_ofReal _ fun T => by positivity, ← mul_expect]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : 𝔼 T : ι → β, ∏ i, u (T i) = (𝔼 o, u o) ^ Fintype.card ι := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, div_pow, ← Fintype.piFinset_univ, ← prod_univ_sum, prod_const, Fintype.card_piFinset,
      prod_const, Nat.cast_pow, card_univ]
  rw [p]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expect_nonneg fun _ _ => by positivity) one _) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- **Two stages.** A first table turns short strings into values, and a second gives the strings. -/
theorem two_stages {A B C O K : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype O] [Nonempty O] (cut : O → A) (hcut : ∀ G : A → ℝ, 𝔼 o, G (cut o) = 𝔼 a, G a) (keys : Finset K) (g : K → O → ℝ) {b : ℝ}
    (h0 : ∀ k ∈ keys, ∀ o, 0 ≤ g k o) (hM : ∀ k ∈ keys, ∀ o, g k o ≤ 2 ^ 103 * b) (hb : ∀ k ∈ keys, 𝔼 o, g k o ≤ b) :
    mean (unif (A ⊕ B × C → O)) (fun T => ind (∃ k ∈ keys, ∃ m : B, 1.004 * (1.004 * b) < 𝔼 c, g k (T (.inl (cut (T (.inr (m, c)))))))) ≤
      #keys * (.ofReal (Real.exp (-(Fintype.card A / 2 ^ 121))) + Fintype.card B * .ofReal (Real.exp (-(Fintype.card C / 2 ^ 121)))) := by
  refine (mean_ind_exists_le keys _ _).trans ((sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (nsmul_eq_mul _ _))
  rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow A (B × C) O).symm, mean_unif_prod]
  have b0 : 0 ≤ b := (expect_nonneg fun o _ => h0 k hk o).trans (hb k hk)
  refine (mean_mono _ (g' := fun T => ind (1.004 * b < 𝔼 a, g k (T a)) +
    Fintype.card B * .ofReal (Real.exp (-(Fintype.card C / 2 ^ 121)))) fun T _ => ?_).trans ?_
  · by_cases bad : 1.004 * b < 𝔼 a, g k (T a)
    · rw [ind_pos bad]; exact (mean_ind_le_one _ _).trans le_self_add
    refine le_add_left ((mean_mono _ fun U _ => ind_mono fun ⟨m, hm⟩ => ⟨m, mem_univ m, hm⟩).trans ((mean_ind_exists_le univ _
      fun m (U : B × C → O) => 1.004 * (1.004 * b) < 𝔼 c, g k (T (cut (U (m, c))))).trans ?_))
    refine (sum_le_card_nsmul _ _ _ fun m _ => ?_).trans_eq (nsmul_eq_mul _ _)
    exact (mean_unif_comp (f := fun c : C => (m, c)) (fun _ _ e => (Prod.mk.inj e).2)
      fun U => ind (1.004 * (1.004 * b) < 𝔼 c, g k (T (cut (U c))))).trans_le (chernoff (fun o => g k (T (cut o))) (fun _ => h0 k hk _)
        (fun _ => (hM k hk _).trans (by nlinarith)) ((hcut fun a => g k (T a)).trans_le (not_lt.1 bad)))
  · rw [mean_add_const]
    exact add_le_add_left (chernoff (g k) (h0 k hk) (hM k hk) (hb k hk)) _
end ExactSeeds.Filter.Proof
