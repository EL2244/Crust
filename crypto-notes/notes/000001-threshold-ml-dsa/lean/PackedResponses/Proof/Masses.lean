import PackedResponses.Proof.Chain
import PackedResponses.Statement.Class
/-! # The masses of classes: Poisson summation coordinate by coordinate, and the two figures -/
noncomputable section
namespace PackedResponses.Proof
open Real Finset Matrix Common Common.Gauss
open scoped ENNReal

theorem pow_up {x : ℝ} (N : ℕ) (h0 : 0 ≤ x) (h : N * x ≤ 1) : (1 + x) ^ N ≤ 1 + N * x + (N * x) ^ 2 := by
  have a : (1 + x) ^ N ≤ exp (N * x) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) N
  have b := abs_exp_sub_one_sub_id_le (x := N * x) (by rwa [abs_of_nonneg (by positivity)])
  linarith [le_abs_self (exp (N * x) - 1 - N * x)]
theorem pow_down {x : ℝ} (N : ℕ) (h : x ≤ 1) : 1 - N * x ≤ (1 - x) ^ N := by
  have := one_add_mul_le_pow (a := -x) (by linarith) N
  simpa [sub_eq_add_neg] using this
theorem delta_wide : delta 1183 ≤ 1 / 2 ^ 200 := by
  have h1 := pi_sq_gt; have h2 := log_two_lt_d9
  have := delta_le_rpow (s := 1183) (k := (200 : ℕ)) (by norm_num) (by nlinarith) (by push_cast; nlinarith)
  rwa [rpow_neg (by norm_num), rpow_natCast, ← one_div] at this
theorem bee_le : bee 1.37 ≤ 1.4645 / 2 ^ 54 := by
  have h1 := pi_sq_gt; have h2 := log_two_lt_d9
  have e : exp (54 * log 2) = 2 ^ 54 := by
    rw [show (54 : ℝ) = (54 : ℕ) by norm_num, exp_nat_mul, exp_log two_pos]
  have b := exp_bound' (x := 0.38145) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  rw [le_div_iff₀ (by positivity), ← e, bee, ← exp_add]
  refine (exp_le_exp.2 (show _ ≤ 0.38145 by nlinarith)).trans (b.trans ?_)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
  norm_num
theorem delta_le : delta 1.37 ≤ 2.9291 / 2 ^ 54 := by
  have h := delta_le_geom (s := 1.37) (by norm_num)
  have b := bee_le; have b0 := bee_pos 1.37
  rw [show exp (-2 * π ^ 2 * 1.37 ^ 2) = bee 1.37 from rfl, ← div_eq_mul_inv] at h
  refine h.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith [show (1.4645 : ℝ) / 2 ^ 54 < 1 by norm_num])]
  nlinarith

variable {a b p : ℕ}
/-- The class reads the first a coordinates modulo p. -/
def cls (p : ℕ) : Fin (a + b) → ℤ → ZMod p := Fin.addCases (fun _ x => x) fun _ _ => 0
theorem masses [NeZero p] (hp : 3 ≤ p) {s : Fin (a + b) → ℝ} {u} (h : Causal u) (h1 : ∀ i, 1183 ≤ s i)
    (h2 : ∀ j, 1.37 * p ≤ s (Fin.castAdd b j)) : ∃ C : ℝ, 0 < C ∧
    (.ofReal (C * (1 - delta 1183) ^ (a + b)) ≤ mass (fun _ _ => ()) s u (fun _ => ()) ∧
      mass (fun _ _ => ()) s u (fun _ => ()) ≤ .ofReal (C * (1 + delta 1183) ^ (a + b))) ∧
    (∀ m, .ofReal (C / p ^ a * (1 - delta 1.37) ^ a * (1 - delta 1183) ^ b) ≤ mass (cls p) s u (Fin.append m 0) ∧
      mass (cls p) s u (Fin.append m 0) ≤ .ofReal (C / p ^ a * (1 + delta 1.37) ^ a * (1 + delta 1183) ^ b)) ∧
    ∑ m, mass (cls p) s u (Fin.append m 0) ^ 2 ≤
      .ofReal (C ^ 2 / p ^ a * (1 + 2 * bee 1.37 ^ 2 + 17 * bee 1.37 ^ 4) ^ a * (1 + delta 1183) ^ (2 * b)) := by
  have s0 i : 0 < s i := by linarith [h1 i]
  have p0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have d1 : 0 ≤ 1 - delta 1183 := by linarith [delta_lt_one (a := 1183) (by norm_num)]
  have d2 : 0 ≤ 1 - delta 1.37 := by linarith [delta_lt_one (a := 1.37) (by norm_num)]
  have d3 := delta_nonneg 1183; have d4 := delta_nonneg 1.37
  let c i := s i * √(2 * π)
  have c0 i : 0 < c i := mul_pos (s0 i) (by positivity)
  have wide i v := theta_mem (by norm_num) (h1 i) v
  have ge j : 1.37 ≤ s (Fin.castAdd b j) / p := (le_div_iff₀ p0).2 (h2 j)
  have narrow j v := theta_mem (by norm_num) (ge j) v
  have split (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) : ∏ i, Fin.addCases (motive := fun _ => ℝ≥0∞)
      (fun j => .ofReal (c (Fin.castAdd b j) ^ k / p * x)) (fun j => .ofReal (c (Fin.natAdd a j) ^ k * y)) i =
      .ofReal ((∏ i, c i) ^ k / p ^ a * x ^ a * y ^ b) := by
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by have := c0 (Fin.castAdd b j); positivity,
      ← ENNReal.ofReal_prod_of_nonneg fun j _ => by have := c0 (Fin.natAdd a j); positivity,
      ← ENNReal.ofReal_mul (prod_nonneg fun j _ => by have := c0 (Fin.castAdd b j); positivity)]
    simp only [prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow, mul_pow]
    congr 1; ring
  refine ⟨∏ i, c i, prod_pos fun i _ => c0 i, ?_, fun m => ?_, ?_⟩
  · have := mass_bounds (fun _ _ => ()) s h (fun _ => ()) (fun i => .ofReal (c i * (1 - delta 1183)))
      (fun i => .ofReal (c i * (1 + delta 1183))) fun i v => by
        rw [one_all () (s0 i), if_pos rfl]
        exact ⟨ENNReal.ofReal_le_ofReal (wide i v).1, ENNReal.ofReal_le_ofReal (wide i v).2⟩
    rwa [← ENNReal.ofReal_prod_of_nonneg fun i _ => by have := c0 i; positivity,
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => by have := c0 i; positivity, prod_mul_distrib (f := c), prod_mul_distrib (f := c),
      prod_const, prod_const, card_univ, Fintype.card_fin] at this
  · have lo := split _ _ d2 d1 1; have hi := split (1 + delta 1.37) (1 + delta 1183) (by linarith) (by linarith) 1
    simp only [pow_one] at lo hi
    rw [← lo, ← hi]
    refine mass_bounds _ s h _ _ _ fun i v => ?_
    cases i using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left, cls, Fin.append_left, one_class (s0 _)]
      have e : c (Fin.castAdd b j) / p = s (Fin.castAdd b j) / p * √(2 * π) := by simp only [c]; ring
      rw [e]
      exact ⟨ENNReal.ofReal_le_ofReal (narrow j _).1, ENNReal.ofReal_le_ofReal (narrow j _).2⟩
    | right j =>
      simp only [Fin.addCases_right, cls, Fin.append_right, one_all (0 : ZMod p) (s0 _), Pi.zero_apply, if_true]
      exact ⟨ENNReal.ofReal_le_ofReal (wide _ v).1, ENNReal.ofReal_le_ofReal (wide _ v).2⟩
  · have inj : Function.Injective fun m : Fin a → ZMod p => Fin.append m (0 : Fin b → ZMod p) := fun m m' e =>
      funext fun j => by simpa using congrFun e (Fin.castAdd b j)
    have b0 := bee_pos 1.37
    rw [pow_mul, ← split _ _ (by positivity) (by positivity) 2,
      ← sum_image (f := fun m => mass (cls p) s u m ^ 2) fun m _ m' _ e => inj e]
    refine (sum_le_sum_of_subset (subset_univ _)).trans (mass_sq _ s h _ fun i v => ?_)
    cases i using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left, cls, one_class (s0 _)]
      set w := s (Fin.castAdd b j) / p with hw
      have w0 : 0 < w := div_pos (s0 _) p0
      have bw := bee_anti (by norm_num) (ge j); have bw0 := bee_pos w
      have q := sum_sq w0 (bw.trans (bee_le.trans (by norm_num))) hp v
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
      rw [sum_congr rfl fun m _ => (ENNReal.ofReal_pow (theta_pos w0 _).le 2).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ∑ m : ZMod (n + 1), theta w ((v - m.val) / (n + 1 : ℕ)) ^ 2 = _ from
        Fin.sum_univ_eq_sum_range (fun m => theta w ((v - m) / (n + 1 : ℕ)) ^ 2) (n + 1)]
      simp only [div_pow, ← sum_div] at q
      rw [div_le_iff₀ (by positivity)] at q
      refine q.trans ?_
      have e : c (Fin.castAdd b j) ^ 2 / (n + 1 : ℕ) = (n + 1 : ℕ) * (w * √(2 * π)) ^ 2 := by
        simp only [c, hw]; field_simp
      rw [e, mul_right_comm]
      gcongr
    | right j =>
      simp only [Fin.addCases_right, cls, one_all (0 : ZMod p) (s0 _)]
      rw [sum_eq_single 0 (fun x _ hx => by rw [if_neg hx.symm]; simp) (by simp), if_pos rfl,
        ← ENNReal.ofReal_pow (theta_pos (s0 _) _).le, ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (theta_pos (s0 _) _).le (wide _ v).2 2)

/-- A pair as one vector, with the first part first. -/
def joined (a b : ℕ) : (Fin a → ℤ) × (Fin b → ℤ) ≃ (Fin (a + b) → ℤ) :=
  (Equiv.sumArrowEquivProdArrow _ _ ℤ).symm.trans (finSumFinEquiv.arrowCongr (.refl ℤ))
theorem joined_left (y : (Fin a → ℤ) × (Fin b → ℤ)) (j : Fin a) : joined a b y (Fin.castAdd b j) = y.1 j := by
  simp [joined]; rfl
theorem form {S : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ} {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 ≤ x₂)
    (W : (S - x₁ ^ 2 • 1).PosSemidef) (W' : (S.toBlocks₁₁ - x₂ ^ 2 • 1).PosSemidef) (u : Fin a ⊕ Fin b → ℝ) :
    ∃ (s : Fin (a + b) → ℝ) (u' : _), Causal u' ∧ (∀ i, x₁ ≤ s i) ∧ (∀ j, x₂ ≤ s (Fin.castAdd b j)) ∧
      ∀ y : (Fin a → ℤ) × (Fin b → ℤ), .ofReal (exp (-((Sum.elim (fun i => (y.1 i : ℝ)) (fun i => (y.2 i : ℝ)) - u) ⬝ᵥ S⁻¹ *ᵥ
        (Sum.elim (fun i => (y.1 i : ℝ)) (fun i => (y.2 i : ℝ)) - u)) / 2)) = tri s u' (joined a b y) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  have pd : S.PosDef := by
    have := PosDef.posSemidef_add W (PosDef.one.smul (pow_pos h₁ 2))
    rwa [sub_add_cancel] at this
  have quad (M : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) (r : Fin (a + b) → ℝ) :
      r ⬝ᵥ M.submatrix e.symm e.symm *ᵥ r = (r ∘ e) ⬝ᵥ M *ᵥ (r ∘ e) := by
    rw [submatrix_mulVec_equiv, ← comp_equiv_dotProduct_comp_equiv _ _ e, Function.comp_assoc, e.symm_comp_self]; rfl
  have spread {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {t : ℝ} (h : (M - t • 1).PosSemidef) (x : ι → ℝ) :
      t * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
    have := h.dotProduct_mulVec_nonneg x
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at this
    linarith
  obtain ⟨s, u', c, w, t⟩ := shape (pd.submatrix e.symm.injective) (u ∘ e.symm)
  refine ⟨s, u', c, fun i => w i _ h₁.le fun r _ => ?_, fun j => w _ _ h₂ fun r hr => ?_, fun y => ?_⟩
  · rw [quad, ← comp_equiv_dotProduct_comp_equiv _ _ e]; exact spread W _
  · have z k : (r ∘ e) (.inr k) = 0 := hr _ (by
      show (j : ℕ) < a + k
      have := j.2; omega)
    have := spread W' fun k => (r ∘ e) (.inl k)
    rw [quad, ← comp_equiv_dotProduct_comp_equiv _ _ e]
    generalize r ∘ e = x at z this
    simpa only [dotProduct, mulVec, Fintype.sum_sum_type, z, mul_zero, zero_mul, sum_const_zero, add_zero, toBlocks₁₁, of_apply]
      using this
  · rw [← t, inv_submatrix_equiv, quad]
    have : ((fun i => (joined a b y i : ℝ)) - u ∘ e.symm) ∘ e =
        Sum.elim (fun i => (y.1 i : ℝ)) (fun i => (y.2 i : ℝ)) - u := by
      funext k; cases k <;> simp [joined, e] <;> rfl
    rw [this]
end PackedResponses.Proof
