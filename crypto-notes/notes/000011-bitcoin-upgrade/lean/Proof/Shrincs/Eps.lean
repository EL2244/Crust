import Proof.Shrincs.Cover
import Proof.Shrincs.Family
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
/-! A bound on `ε` for SHRINCS keys at the limit `2^40`. -/
open Finset BigOperators Classical Sylvanite ENNReal
namespace Upgrade.Shrincs
open ManyKeys

theorem ex_uniform {α} [Fintype α] [Nonempty α] (f : α → ℝ) (h : ∀ a, 0 ≤ f a) :
    Ex (PMF.uniformOfFintype α) (fun a => .ofReal (f a)) = .ofReal (𝔼 a, f a) := by
  rw [Fintype.expect_eq_sum_div_card, ofReal_div_of_pos (by positivity), ofReal_sum_of_nonneg fun a _ => h a, Ex,
    tsum_fintype, ENNReal.div_eq_inv_mul, mul_sum]
  simp
theorem uniform_eq (α) [Fintype α] [Nonempty α] : uniform α = PMF.uniformOfFintype α := by
  unfold uniform; congr; exact Subsingleton.elim _ _

theorem expect_eval {U : Type} [Fintype U] {α : U → Type} [∀ u, Fintype (α u)] [∀ u, Nonempty (α u)] (u) (g : α u → ℝ) :
    𝔼 D : ∀ u, α u, g (D u) = 𝔼 x, g x := by
  exact (Fintype.expect_equiv (Equiv.piSplitAt u α) _ (fun x => g x.1) fun _ => rfl).trans (expect_fst g)

variable {n : ℕ} {tree}
noncomputable def mid : ℚ := 2 ^ 45 * mom (2 ^ 40) (1 / 2 ^ 45) 10 0
noncomputable def excess (D : (shrincs n tree).Draw) : ℝ :=
  (∑ i, (cnt (fun x => sel x.1) D i : ℝ) ^ 10 - mid) ^ 2 / (3 * 2 ^ 222)

theorem expect_over : 𝔼 D : (shrincs n tree).Draw, excess D ≤ 1 / 2 ^ 161 := by
  have : Nonempty {d // (shrincs n tree).Usable d} := ⟨⟨0, usable _⟩⟩
  have hp (i : Tree × Pair) : 𝔼 x : {d // (shrincs n tree).Usable d}, (if sel x.1 = i then 1 else 0 : ℝ)
      = (1 / 2 ^ 45 : ℚ) := by
    rw [← sel_uniform i]
    exact Fintype.expect_equiv (Equiv.subtypeUnivEquiv usable) _ _ fun _ => rfl
  have a := spread _ hp (2 ^ 40) mid
  have b := (Rat.cast_le (K := ℝ)).2 spread_value.1
  have c : (Fintype.card (Tree × Pair) : ℝ) = 2 ^ 45 := by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  simp only [excess, ← expect_div]
  rw [div_le_iff₀ (by positivity)]
  refine a.trans_le ?_
  rw [c, mid]
  generalize mom _ _ 20 0 = x at *; generalize mom _ _ 10 10 = y at *; generalize mom _ _ 10 0 = z at *
  push_cast at b ⊢
  exact b.trans (by norm_num)

theorem exposure_le (D : (shrincs n tree).Draw) : Key.exposure D ≤ .ofReal (1 / 2 ^ 127 + excess D) := by
  have m : (mid : ℝ) ≤ 2 ^ 45 := by
    have := (Rat.cast_le (K := ℝ)).2 spread_value.2
    rw [mid]; generalize mom _ _ 10 0 = z at *; push_cast at *; linarith
  have e : Pr (PMF.uniformOfFintype Digest) (Key.Covered D) = .ofReal (𝔼 d, if Key.Covered D d then 1 else 0) := by
    rw [pr_eq_ex, ← ex_uniform _ fun _ => by positivity]
    congr; funext d; split_ifs <;> simp
  have r : ((Fintype.card Word : ℕ) : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 128) := by
    rw [Fintype.card_fin, one_div, ofReal_inv_of_pos (by positivity)]; simp; norm_num
  refine (congrArg₂ _ e r).trans_le ?_
  rw [← ofReal_add (expect_nonneg fun _ _ => by positivity) (by positivity)]
  refine ofReal_le_ofReal ((add_le_add_left (cover_le D) _).trans ?_)
  unfold excess
  generalize (∑ i, (cnt (fun x => sel x.1) D i : ℝ) ^ 10) = S
  generalize (mid : ℝ) = b at m
  have : S - 2 ^ 47 ≤ (S - b) ^ 2 / (3 * 2 ^ 47) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (S - b - 3 * 2 ^ 46)]
  have k : (S - b) ^ 2 / (3 * 2 ^ 222) = (S - b) ^ 2 / (3 * 2 ^ 47) / 2 ^ 175 := by ring
  rw [k]
  have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ 175 by positivity)
  rw [sub_div] at this
  linarith [show (2 : ℝ) ^ 47 / 2 ^ 175 + 1 / 2 ^ 128 = 1 / 2 ^ 127 by norm_num]

theorem eps_le {U} [Fintype U] (tree : U → _) :
    eps (fun u => shrincs n (tree u)) ≤ .ofReal (1 / 2 ^ 127 + Fintype.card U / 2 ^ 161) := by
  have o (u) (D : (shrincs n (tree u)).Draw) : 0 ≤ excess D := by unfold excess; positivity
  have s (D : ∀ u, (shrincs n (tree u)).Draw) : 0 ≤ ∑ u, excess (D u) := sum_nonneg fun _ _ => o _ _
  rw [eps, uniform_eq]
  refine (ex_mono _ (g := fun D => .ofReal (1 / 2 ^ 127 + ∑ u, excess (D u))) fun D _ => max_le ?_ (iSup_le fun u => ?_)).trans ?_
  · refine le_trans (le_of_eq ?_) (ofReal_le_ofReal (le_add_of_nonneg_right (s D)))
    rw [Fintype.card_fin, show (1 : ℝ) / 2 ^ 127 = 2 / 2 ^ 128 by norm_num, ofReal_div_of_pos (by positivity)]; simp; norm_num
  · exact (exposure_le _).trans (ofReal_le_ofReal (add_le_add_right (single_le_sum (fun u _ => o u (D u)) (mem_univ u)) _))
  · rw [ex_uniform _ fun D => add_nonneg (by positivity) (s D), expect_add_distrib, expect_const univ_nonempty,
      expect_sum_comm]
    refine ofReal_le_ofReal (add_le_add_right ((sum_le_sum fun u _ => 
      (expect_eval (α := fun u => (shrincs n (tree u)).Draw) u excess).trans_le expect_over).trans_eq ?_) _)
    simp [div_eq_mul_inv]

theorem eps_ge {U} [Finite U] (tree : U → _) : 2⁻¹ ^ 127 ≤ eps fun u => shrincs n (tree u) := by
  refine le_trans (le_of_eq ?_) le_eps
  rw [Fintype.card_fin, ← ENNReal.inv_pow, ENNReal.eq_div_iff (by simp) (by simp), Nat.cast_pow, pow_succ', mul_assoc,
    Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

theorem eps_le' {U} [Finite U] (tree : U → _) :
    eps (fun u => shrincs n (tree u)) ≤ 2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161 := by
  have := Fintype.ofFinite U
  refine (eps_le tree).trans_eq ?_
  rw [ofReal_add (by positivity) (by positivity), ofReal_div_of_pos (by positivity), ofReal_div_of_pos (by positivity),
    Nat.card_eq_fintype_card]
  simp only [ofReal_pow (zero_le_two (α := ℝ)), ofReal_ofNat, ofReal_natCast, ofReal_one, div_eq_mul_inv,
    ENNReal.inv_pow, one_mul]

/-- The bound for SHRINCS, from the theorem for the family. -/
theorem shrincs_bound {U} [Finite U] (tree : U → _) (A : Attacker fun u => shrincs n (tree u)) (q : ℕ)
    (h : (∀ u, Fintype.card Word ≤ Fintype.card (shrincs n (tree u)).RF ∧
        Fintype.card Word ≤ Fintype.card (shrincs n (tree u)).DF) →
      Pr (game A) Wins ≤ q * (sigma (fun u => shrincs n (tree u)) + eps fun u => shrincs n (tree u)) +
        Pr (game A) Abandons) :
    Pr (game A) Wins ≤ q * (2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161) := by
  have h := h fun _ => ⟨le_rfl, by simp only [Fintype.card_fin]; norm_num⟩
  rw [sigma_zero fun _ => usable, never_abandons (fun _ => usable) fun _ => one_pos, zero_add, add_zero] at h
  exact h.trans (mul_le_mul_right (eps_le' tree) _)

theorem shrincs_bound_quantum {U} [Finite U] (tree : U → _) (A : Attacker fun u => shrincs n (tree u)) (q : ℕ)
    (h : (∀ u, Fintype.card Word ≤ Fintype.card (shrincs n (tree u)).RL ∧
        Fintype.card Word ≤ Fintype.card (shrincs n (tree u)).RF ∧
        Fintype.card Word ≤ Fintype.card (shrincs n (tree u)).DF) →
      Pr (game A) Wins ≤ 4 * q ^ 2 * (sigma (fun u => shrincs n (tree u)) ^ (1 / 2 : ℝ) +
        (Fintype.card Word : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + eps (fun u => shrincs n (tree u)) ^ (1 / 2 : ℝ)) ^ 2 +
        Pr (game A) Abandons) :
    Pr (game A) Wins ≤ 4 * q ^ 2 * (2⁻¹ ^ 64 + (2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161) ^ (1 / 2 : ℝ)) ^ 2 := by
  have h := h fun _ => ⟨le_rfl, le_rfl, by simp only [Fintype.card_fin]; norm_num⟩
  have e : (Fintype.card Word : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) = 2⁻¹ ^ 64 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, ← rpow_natCast, ← rpow_mul, ← rpow_natCast]
    norm_num
  rw [sigma_zero fun _ => usable, never_abandons (fun _ => usable) fun _ => one_pos, zero_rpow_of_pos (by norm_num),
    zero_add, add_zero, e] at h
  refine h.trans ?_
  gcongr
  exact eps_le' tree

end Upgrade.Shrincs
