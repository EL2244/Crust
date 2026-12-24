import ExactSeeds.Filter.Proof.Typical
/-! # The share of keys that pass the test

The count of polynomials that meet a cap is read off one large number, in which each digit to the base `2^812` counts the polynomials of one weight. -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof
open scoped BigOperators ENNReal
set_option linter.constructorNameAsVariable false

theorem digits_count {ι : Type} (T : Finset ι) (W : ι → ℕ) {B : ℕ} (m : ℕ) (hB : #T + 1 < B) :
    (∑ v ∈ T, B ^ W v) % B ^ (m + 1) % (B - 1) = #{v ∈ T | W v ≤ m} := by
  have c : #{v ∈ T | W v ≤ m} ≤ #T := card_filter_le _ _
  have low : ∑ v ∈ T with W v ≤ m, B ^ W v < B ^ (m + 1) := by
    refine (sum_le_card_nsmul _ _ (B ^ m) fun v hv => Nat.pow_le_pow_right (by omega) (mem_filter.1 hv).2).trans_lt ?_
    rw [smul_eq_mul, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have high : B ^ (m + 1) ∣ ∑ v ∈ T with ¬ W v ≤ m, B ^ W v := dvd_sum fun v hv => pow_dvd_pow _ (not_le.1 (mem_filter.1 hv).2)
  rw [← sum_filter_add_sum_filter_not T fun v => W v ≤ m, Nat.add_mod, Nat.mod_eq_zero_of_dvd high, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt low,
    ← Nat.mod_eq_of_lt (show #{v ∈ T | W v ≤ m} < B - 1 by omega), card_eq_sum_ones]
  refine Nat.ModEq.sum fun v _ => ?_
  have : B ≡ 1 [MOD B - 1] := ((Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl).symm
  simpa using this.pow (W v)
/-- The polynomials with short coefficients that meet the cap. -/
def meeting (w : ℕ → ℕ) (cap : ℕ) : Finset (Fin 256 → ℤ) := {v ∈ Fintype.piFinset fun _ => Icc (-4) 4 | ∑ k, w (v k).natAbs ≤ cap}
/-- Their number. -/
def countUp (l : List ℕ) (cap : ℕ) : ℕ :=
  let w (v : ℕ) := (2 ^ 812) ^ (l.getD v 0 - l.getD 0 0)
  (1 + 2 * (w 1 + w 2 + w 3 + w 4)) ^ 256 % (2 ^ 812) ^ (cap - 256 * l.getD 0 0 + 1) % (2 ^ 812 - 1)
theorem card_meeting {w : ℕ → ℕ} {l : List ℕ} {cap : ℕ} (hl : (List.range 5).map w = l) (h0 : ∀ v < 5, l.getD 0 0 ≤ l.getD v 0)
    (hc : 256 * l.getD 0 0 ≤ cap) : #(meeting w cap) = countUp l cap := by
  have e (v : ℕ) (hv : v < 5) : l.getD v 0 = w v := by subst hl; interval_cases v <;> rfl
  have d := digits_count (Fintype.piFinset fun _ : Fin 256 => Icc (-4 : ℤ) 4) (fun v => ∑ k, (w (v k).natAbs - w 0)) (B := 2 ^ 812) (cap - 256 * w 0)
    (by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]; decide +kernel)
  simp only [← prod_pow_eq_pow_sum] at d
  rw [← prod_univ_sum (fun _ : Fin 256 => Icc (-4 : ℤ) 4) fun _ a => (2 ^ 812) ^ (w a.natAbs - w 0), prod_const, card_univ, Fintype.card_fin] at d
  unfold countUp
  dsimp only
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num)]
  generalize 2 ^ 812 = B at d ⊢
  refine Eq.trans ?_ (d.symm.trans ?_)
  · unfold meeting
    refine congrArg card (filter_congr fun v hv => ?_)
    have le (k) : w 0 ≤ w (v k).natAbs := by
      rw [Fintype.mem_piFinset] at hv
      have := mem_Icc.1 (hv k)
      rw [← e 0 (by norm_num), ← e _ (by omega)]; exact h0 _ (by omega)
    have : ∑ k, (w (v k).natAbs - w 0) + 256 * w 0 = ∑ k, w (v k).natAbs := by
      rw [show 256 * w 0 = ∑ _k : Fin 256, w 0 by simp, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => Nat.sub_add_cancel (le k)
    rw [e 0 (by norm_num)] at hc
    omega
  · congr 3
    rw [show Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} by decide]
    simp (disch := decide) only [sum_insert, sum_singleton, Int.reduceAbs, Int.natAbs_neg, Nat.sub_self, pow_zero, Int.natAbs_zero]
    ring

attribute [local irreducible] One.boxSet meeting
theorem pr_box (n : ℕ) (E : Vec n ℤ → Prop) (T : Finset (Vec n ℤ)) (h : ∀ u, u ∈ T ↔ u ∈ One.boxSet n (-4) 8 ∧ E u) :
    pr (boxInt n (-4) 8) E = #T / 9 ^ (n * 256) := by
  have := sum_ind_mul (One.boxSet n (-4) 8) E fun _ => 1
  simp only [mul_one, sum_const, nsmul_one] at this
  rw [pr_eq, One.mean_box, this, show {u ∈ One.boxSet n (-4) 8 | E u} = T from ext fun u => by rw [mem_filter, h], ENNReal.toReal_div,
    ENNReal.toReal_pow]
  norm_num
theorem pr_meets (ρ : Row) (n : ℕ) : pr (boxInt n (-4) 8) (fun u => ∀ j, ρ.Meets u j) = (#(meeting ρ.weight ρ.cap) / 9 ^ 256) ^ n := by
  let e : (Fin n → Fin 256 → ℤ) ≃ Vec n ℤ := (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (.refl ℤ))
  rw [pr_box n _ ((Fintype.piFinset fun _ : Fin n => meeting ρ.weight ρ.cap).map e.toEmbedding) fun u => ?_, card_map, Fintype.card_piFinset,
    prod_const, card_univ, Fintype.card_fin, div_pow, ← pow_mul, mul_comm 256, Nat.cast_pow]
  rw [mem_map_equiv, Fintype.mem_piFinset, One.mem_boxSet]
  have m (j) : e.symm u j ∈ meeting ρ.weight ρ.cap ↔ ρ.Meets u j := by
    unfold meeting
    rw [mem_filter, Fintype.mem_piFinset, Row.Meets]
    exact and_congr (forall_congr' fun k => mem_Icc.trans abs_le.symm) Iff.rfl
  simp only [m]
  refine (and_iff_right_of_imp fun h i => ?_).symm
  have := abs_le.1 ((h (finProdFinEquiv.symm i).1).1 (finProdFinEquiv.symm i).2)
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
  push_cast; omega
theorem share_eq (ρ : Row) : ρ.share = (#(meeting ρ.weight ρ.cap) / 9 ^ 256) ^ (if ρ.both then 11 else 5) := by
  have box (u) (hu : u ∈ (boxInt 6 (-4) 8).support) : size u ≤ 4 := size_of_abs fun i => by
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    have := (v i).2
    rw [abs_le]; dsimp only; omega
  have : ρ.share = pr (boxInt 5 (-4) 8) (fun u => ∀ j, ρ.Meets u j) * pr (boxInt 6 (-4) 8) fun u => size u ≤ 4 ∧ (ρ.both → ∀ j, ρ.Meets u j) := by
    rw [show ρ.share = pr Stock.key ρ.Passes from rfl, pr_eq, pr_eq, pr_eq, ← ENNReal.toReal_mul, Stock.key]
    simp only [mean_bind', mean_pure', Row.Passes, ind_and (∀ j, _), mean_mul, mean_mul_const]
  rw [this, pr_meets]
  split_ifs with b
  · rw [pr_congr _ (E' := fun u => ∀ j, ρ.Meets u j) fun u hu => by rw [and_iff_right (box u hu), imp_iff_right b], pr_meets, ← pow_add]
  · rw [pr_of_eq _ zero_le_one ((mean_congr _ fun u hu => ind_pos ⟨box u hu, fun c => absurd c b⟩).trans
      ((mean_const _ _).trans ENNReal.ofReal_one.symm)), mul_one]
/-- The test on a count. -/
def ShareOk (l : List ℕ) (cap m : ℕ) (both : Bool) : Prop := (∀ v < 5, l.getD 0 0 ≤ l.getD v 0) ∧ 256 * l.getD 0 0 ≤ cap ∧
  m * (9 ^ 256) ^ (if both then 11 else 5) ≤ 100 * countUp l cap ^ (if both then 11 else 5)
instance (l cap m both) : Decidable (ShareOk l cap m both) := by unfold ShareOk; infer_instance
theorem le_share {ρ : Row} {l : List ℕ} {m : ℕ} (hl : (List.range 5).map ρ.weight = l) (h : ShareOk l ρ.cap m ρ.both) : m / 100 ≤ ρ.share := by
  rw [share_eq, card_meeting hl h.1 h.2.1, div_pow, div_le_div_iff₀ (by norm_num) (by positivity), mul_comm _ (100 : ℝ)]
  exact_mod_cast h.2.2
end ExactSeeds.Filter.Proof
