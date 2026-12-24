import AllLive.Proof.Facts.Steer
import Common.Tools.ChallengeLaw
/-! # The table of challenges is balanced, and then most attempts have a pick -/
noncomputable section
namespace AllLive.Proof
open Classical Common Real
open Finset hiding image
open scoped ENNReal
namespace Tab
variable {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β]
theorem mean_prod [inst : Fintype (ι → β)] (F : ι → β → ℝ≥0∞) :
    mean (unif (ι → β)) (fun x => ∏ i, F i (x i)) = ∏ i, mean (unif β) (F i) := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  simp only [mean_unif, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]
theorem le_rest {a b : ℝ≥0∞} {x : ℝ} (e : a + b = 1) (x0 : 0 ≤ x) (h : .ofReal x ≤ a) : b ≤ .ofReal (1 - x) := by
  rw [ENNReal.ofReal_sub _ x0, ENNReal.ofReal_one]
  exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add_left h b).trans e.le)
theorem rest_le {a b : ℝ≥0∞} {x : ℝ} (e : a + b = 1) (x0 : 0 ≤ x) (h : b ≤ .ofReal x) : .ofReal (1 - x) ≤ a := by
  rw [ENNReal.ofReal_sub _ x0, ENNReal.ofReal_one, tsub_le_iff_right]
  exact e.ge.trans (add_le_add_right h a)
/-- A Chernoff bound: few entries of a uniform table meet `E`. -/
theorem chernoff [Nonempty ι] [Fintype (ι → β)] (E : β → Prop) {r s l : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s) (l0 : 0 ≤ l)
    (h : .ofReal r ≤ mean (unif β) fun b => ind (E b)) :
    mean (unif (ι → β)) (fun g => ind ¬ .ofReal s ≤ mean (unif ι) fun i => ind (E (g i))) ≤
      .ofReal (exp (Fintype.card ι * (l * s - r * (1 - exp (-l))))) := by
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hn
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  let φ (b : β) : ℝ≥0∞ := .ofReal (exp (-l * if E b then 1 else 0))
  have t : 0 ≤ 1 - exp (-l) := sub_nonneg.2 (exp_le_one_iff.2 (by linarith))
  have one : mean (unif β) φ ≤ .ofReal (exp (-(r * (1 - exp (-l))))) := by
    have e : mean (unif β) (fun b => .ofReal (1 - exp (-l)) * ind (E b)) + mean (unif β) φ = 1 := by
      rw [← mean_add, ← mean_const (unif β) 1]
      refine mean_congr _ fun b _ => ?_
      by_cases e : E b
      · simp only [φ, ind_pos e, if_pos e, mul_one]
        rw [← ENNReal.ofReal_add t (exp_pos _).le]; simp
      · simp [φ, ind_neg e, e]
    refine (le_rest e (mul_nonneg r0 t) ?_).trans (ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (-(r * (1 - exp (-l))))]))
    rw [mean_mul, mul_comm r, ENNReal.ofReal_mul t]; exact mul_le_mul_right h _
  have m := markov (unif (ι → β)) (fun g => ∏ i, φ (g i)) (.ofReal (exp (-(n * (l * s)))))
  rw [mean_prod fun _ => φ, prod_const, card_univ] at m
  have p : mean (unif β) φ ^ Fintype.card ι ≤ .ofReal (exp (n * -(r * (1 - exp (-l))))) := by
    rw [exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le]; exact pow_le_pow_left' one _
  have sub : mean (unif (ι → β)) (fun g => ind ¬ .ofReal s ≤ mean (unif ι) fun i => ind (E (g i))) ≤
      mean (unif (ι → β)) fun g => ind (.ofReal (exp (-(n * (l * s)))) ≤ ∏ i, φ (g i)) := by
    refine mean_ind_mono _ fun g _ hg => ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum, sum_boole]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have : (#{i | E (g i)} : ℝ) ≤ n * s := by
      by_contra c
      refine hg ?_
      rw [mean_unif]
      simp only [ind, sum_boole]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card ι), ← ENNReal.ofReal_div_of_pos n0]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ n0).2 (by linarith))
    nlinarith
  calc _ = ENNReal.ofReal (exp (n * (l * s))) * (.ofReal (exp (-(n * (l * s)))) * _) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (exp (n * (l * s))) * .ofReal (exp (n * -(r * (1 - exp (-l))))) :=
        mul_le_mul_right (((mul_le_mul_right sub _).trans m).trans p) _
    _ = _ := by rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
theorem share {α : Type} (B : Finset α) (hB : B.Nonempty) (E : α → Prop) {r : ℝ} (h : r * (#B : ℝ) ≤ #{c ∈ B | E c}) :
    .ofReal r ≤ (PMF.uniformOfFinset B hB).toOuterMeasure {c | E c} := by
  have b0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  rw [PMF.toOuterMeasure_uniformOfFinset_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast #B, ← ENNReal.ofReal_div_of_pos b0]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ b0).2 (by simpa using h))
theorem half_pow (k : ℕ) : (1 : ℝ≥0∞) / 2 ^ k = .ofReal (1 / 2 ^ k) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
theorem stream (h : FilterRate) : .ofReal 0.135498 ≤ mean (unif Out) fun o => ind (Filter (sampleInBall o)) := by
  have a := (share _ Ball_nonempty Filter h).trans (event_le_add_excess _ ballLaw _)
  have b := a.trans (add_le_add_right excess_ballLaw _)
  rw [← mean_ind, ballLaw, mean_map', half_pow, ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by positivity)] at b
  refine (ENNReal.ofReal_le_ofReal ?_).trans b
  have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  norm_num at this ⊢; linarith
/-- The first 48 bytes of a uniform answer are uniform. -/
theorem mean_head (F : Seed → ℝ≥0∞) : mean (unif Out) (fun o => F fun i => o (i.castLE (by decide))) = mean (unif Seed) F := by
  let e : (Fin 48 → Fin 256) × (Fin 208 → Fin 256) ≃ Out := Fin.appendEquiv 48 208
  have he (x) : (fun i : Fin 48 => e x (i.castLE (by decide))) = x.1 := funext fun i => Fin.append_left x.1 x.2 i
  rw [← mean_unif_congr e, mean_unif_prod]
  simp only [he, mean_const]
end Tab
open Tab
theorem fewUneven : FewUneven := fun h => by
  have c := chernoff (ι := Seed) (fun o : Out => Filter (sampleInBall o)) (s := 0.135495) (l := 1 / 10 ^ 6) (by norm_num) (by norm_num)
    (by norm_num) (stream h)
  have n : (2 : ℝ) ^ 60 ≤ Fintype.card Seed := by
    have : Fintype.card Seed = 2 ^ 384 := by exact_mod_cast card_Seed
    rw [this]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num : 60 ≤ 384)
  generalize (Fintype.card Seed : ℝ) = N at c n
  simp only [mean_ind] at c
  refine c.trans ?_
  rw [half_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : exp (-(1 / 10 ^ 6 : ℝ)) ≤ 1 / (1 + 1 / 10 ^ 6) := by
    rw [exp_neg, one_div (1 + _ : ℝ)]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 / 10 ^ 6 : ℝ)])
  have d : (1 / 10 ^ 6 * 0.135495 - 0.135498 * (1 - exp (-(1 / 10 ^ 6))) : ℝ) ≤ -(1 / 10 ^ 12) := by norm_num at e ⊢; linarith
  calc _ ≤ exp ((540 : ℕ) * (-1)) := exp_le_exp.2 (by push_cast; nlinarith)
    _ ≤ _ := by
      rw [exp_nat_mul, ← one_div_pow]
      refine pow_le_pow_left₀ (exp_pos _).le ?_ _
      rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
theorem picks : Picks := fun r g t X hg => by
  unfold Balanced at hg
  rw [← mean_ind, ← mean_head] at hg
  have b := le_rest (mean_ind_add_not (unif Out) fun o => Filter (g.at o)) (by norm_num) hg
  rw [← mean_ind]
  have e := mean_ind_add_not (unif (Fin 8 → Out)) fun o => (r.choose t X fun j => g.at (o j)).isSome
  refine (ENNReal.ofReal_le_ofReal (by norm_num)).trans (rest_le (x := 0.312) e (by norm_num) ?_)
  calc _ = mean (unif (Fin 8 → Out)) fun o => ∏ j, ind ¬ Filter (g.at (o j)) := by
        refine mean_congr _ fun o _ => ?_
        rw [(steers.1 r t X _).2]
        by_cases h : ∃ j, Filter (g.at (o j))
        · obtain ⟨j, hj⟩ := id h
          rw [ind_neg (not_not.2 h), prod_eq_zero (mem_univ j) (ind_neg (not_not.2 hj))]
        · rw [ind_pos h, prod_eq_one fun j _ => ind_pos fun hj => h ⟨j, hj⟩]
    _ = (mean (unif Out) fun o => ind ¬ Filter (g.at o)) ^ 8 := by
        rw [mean_prod fun _ o => ind ¬ Filter (g.at o), prod_const, card_univ, Fintype.card_fin]
    _ ≤ .ofReal (1 - 0.135495) ^ 8 := pow_le_pow_left' b _
    _ ≤ _ := by rw [← ENNReal.ofReal_pow (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
end AllLive.Proof
