import MoulinCores.Proof.Moment.Defs
import MoulinCores.Proof.Tests.Consts
import Common.Tools.Product

/-! # The moment of the tilted table: from one place to all places -/
noncomputable section
namespace MoulinCores.Moment
open Common Common.Gauss Finset Real
open scoped ENNReal

theorem logRatio_eq (k : ℕ) (ν x : Vec 5 ℤ) : logRatio k ν x = ∑ i, ratioAt k (ν i) (x i) := by
  simp only [logRatio, ratioAt, ← sum_div, sum_neg_distrib, sum_add_distrib, ← mul_sum]
  push_cast; rfl
theorem tilt_prod (k : ℕ) (ν x : Vec 5 ℤ) :
    ENNReal.ofReal (exp (logRatio k ν x)) = ∏ i, ENNReal.ofReal (exp (ratioAt k (ν i) (x i))) := by
  rw [logRatio_eq, exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
theorem plainMass_eq (k : ℕ) (o : Vec 5 ℝ) (z : Vec 5 ℤ) : plainMass k o z = ∏ i, plainAt k (o i) (z i) := by
  simp only [plainMass, smoothed, each_apply, plainAt]
  exact mean_table_prod fun i x => gauss √(smoothing k) (stepSize k * x + o i) (z i)
theorem tiltedMass_eq (k : ℕ) (ν : Vec 5 ℤ) (o : Vec 5 ℝ) (z : Vec 5 ℤ) :
    tiltedMass k ν o z = ∏ i, tiltedAt k (ν i) (o i) (z i) := by
  have e (x : Vec 5 ℤ) : ENNReal.ofReal (exp (logRatio k ν x)) * smoothed k o x (z - ν) =
      ∏ i, ENNReal.ofReal (exp (ratioAt k (ν i) (x i))) * gauss √(smoothing k) (stepSize k * x i + o i) (z i - ν i) := by
    rw [tilt_prod, smoothed, each_apply, prod_mul_distrib]; simp only [Pi.sub_apply]
  have e' := mean_table_prod fun i x => .ofReal (exp (ratioAt k (ν i) x)) * gauss √(smoothing k) (stepSize k * x + o i) (z i - ν i)
  simp only [tiltedMass, tiltedAt, e]
  rw [← e']
theorem tiltTotal_eq (k : ℕ) (ν : Vec 5 ℤ) : tiltTotal k ν = ∏ i, totalAt k (ν i) := by
  simp only [tiltTotal, tilt_prod, totalAt]
  rw [mean_table_prod fun i x => .ofReal (exp (ratioAt k (ν i) x)), ENNReal.toReal_prod]
theorem totalAt_zero (k : ℕ) : totalAt k 0 = 1 := by simp [totalAt, ratioAt, mean]
theorem plainAt_ne_top (k : ℕ) (o : ℝ) (z : ℤ) : plainAt k o z ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc plainAt k o z ≤ ∑' x, entry x := ENNReal.tsum_le_tsum fun x => mul_le_of_le_one_right' (PMF.coe_le_one _ _)
    _ = 1 := entry.tsum_coe

theorem prod_div_of_ne_top {ι : Type} (s : Finset ι) (a b : ι → ℝ≥0∞) (hb : ∀ i, b i ≠ ⊤) :
    (∏ i ∈ s, a i) / ∏ i ∈ s, b i = ∏ i ∈ s, a i / b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, prod_insert hj, ← ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top fun i _ => hb i)) (Or.inl (hb j))]
    ring

/-- The moment is the product of the moments of the places. -/
theorem moment_eq (k : ℕ) (ν : Vec 5 ℤ) (o : Vec 5 ℝ) {α : ℝ} (hα : 1 ≤ α) :
    ∑' z, tiltedMass k ν o z ^ α / plainMass k o z ^ (α - 1) =
      ∏ i, ∑' z, tiltedAt k (ν i) (o i) z ^ α / plainAt k (o i) z ^ (α - 1) := by
  rw [← Subgaussian.tsum_pi (B := fun _ : Fin (5 * 256) => ℤ) fun i z => tiltedAt k (ν i) (o i) z ^ α / plainAt k (o i) z ^ (α - 1)]
  refine tsum_congr fun z => ?_
  rw [tiltedMass_eq, plainMass_eq, ← ENNReal.prod_rpow_of_nonneg (by linarith), ← ENNReal.prod_rpow_of_nonneg (by linarith),
    prod_div_of_ne_top _ _ _ fun i => ENNReal.rpow_ne_top_of_nonneg (by linarith) (plainAt_ne_top _ _ _)]

/-- A product of factors near 1 lies above its linear part, up to squares. -/
theorem le_prod_one_add {ι : Type} (s : Finset ι) (a : ι → ℝ) (h : ∀ i, |a i| ≤ 1 / 10) :
    1 + ∑ i ∈ s, (a i - 2 * a i ^ 2) ≤ ∏ i ∈ s, (1 + a i) := by
  calc 1 + ∑ i ∈ s, (a i - 2 * a i ^ 2) ≤ exp (∑ i ∈ s, (a i - 2 * a i ^ 2)) := by linarith [add_one_le_exp (∑ i ∈ s, (a i - 2 * a i ^ 2))]
    _ = ∏ i ∈ s, exp (a i - 2 * a i ^ 2) := exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => by
      obtain ⟨h1, h2⟩ := abs_le.1 (h i)
      have hx : |a i - 2 * a i ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have := (abs_le.1 (abs_exp_sub_one_sub_id_le hx)).2
      have e : (a i - 2 * a i ^ 2) ^ 2 = a i ^ 2 * (1 - 2 * a i) ^ 2 := by ring
      have : a i ^ 2 * (1 - 2 * a i) ^ 2 ≤ a i ^ 2 * 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      linarith

/-- The cross terms of the product are small. -/
theorem prod_le {a ψ : Fin (5 * 256) → ℝ} {α : ℝ} (h2 : 2 ≤ α) (h1 : α ≤ 1024) (ha : ∀ i, |a i| ≤ 1 / 2 ^ 69) (hψ : ∀ i, 0 ≤ ψ i)
    (hs : ∑ i, ψ i ≤ α ^ 2 * (0.00062 / 2 ^ 71)) :
    ∏ i, (1 + α * a i + ψ i) ≤ 1 + α * (∏ i, (1 + a i) - 1) + α ^ 2 * (0.00069 / 2 ^ 71) := by
  have hA : |∑ i, a i| ≤ 1 / 2 ^ 58 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => ha i).trans ?_)
    norm_num
  have hq : ∑ i, a i ^ 2 ≤ 1 / 2 ^ 120 := by
    refine (sum_le_card_nsmul _ _ ((1 / 2 ^ 69) ^ 2) fun i _ => ?_).trans (by norm_num)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have low := le_prod_one_add univ a fun i => (ha i).trans (by norm_num)
  rw [sum_sub_distrib, ← mul_sum] at low
  have up : ∏ i, (1 + α * a i + ψ i) ≤ exp (α * ∑ i, a i + ∑ i, ψ i) := by
    rw [mul_sum, ← sum_add_distrib, exp_sum]
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => by linarith [add_one_le_exp (α * a i + ψ i)]
    have := (abs_le.1 (ha i)).1
    have := hψ i
    nlinarith
  have h0 : 0 ≤ ∑ i, ψ i := sum_nonneg fun i _ => hψ i
  generalize ∑ i, a i = A at hA low up
  generalize ∑ i, ψ i = Ψ at hs up h0
  generalize ∑ i, a i ^ 2 = Q at hq low
  generalize ∏ i, (1 + a i) = N at low ⊢
  obtain ⟨A1, A2⟩ := abs_le.1 hA
  have hΨ : Ψ ≤ α * (1 / 2 ^ 58) := by nlinarith
  have hU : |α * A + Ψ| ≤ α * (1 / 2 ^ 57) := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hU2 : (α * A + Ψ) ^ 2 ≤ α ^ 2 * (1 / 2 ^ 114) := by
    rw [← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) hU 2).trans_eq (by ring)
  have he := (abs_le.1 (abs_exp_sub_one_sub_id_le (hU.trans (by nlinarith)))).2
  have hN : α * (A - 2 * (1 / 2 ^ 120)) ≤ α * (N - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hα : α ≤ α ^ 2 := by nlinarith
  nlinarith

theorem le_stepSize {k : ℕ} (h : Scale k) : 20460 ≤ stepSize k := by
  rcases h with rfl | rfl | rfl <;> norm_num [stepSize]
theorem le_bits_moment : 0.00069 / 2 ^ 71 ≤ bits 81.5 := by
  have e : bits 81.5 ^ 2 = 1 / 2 ^ 163 := by
    rw [← Tests.bits_nat 163, bits, bits, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  refine le_of_sq_le_sq ?_ (Tests.bits_pos _).le |>.trans' (le_abs_self _)
  rw [e]; norm_num
theorem abs_le_of_short {ν : Vec 5 ℤ} (h : ShortShift ν) (i) : |ν i| ≤ 196 := by
  have : (ν i).natAbs ≤ 196 := (le_sup (f := fun i => (ν i).natAbs) (mem_univ i)).trans h.2
  rw [← Int.natCast_natAbs]; exact_mod_cast this
theorem short_single {n : ℤ} (h : |n| ≤ 196) (i : Fin (5 * 256)) : ShortShift (Pi.single i n) := by
  refine ⟨?_, Finset.sup_le fun j _ => ?_⟩
  · rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    obtain ⟨h1, h2⟩ := abs_le.1 h
    simp only [Pi.single_eq_same]; nlinarith
  · by_cases hj : j = i
    · subst hj; simp only [Pi.single_eq_same]; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    · simp [hj]
theorem tiltTotal_single (k : ℕ) (n : ℤ) (i : Fin (5 * 256)) : tiltTotal k (Pi.single i n) = totalAt k n := by
  rw [tiltTotal_eq, prod_eq_single i (fun j _ hj => by simp [hj, totalAt_zero]) (by simp)]; simp

theorem moment_of_onePlace (h : OnePlace) (ht : ∀ k ν, Scale k → ShortShift ν → |tiltTotal k ν - 1| ≤ bits 69.5)
    (k : ℕ) (ν : Vec 5 ℤ) (hk : Scale k) (hν : ShortShift ν) (o : Vec 5 ℝ) (α : ℝ) (h2 : 2 ≤ α) (h1 : α ≤ 1024) :
    ∑' z, tiltedMass k ν o z ^ α / plainMass k o z ^ (α - 1) ≤ .ofReal (1 + α * (tiltTotal k ν - 1) + α ^ 2 * bits 81.5) := by
  have ha (i) : |totalAt k (ν i) - 1| ≤ 1 / 2 ^ 69 := by
    rw [← tiltTotal_single k (ν i) i]
    exact (ht k _ hk (short_single (abs_le_of_short hν i) i)).trans (Tests.bits_le 69 (by norm_num))
  have hψ (i) : 0 ≤ (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) := by positivity
  have hΔ := le_stepSize hk
  have hs : ∑ i, (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) ≤ α ^ 2 * (0.00062 / 2 ^ 71) := by
    have e : ∑ i, (α * ν i / stepSize k) ^ 2 * (0.3638 / 2 ^ 71) =
        α ^ 2 * ((∑ i, (ν i : ℝ) ^ 2) / stepSize k ^ 2 * (0.3638 / 2 ^ 71)) := by
      rw [sum_div, sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have hn : ∑ i, (ν i : ℝ) ^ 2 ≤ 843 ^ 2 := by exact_mod_cast hν.1
    have : (∑ i, (ν i : ℝ) ^ 2) / stepSize k ^ 2 ≤ 843 ^ 2 / 20460 ^ 2 := by gcongr
    rw [e]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)) (sq_nonneg _)
  have key := prod_le h2 h1 ha hψ hs
  simp only [add_sub_cancel] at key
  rw [moment_eq k ν o (by linarith)]
  refine (prod_le_prod' fun i _ => h k (ν i) (o i) α hk (abs_le_of_short hν i) h2 h1).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by have := (abs_le.1 (ha i)).1; have := hψ i; nlinarith, tiltTotal_eq]
  exact ENNReal.ofReal_le_ofReal (key.trans (by gcongr; exact le_bits_moment))

/-- Lemma 4 from its parts. -/
theorem tableBounds_of_parts (h : OnePlace) (ht : ∀ k ν, Scale k → ShortShift ν → |tiltTotal k ν - 1| ≤ bits 69.5)
    (hl : ∀ k ν, Scale k → ShortShift ν → lack k ν ≤ .ofReal (bits 68.7))
    (hf : ∀ k ν, Scale k → ShortShift ν → table.toOuterMeasure {x | logRatio k ν x < -farEnd k} ≤ .ofReal (bits 167)) :
    TableBounds := fun k ν hk hν =>
  ⟨ht k ν hk hν, moment_of_onePlace h ht k ν hk hν, hl k ν hk hν, hf k ν hk hν⟩

end MoulinCores.Moment
