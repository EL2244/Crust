import Graupel.Keygen.Whole.Statement.Sampler
/-! # Key generation: decimal bounds on the widths, and the loss at small smoothing errors -/
noncomputable section
namespace Graupel.Keygen.Whole.Widths
open Finset Common Common.Lattice Common.Gauss

/-! ## Exact squares -/
theorem width_nonneg (i : ℕ) (named : List ℕ) : 0 ≤ width i named := by unfold width chainDeviation; positivity
theorem width_sq (i : ℕ) (named : List ℕ) (n : ℕ) (h : (((List.range' 1 i).map chainWeight ++ named).map (· ^ 2)).sum = n) :
    width i named ^ 2 = 174.24 * n := by
  have e : ∀ l : List ℕ, (l.map fun k : ℕ => (k : ℝ) ^ 2).sum = ((l.map (· ^ 2)).sum : ℕ) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl
  rw [width, chainDeviation, e, h, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num
theorem between {s c lo hi : ℝ} (hs : 0 ≤ s) (h : s ^ 2 = c) (hhi : 0 ≤ hi) (l : lo ^ 2 ≤ c) (u : c ≤ hi ^ 2) :
    lo ≤ s ∧ s ≤ hi := ⟨le_of_sq_le_sq' (h ▸ l) hs, le_of_sq_le_sq' (h ▸ u) hhi⟩
  where le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem wide_sq : wide ^ 2 = 174.24 * 27102654289491996201 := by
  simpa [wide] using width_sq 12 [5018819977] 27102654289491996201 (by decide +kernel)
theorem gammaWidth_sq : gammaWidth ^ 2 = 174.24 * 33656011499494161210055455082469 / 2 ^ 108 := by
  rw [gammaWidth, div_pow, width_sq 19 [650 * 2 ^ 43] 33656011499494161210055455082469 (by decide +kernel)]; norm_num
theorem secondWidth_sq : secondWidth ^ 2 = 174.24 * 51694213328043 := by
  simpa [secondWidth] using width_sq 9 [5764803] 51694213328043 (by decide +kernel)
theorem thirdWidth_sq : thirdWidth ^ 2 = 174.24 * 3308429485565764 := by
  simpa [thirdWidth] using width_sq 10 [49407927] 3308429485565764 (by decide +kernel)
theorem seedError_sq : width 2 [22, 8] ^ 2 = 174.24 * 585 := by simpa using width_sq 2 [22, 8] 585 (by decide +kernel)
theorem rowMask_sq : width 3 [60, 6] ^ 2 = 174.24 * 5354 := by simpa using width_sq 3 [60, 6] 5354 (by decide +kernel)
theorem seedMask_sq : width 5 [4218] ^ 2 = 174.24 * 21581679 := by simpa using width_sq 5 [4218] 21581679 (by decide +kernel)
theorem lowMask_sq : width 6 [6962] ^ 2 = 174.24 * 226526000 := by simpa using width_sq 6 [6962] 226526000 (by decide +kernel)
theorem highMask_sq : width 5 [6747] ^ 2 = 174.24 * 49312164 := by simpa using width_sq 5 [6747] 49312164 (by decide +kernel)
theorem tieWidth_sq : tieWidth ^ 2 = 180000 ^ 2 + (2 ^ 16 * 90600) ^ 2 := Real.sq_sqrt (by positivity)

/-! ## Decimal bounds -/
theorem wide_mem : 68719476739 ≤ wide ∧ wide ≤ 68719476740 :=
  between (width_nonneg _ _) wide_sq (by norm_num) (by norm_num) (by norm_num)
theorem gammaWidth_mem : 4.250945 ≤ gammaWidth ∧ gammaWidth ≤ 4.2509451 :=
  between (div_nonneg (width_nonneg _ _) (by positivity)) gammaWidth_sq (by norm_num) (by norm_num) (by norm_num)
theorem secondWidth_mem : 94906268 ≤ secondWidth ∧ secondWidth ≤ 94906269 :=
  between (width_nonneg _ _) secondWidth_sq (by norm_num) (by norm_num) (by norm_num)
theorem thirdWidth_mem : 759250125 ≤ thirdWidth ∧ thirdWidth ≤ 759250126 :=
  between (width_nonneg _ _) thirdWidth_sq (by norm_num) (by norm_num) (by norm_num)
theorem rowError_mem : 5.091168 ≤ √25.92 ∧ √25.92 ≤ 5.091169 :=
  between (Real.sqrt_nonneg _) (Real.sq_sqrt (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
theorem seedError_mem : 319.2654 ≤ width 2 [22, 8] ∧ width 2 [22, 8] ≤ 319.2655 :=
  between (width_nonneg _ _) seedError_sq (by norm_num) (by norm_num) (by norm_num)
theorem rowMask_mem : 965.8576 ≤ width 3 [60, 6] ∧ width 3 [60, 6] ≤ 965.8577 :=
  between (width_nonneg _ _) rowMask_sq (by norm_num) (by norm_num) (by norm_num)
theorem seedMask_mem : 61322.03 ≤ width 5 [4218] ∧ width 5 [4218] ≤ 61322.04 :=
  between (width_nonneg _ _) seedMask_sq (by norm_num) (by norm_num) (by norm_num)
theorem lowMask_mem : 198670.3 ≤ width 6 [6962] ∧ width 6 [6962] ≤ 198670.31 :=
  between (width_nonneg _ _) lowMask_sq (by norm_num) (by norm_num) (by norm_num)
theorem highMask_mem : 92693.85 ≤ width 5 [6747] ∧ width 5 [6747] ≤ 92693.86 :=
  between (width_nonneg _ _) highMask_sq (by norm_num) (by norm_num) (by norm_num)
theorem tieWidth_mem : 5937561602 ≤ tieWidth ∧ tieWidth ≤ 5937561603 :=
  between (Real.sqrt_nonneg _) tieWidth_sq (by norm_num) (by norm_num) (by norm_num)
/-- The part of the mask of a digit sum that no hint reads. -/
theorem restWide_sq : √(wide ^ 2 - 2 ^ 68) ^ 2 = wide ^ 2 - 2 ^ 68 := Real.sq_sqrt (by rw [wide_sq]; norm_num)
theorem restWide_mem : 66537347243 ≤ √(wide ^ 2 - 2 ^ 68) ∧ √(wide ^ 2 - 2 ^ 68) ≤ 66537347244 :=
  between (Real.sqrt_nonneg _) (restWide_sq.trans (by rw [wide_sq])) (by norm_num) (by norm_num) (by norm_num)
theorem two_pow_le_wide : 2 ^ 36 ≤ wide := le_trans (by norm_num) wide_mem.1
theorem two_pow_le_secondWidth_sq : 2 ^ 53 ≤ secondWidth ^ 2 := by rw [secondWidth_sq]; norm_num
theorem two_pow_le_thirdWidth_sq : 2 ^ 59 ≤ thirdWidth ^ 2 := by rw [thirdWidth_sq]; norm_num

theorem errorWidth_seed {g : Group} (h : g.Seed) : errorWidth g = width 2 [22, 8] := if_pos h
theorem errorWidth_row {g : Group} (h : ¬ g.Seed) : errorWidth g = √25.92 := if_neg h
theorem errorWidth_mem (g : Group) : 5.091168 ≤ errorWidth g ∧ errorWidth g ≤ 319.2655 := by
  have := rowError_mem
  have := seedError_mem
  by_cases h : g.Seed
  · rw [errorWidth_seed h]; constructor <;> linarith
  · rw [errorWidth_row h]; constructor <;> linarith
/-- The four kinds of masks of projections. -/
theorem mask_cases (i : Fin 28672) :
    (i.val / 512 < 51 ∧ maskWidth i = width 3 [60, 6] ∧ maskHard i = 965) ∨
    (51 ≤ i.val / 512 ∧ i.val / 512 < 54 ∧ maskWidth i = width 5 [4218] ∧ maskHard i = 60700) ∨
    (i.val / 512 = 54 ∧ maskWidth i = width 6 [6962] ∧ maskHard i = 180000) ∨
    (i.val / 512 = 55 ∧ maskWidth i = width 5 [6747] ∧ maskHard i = 90600) := by
  have := i.isLt
  simp only [maskWidth, maskHard]
  split_ifs with a b c
  · exact .inl ⟨a, rfl, rfl⟩
  · exact .inr (.inl ⟨by omega, b, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨c, rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨by omega, rfl, rfl⟩))
theorem maskWidth_mem (i : Fin 28672) : 965.8576 ≤ maskWidth i ∧ maskWidth i ≤ 198670.31 := by
  have := rowMask_mem
  have := seedMask_mem
  have := lowMask_mem
  have := highMask_mem
  rcases mask_cases i with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> constructor <;> linarith
theorem maskHard_mem (i : Fin 28672) : 965 ≤ maskHard i ∧ maskHard i ≤ 180000 := by
  rcases mask_cases i with ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> norm_num

/-! ## The loss -/
/-- One factor of the loss. -/
theorem factor_le {δ ε : ℝ} (h0 : 0 ≤ δ) (h : δ ≤ ε) (hε : ε ≤ 1 / 3) : (1 + δ) / (1 - δ) ≤ Real.exp (3 * ε) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_le_iff₀ (by linarith)]
  nlinarith
variable {ι : Type} [Fintype ι] {w : ι → ℝ}
theorem loss_nonneg {ε : ℝ} (hε : ε ≤ 1 / 3) (h : ∀ i, delta (w i) ≤ ε) : 0 ≤ loss w :=
  prod_nonneg fun i _ => div_nonneg (by linarith [delta_nonneg (w i)]) (by linarith [h i])
/-- If each smoothing error is at most ε ≤ 1/3, the loss is at most exp(3 ε) for each coordinate. -/
theorem loss_le {ε : ℝ} (hε : ε ≤ 1 / 3) (h : ∀ i, delta (w i) ≤ ε) : loss w ≤ Real.exp (Fintype.card ι * (3 * ε)) := by
  rw [Real.exp_nat_mul, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun i _ => div_nonneg (by linarith [delta_nonneg (w i)]) (by linarith [h i]))
    fun i _ => factor_le (delta_nonneg _) (h i) hε
/-- The same for widths of at least a, on at most n coordinates. -/
theorem loss_le_of_width {a k : ℝ} {n : ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hd : delta a ≤ 2 ^ (-k)) (h : ∀ i, a ≤ w i)
    (hn : Fintype.card ι ≤ n) : loss w ≤ Real.exp (n * (3 * 2 ^ (-k))) := by
  have third : (2 : ℝ) ^ (-k) ≤ 1 / 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show -k ≤ -2 by linarith)).trans (by norm_num)
  refine (loss_le third fun i => (delta_antitone ha (h i)).trans hd).trans ?_
  have : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hn
  gcongr
theorem delta_ten_le : delta 10 ≤ (2 : ℝ) ^ (-(2000 : ℝ)) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  apply delta_le_rpow (by norm_num) <;> nlinarith
/-- At widths of 3 or more, on at most 2 ^ 22 coordinates. -/
theorem loss_three (h : ∀ i, 3 ≤ w i) (hn : Fintype.card ι ≤ 2 ^ 22) : loss w ≤ Real.exp (2 ^ (-231 : ℝ)) := by
  refine (loss_le_of_width (by norm_num) (by norm_num) delta_three_le h hn).trans (Real.exp_le_exp.2 ?_)
  have : (2 : ℝ) ^ (-(255.2 : ℝ)) ≤ 2 ^ (-231 : ℝ) * 2 ^ (-24 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (-24 : ℝ) = 1 / 2 ^ 24 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have p : (0 : ℝ) < 2 ^ (-231 : ℝ) := by positivity
  rw [e] at this
  push_cast
  linarith

/-! ## The sizes of the index types -/
theorem card_digit : Fintype.card Digit = 4364 := by
  rw [Fintype.card_sigma, ← (proxy_equiv% Target).sum_comp]
  simp only [Fintype.card_fin]
  decide +kernel
theorem card_place : Fintype.card Place = 222784 := (Fintype.card_congr places).trans (Fintype.card_fin _)
end Graupel.Keygen.Whole.Widths
