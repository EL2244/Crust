import ExactSeeds.Proof.KeptPlan
/-! # Sums of powers of the two envelopes

High powers are summed over the main lobe by computation. Low powers follow from Parseval's identity and the sum of fourth
powers. -/
noncomputable section
set_option exponentiation.threshold 2000
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Num Common.Regularity.Windows

/-- The envelope for a coefficient of the fresh polynomials. -/
abbrev envY : Fq → ℝ := dir 1048576
/-- The envelope for a coefficient of the image. -/
abbrev envW : Fq → ℝ := mix chi (dir 522752)

theorem chi_range : 0.001955 ≤ chi ∧ chi ≤ 0.001956 := by unfold chi; norm_num [q]

theorem shape_envY : Shape envY := shape_dir (by norm_num) (by norm_num [q])
theorem shape_far : Shape (dir 522752) := shape_dir (by norm_num) (by norm_num [q])
theorem shape_envW : Shape envW := shape_mix (by linarith [chi_range.1]) (by linarith [chi_range.2]) shape_far

theorem envY_from {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 10000) {d : ℝ} (hd : 8380417 / (3.1415 * 1048576 * r) ≤ d)
    (x : Fq) (h : r ≤ x.valMinAbs.natAbs) : envY x ≤ d := by
  have a := dir_le_beyond dirichlet (W := 1048576) (by norm_num) (by norm_num [q]) r0 r1 h
  push_cast at a
  exact a.trans hd

theorem envW_from {r : ℕ} (r0 : 0 < r) (r1 : r ≤ 10000) {d : ℝ} (hd : 8380417 / (3.1415 * 522752 * r) + 0.001956 ≤ d)
    (x : Fq) (h : r ≤ x.valMinAbs.natAbs) : envW x ≤ d := by
  have a := dir_le_beyond dirichlet (W := 522752) (by norm_num) (by norm_num [q]) r0 r1 h
  have b := mix_le (c := chi) (by linarith [chi_range.1]) shape_far x
  push_cast at a
  linarith [chi_range.2]

theorem envY_near (x : Fq) (h : x.valMinAbs.natAbs ≤ 5) :
    envY x ≤ lobe 253390000000000 2077200000000 x.valMinAbs.natAbs / 10 ^ 16 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ 5 := by exact_mod_cast h
  have a := dir_le_near dirichlet (W := 1048576) (x := x) (by norm_num) (by norm_num [q]) (by push_cast; linarith)
    (by omega)
  refine le_trans ?_ (le_lobe _ _ _)
  refine a.trans ?_
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  push_cast
  nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

theorem envW_near (x : Fq) (h : x.valMinAbs.natAbs ≤ 10) :
    envW x ≤ lobe 62855000000000 128060000000 x.valMinAbs.natAbs / 10 ^ 16 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ 10 := by exact_mod_cast h
  have a := dir_le_near dirichlet (W := 522752) (x := x) (by norm_num) (by norm_num [q]) (by push_cast; linarith)
    (by omega)
  refine le_trans ?_ (le_lobe _ _ _)
  have c := chi_range
  have s := shape_far.2 x
  unfold envW mix
  generalize (x.valMinAbs.natAbs : ℝ) = n at *
  have e : (1 - chi) * dir 522752 x + chi ≤ (1 - 0.001956) * dir 522752 x + 0.001956 := by nlinarith
  refine e.trans ?_
  push_cast at a ⊢
  nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

theorem high_powers : (power envY 85 ≤ 1.25 ∧ power envY 64 ≤ 1.41 ∧ power envY 32 ≤ 1.99 ∧ power envY 19 ≤ 2.55) ∧
    power envW 85 ≤ 2.45 ∧ power envW 64 ≤ 2.81 ∧ power envW 32 ≤ 3.97 ∧ power envW 19 ≤ 5.11 := by
  have g := power_le_lobe shape_envY (N := 5) (by norm_num) envY_near
    (fun x h => envY_from (r := 6) (by norm_num) (by norm_num) (by norm_num) x h)
    (fun x h => envY_from (r := 21) (by norm_num) (by norm_num) (by norm_num) x h)
  have f := power_le_lobe shape_envW (N := 10) (by norm_num) envW_near
    (fun x h => envW_from (r := 11) (by norm_num) (by norm_num) (by norm_num) x h)
    (fun x h => envW_from (r := 41) (by norm_num) (by norm_num) (by norm_num) x h)
  exact ⟨⟨(g 85 12 (by decide +kernel) (by norm_num)).trans (by norm_num),
      (g 64 20 (by decide +kernel) (by norm_num)).trans (by norm_num),
      (g 32 49 (by decide +kernel) (by norm_num)).trans (by norm_num),
      (g 19 77 (by decide +kernel) (by norm_num)).trans (by norm_num)⟩,
    (f 85 72 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (f 64 90 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (f 32 148 (by decide +kernel) (by norm_num)).trans (by norm_num),
    (f 19 205 (by decide +kernel) (by norm_num)).trans (by norm_num)⟩

theorem sumsY : power envY 4 ≤ 5.329 ∧ power envY 2 ≤ 7.993 := by
  obtain ⟨-, a, b, -⟩ := dirichlet 1048576 (by norm_num) (by norm_num [q])
  exact ⟨b.trans_le (by norm_num [q]), a.trans_le (by norm_num [q])⟩

theorem sums_far : power (dir 522752) 4 ≤ 10.688 ∧ power (dir 522752) 2 ≤ 16.032 ∧ power (dir 522752) 1 ≤ 274 := by
  obtain ⟨-, a, b, -⟩ := dirichlet 522752 (by norm_num) (by norm_num [q])
  exact ⟨b.trans_le (by norm_num [q]), a.trans_le (by norm_num [q]),
    (power_one dirichlet (by norm_num) (by norm_num [q])).trans (by norm_num)⟩

theorem low_powers : power envW 4 ≤ 10.74 ∧ power envW 3 ≤ 16.1 ∧ power envW 2 ≤ 49.2 := by
  have c := chi_range
  have f (x : Fq) : envW x ≤ 0.998045 * dir 522752 x + 0.001956 := by unfold envW mix; nlinarith [shape_far.2 x]
  obtain ⟨f4, f2, f1⟩ := sums_far
  have F := shape_far.2
  refine ⟨(power_le_poly (by norm_num) (by norm_num) (by norm_num) (fun x => fourth_le (F x).1 (F x).2 (by norm_num)
      (by norm_num) (by norm_num) (shape_envW.2 x).1 (f x)) f4 f2 f1).trans (by norm_num),
    (power_le_poly (by norm_num) (by norm_num) (by norm_num) (fun x => cube_le (F x).1 (F x).2 (by norm_num)
      (by norm_num) (by norm_num) (shape_envW.2 x).1 (f x)) f4 f2 f1).trans (by norm_num),
    (power_le_poly (k4 := 0) (k2 := 0.998045 ^ 2) (k1 := 2 * 0.998045 * 0.001956) (k0 := 0.001956 ^ 2) le_rfl
      (by norm_num) (by norm_num) (fun x => ?_) f4 f2 f1).trans (by norm_num)⟩
  exact (pow_le_pow_left₀ (shape_envW.2 x).1 (f x) 2).trans_eq (by ring)

/-! ## The squares -/

theorem shape_sq {f : Fq → ℝ} (h : Shape f) : Shape fun x => f x ^ 2 :=
  ⟨by simp only [h.1, one_pow], fun x => ⟨sq_nonneg _, pow_le_one₀ (h.2 x).1 (h.2 x).2⟩⟩

theorem shape_sqW : Shape (mix (1 / 2 ^ 22) fun x => dir 522752 x ^ 2) :=
  shape_mix (by norm_num) (by norm_num) (shape_sq shape_far)

theorem square_powers : power (fun x => dir 1048576 x ^ 2) 1 ≤ 7.993 ∧
    power (mix (1 / 2 ^ 22) fun x => dir 522752 x ^ 2) 1 ≤ 18.031 := by
  obtain ⟨f4, f2, f1⟩ := sums_far
  refine ⟨le_trans (le_of_eq ?_) sumsY.2, (power_le_poly (k4 := 0) (k2 := 1) (k1 := 0) (k0 := 1 / 2 ^ 22) le_rfl
    zero_le_one le_rfl (fun x => ?_) f4 f2 f1).trans (by norm_num)⟩
  · simp only [power, pow_one]
  · have := mix_le (c := 1 / 2 ^ 22) (by norm_num) (shape_sq shape_far) x
    rw [pow_one]
    linarith

end ExactSeeds.Proof.Kept
