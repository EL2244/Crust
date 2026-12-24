import Cost.Proof.Leak.Draw
/-! # Wide draws by a ladder, and the values that draws can give -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Common.Gauss Real
open scoped ENNReal
theorem mix_small : ((1 + delta 4.5) / (1 - delta 4.5)) ^ 2 - 1 ≤ 1 / 2 ^ 570 := by
  have d0 := delta_nonneg 4.5
  have d : delta 4.5 ≤ 1 / 2 ^ 574 := by
    have h1 := pi_sq_gt; have h2 := Real.log_two_lt_d9
    refine (delta_le_rpow (k := 574) (by norm_num) (by nlinarith) (by nlinarith)).trans (le_of_eq ?_)
    rw [Real.rpow_neg zero_le_two, one_div, show (574 : ℝ) = (574 : ℕ) by norm_num, Real.rpow_natCast]
  have e : (1 : ℝ) / 2 ^ 570 = 16 * (1 / 2 ^ 574) := by norm_num
  have s : (1 : ℝ) / 2 ^ 574 ≤ 1 / 8 := by norm_num
  rw [e]
  generalize (1 : ℝ) / 2 ^ 574 = η at *
  generalize delta 4.5 = δ at *
  have q : 0 < 1 - δ := by linarith
  have r : (1 + δ) / (1 - δ) ≤ 1 + 3 * η := by rw [div_le_iff₀ q]; nlinarith
  have r0 : 0 ≤ (1 + δ) / (1 - δ) := by positivity
  nlinarith
theorem rung_near : statDist (gauss 24) (centred (window 576 1) rung) ≤ 1 / 2 ^ 563 := by
  have := centred_near (a := 576) (d := 1) one_pos (by norm_num) (by norm_num)
  rwa [show √(((576 : ℕ) : ℝ) / (1 : ℕ)) = 24 by rw [show (((576 : ℕ) : ℝ) / (1 : ℕ)) = 24 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at this
/-- The variance after j steps from the variance v. -/
def risen (v : ℝ) (j : ℕ) : ℝ := 16 ^ j * v + 192 * (16 ^ j - 1) / 5
theorem climb_near {p : PMF ℤ} {v ε : ℝ} (hv : 49 ≤ v) (h : statDist (gauss √v) p ≤ ε) :
    ∀ j, statDist (gauss √(risen v j)) (climb p j) ≤ ε + j * (1 / 2 ^ 563 + 1 / 2 ^ 570)
  | 0 => by simpa [risen, climb] using h
  | j + 1 => by
    have ih := climb_near hv h j
    have g : 49 ≤ risen v j := by
      have : (1 : ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
      unfold risen; nlinarith
    have s : risen v (j + 1) = 24 ^ 2 + 4 ^ 2 * risen v j := by unfold risen; ring
    obtain ⟨b, hb⟩ : ∃ b, b = √(risen v j) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = √(risen v (j + 1)) := ⟨_, rfl⟩
    have b2 : b ^ 2 = risen v j := by rw [hb, Real.sq_sqrt (by linarith)]
    have c2 : c ^ 2 = 24 ^ 2 + 4 ^ 2 * b ^ 2 := by rw [hc, Real.sq_sqrt (by rw [s]; linarith), s, b2]
    have b7 : 7 ≤ b := hb ▸ Real.le_sqrt_of_sq_le (by linarith)
    have c0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
    have c5 : 24 ≤ c := by nlinarith
    have w : 4.5 ≤ 24 * b / c := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have mix := (Short.mix_ratio (a := 24) (b := b) (c := c) (w := 24 * b / c) (l := 4) (α := 4.5) (by norm_num) (by linarith) (by linarith) c2
      (by field_simp) (by norm_num) (by norm_num) (by linarith) (by linarith) w 0).2
    have d := delta_lt_one (show (1 : ℝ) ≤ 4.5 by norm_num); have d0 := delta_nonneg 4.5
    have m := (Short.statDist_of_ratio (one_le_pow₀ (by rw [le_div_iff₀ (by linarith)]; linarith)) mix).trans mix_small
    rw [mul_zero] at m
    have e : climb p (j + 1) = (climb p j).bind fun x => (centred (window 576 1) rung).map (· + 4 * x) :=
      congrArg _ (funext fun x => congrArg _ (funext fun y => congrArg _ (add_comm _ _)))
    have t := statDist_bind_le_add (gauss b) (climb p j) (f := fun y => gauss 24 (4 * y)) (f' := fun x => (centred (window 576 1) rung).map (· + 4 * x))
      (ε := 1 / 2 ^ 563) fun y _ => by
        rw [show (4 : ℝ) * y = 0 + ((4 * y : ℤ) : ℝ) by push_cast; ring, ← gauss_map_add (by norm_num)]
        exact (statDist_map _ _ _).trans rung_near
    rw [← hb] at ih
    rw [← hc, e]
    refine (statDist_triangle _ _ _).trans ((add_le_add m t).trans ?_)
    push_cast; linarith
theorem ladderNear : LadderNear := fun a d J hd hJ lo hi => by
  have f2 : 0 < (foot a d J).2 := by unfold foot; positivity
  have n := centred_near f2 (by omega) hi
  have f2' : (0 : ℝ) < (foot a d J).2 := by exact_mod_cast f2
  have c := climb_near (v := (foot a d J).1 / (foot a d J).2) (by rw [le_div_iff₀ f2']; exact_mod_cast lo) n J
  have e : risen ((foot a d J).1 / (foot a d J).2) J = a / d := by
    have le : 192 * (16 ^ J - 1) * d ≤ 5 * a := by have : 0 < (foot a d J).1 := (by omega); unfold foot at this; omega
    have d0 : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [risen, foot]
    rw [Nat.cast_sub le]; push_cast [Nat.cast_sub (Nat.one_le_pow J 16 (by decide))]
    field_simp; ring
  rw [e] at c
  refine c.trans ?_
  have : (J : ℝ) ≤ 254 := by exact_mod_cast hJ
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right this (by positivity))).trans (by norm_num)
theorem tilted_length (F : ℕ) : ∀ l : List ℕ, (tilted F l).1.length = l.length
  | [] => rfl | _ :: l => congrArg (· + 1) (tilted_length F l)
theorem pick_le {l : List ℕ} {i : ℕ} (h : i ∈ (pick l).support) : i ≤ l.length := by
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact place_le ..
theorem centred_le {T : ℕ} {l : List ℕ} (hl : l.length = 2 * T + 1) {z : ℤ} (h : z ∈ (centred T l).support) : |z| ≤ T + 1 := by
  obtain ⟨i, hi, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have := pick_le hi; rw [abs_le]; omega
theorem climb_le {p : PMF ℤ} {B : ℤ} (h : ∀ z ∈ p.support, |z| ≤ B) : ∀ j, ∀ z ∈ (climb p j).support, |z| + 235 ≤ 4 ^ j * (B + 235)
  | 0, z, hz => by simpa using h z hz
  | j + 1, z, hz => by
    obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain rfl : z = 4 * x + y := (PMF.mem_support_pure_iff ..).1 hz
    have a := climb_le h j x hx
    have b := centred_le (base_length _) hy
    rw [show window 576 1 = 702 by decide +kernel] at b
    have := abs_add_le (4 * x) y
    rw [abs_mul, show |(4 : ℤ)| = 4 from rfl] at this
    rw [pow_succ, mul_right_comm]; push_cast at b; omega
theorem supports : Supports := ⟨fun a d T l x hl z hz => by
  obtain ⟨i, hi, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  have := pick_le hi
  rw [moved, tilted_length, hl] at this
  rw [add_sub_cancel_right, abs_le]; omega, fun a d J z hz => by
  have := climb_le (B := (window (foot a d J).1 (foot a d J).2 : ℤ) + 1) (fun z hz => centred_le (base_length _) hz) J z hz
  have p : (0 : ℤ) < 4 ^ J := by positivity
  push_cast; nlinarith⟩
end Cost.Leak
