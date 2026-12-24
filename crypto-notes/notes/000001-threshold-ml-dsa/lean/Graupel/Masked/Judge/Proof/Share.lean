import Graupel.Masked.Judge.Proof.Fits
/-! # The bound on misses -/
namespace Graupel.Masked.Judge
open Set Real MeasureTheory ProbabilityTheory

theorem q_eq : q = 8380417 := rfl

theorem centred_le (x : ℝ) (k : ℤ) : |centred x| ≤ |x - q * k| := by
  have e : ∀ n : ℤ, x - q * n = q * (x / q - n) := fun n => by rw [q_eq]; ring
  rw [centred, e, e, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (round_le _ _) (abs_nonneg _)

theorem half_le (j : ℤ) : q / 2 ≤ |q * j - q / 2| := by
  rw [q_eq]
  rcases le_or_gt j 0 with h | h
  · have : (j : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_abs.2 (.inr (by linarith))
  · have : (1 : ℝ) ≤ j := by exact_mod_cast h
    exact le_abs.2 (.inl (by linarith))

theorem sign_int (x : ℝ) : ∃ s : ℤ, signOf x = s ∧ (s : ℝ) * s = 1 ∧ |(s : ℝ)| = 1 := by
  unfold signOf; split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

theorem fS_thin (T V : ℕ) : fS T V * thin T V ≤ 62530000 := by
  have n : (0 : ℝ) < nH T V := by exact_mod_cast Nat.succ_pos _
  have : (2 * fS T V : ℝ) ≤ nH T V := by exact_mod_cast (by unfold fS nH; omega : 2 * fS T V ≤ nH T V)
  rw [thin, ← mul_div_assoc, div_le_iff₀ n, sigma]
  nlinarith

theorem honest_le {T V : ℕ} (h : V ≤ 128) : honest T V ≤ 153200 := by
  have n : (1 : ℝ) ≤ nH T V := by exact_mod_cast Nat.succ_pos _
  have a : thin T V ≤ 2.01 * sigma ^ 2 := div_le_self (by positivity) n
  have b : ((V - fS T V : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (by omega : V - fS T V ≤ 128)
  have := mul_le_mul b a (thin_pos T V).le (by norm_num)
  refine sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [sigma, sigmaX] at *
  linarith

theorem bound_nonneg (T V : ℕ) (x : ℝ) : 0 ≤ bound T V x := by
  have := thin_pos T V
  have : 0 < honest T V := by linarith [le_honest T V]
  unfold bound; positivity

theorem room {T V : ℕ} (h : V ≤ 128) (x : ℝ) : fS T V * bound T V x ≤ 453000 := by
  have t := thin_pos T V
  have l := le_honest T V
  have f := fS_thin T V
  have f2 : (2 * fS T V : ℝ) ≤ 128 := by exact_mod_cast (by unfold fS; omega : 2 * fS T V ≤ 128)
  have a : fS T V * √(2 * thin T V) ≤ 89500 := by
    rw [← sqrt_sq (Nat.cast_nonneg (fS T V)), ← sqrt_mul (sq_nonneg _)]
    refine sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := mul_le_mul f2 f (by positivity) (by norm_num)
    nlinarith
  have b : fS T V * (thin T V / honest T V ^ 2 * min |x| (7 * honest T V)) ≤ 5100 := by
    have p : 0 < honest T V := by linarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (by positivity)).trans ?_
    rw [show fS T V * (thin T V / honest T V ^ 2 * (7 * honest T V)) = 7 * (fS T V * thin T V) / honest T V by field_simp,
      div_le_iff₀ p]
    linarith
  rw [bound, mul_add]
  linarith

theorem lean_slow (T V : ℕ) {x : ℝ} (h : edge ≤ |x|) : reach T V ≤ |x| - fS T V * bound T V x := by
  have l := le_honest T V
  have p : 0 < honest T V ^ 2 := by have : 0 < honest T V := by linarith
                                    positivity
  have c : fS T V * (thin T V / honest T V ^ 2) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one p]; nlinarith [fS_thin T V]
  have c0 : 0 ≤ fS T V * (thin T V / honest T V ^ 2) := by have := thin_pos T V; positivity
  have e : min |edge| (7 * honest T V) = edge := by
    rw [edge_eq, abs_of_pos (by norm_num), min_eq_left (by linarith)]
  have m := min_le_left |x| (7 * honest T V)
  rw [reach, bound, bound, e]
  nlinarith

theorem step_holds : ClaimStep := by
  intro T V θ h lie _ _ hV hθ ⟨big, hid⟩
  set z := centred (h + lie) with hz
  obtain ⟨s, e, s2, s1⟩ := sign_int z
  have f0 : (0 : ℝ) ≤ fS T V := Nat.cast_nonneg _
  have fθ := mul_le_mul_of_nonneg_left hθ f0
  have r := room (T := T) hV z
  have re : reach T V ≤ 524092 := by
    rw [reach, edge_eq, ← edge_eq]; nlinarith [bound_nonneg T V edge]
  have near : |z| ≤ |h| + |centred (s * lie)| := by
    refine (centred_le _ (s * round (s * lie / q))).trans (le_of_eq_of_le ?_ ((abs_add_le h (s * centred (s * lie))).trans_eq ?_))
    · congr 1; rw [centred]; push_cast; linear_combination (-lie) * s2
    · rw [abs_mul, s1, one_mul]
  have l := le_honest T V
  have u := honest_le (T := T) hV
  rw [Visible, e, abs_mul, s1, one_mul, margin] at hid
  split_ifs at hid with c
  · linarith [not_lt.1 hid]
  rcases not_and_or.1 hid with a | a
  · linarith [not_lt.1 a, lean_slow T V big]
  · have k := half_le (s * round ((h + lie) / q) - round ((s * lie - q / 2) / q))
    have : q * ((s * round ((h + lie) / q) - round ((s * lie - q / 2) / q) : ℤ) : ℝ) - q / 2 =
        s * (h - z) + centred (s * lie - q / 2) := by
      rw [hz, centred, centred]; push_cast; ring
    rw [this] at k
    have b := (abs_add_le (s * (h - z)) (centred (s * lie - q / 2))).trans
      (add_le_add_left (by rw [abs_mul, s1, one_mul]; exact abs_sub h z : |s * (h - z)| ≤ |h| + |z|) _)
    have := q_eq
    linarith [not_lt.1 a, not_lt.1 c]

theorem share_holds : ClaimShare := by
  intro T V Ω _ μ _ θ h lie h1 h2 h3 law hθ
  have p : 0 < honest T V := by linarith [le_honest T V]
  have sub : {ω | ∃ p, Unseen T V (θ p ω) (h p ω) (lie p ω)} ⊆ ⋃ p, h p ⁻¹' {x | reach T V ≤ |x|} := fun ω ⟨p, u⟩ =>
    mem_iUnion.2 ⟨p, step_holds T V _ _ _ h1 h2 h3 (hθ p ω) u⟩
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (2 * tail (reach T V / honest T V)) fun i _ => ?_).trans_eq (by simp [share]; ring)
  have m : MeasurableSet {x : ℝ | reach T V ≤ |x|} := measurableSet_le measurable_const continuous_abs.measurable
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (law i).aemeasurable m, (law i).map_eq]
  exact normal_abs p _

/-! ## The figures at six sizes -/

/-- `σ_t²` and `σ_h²` as rational numbers. -/
def thinQ (T V : ℕ) : ℚ := 2.01 * 7887.62 ^ 2 / nH T V
def honestQ (T V : ℕ) : ℚ := 86354.6 ^ 2 + (V - fS T V : ℕ) * thinQ T V
/-- The numerator of the argument of the tail, with `a` for the root of `2σ_t²`. -/
def reachQ (T V : ℕ) (a : ℚ) : ℚ := 524092 - fS T V * (5 * a + thinQ T V / honestQ T V * 524092)

/-- The test that the bound in percent lies over `lo` and under `hi`. -/
def between (T V : ℕ) (lo hi : ℚ) : Bool :=
  let a := root (2 * thinQ T V) (-1)
  let a' := root (2 * thinQ T V) 2
  let b := root (honestQ T V) (-1)
  let b' := root (honestQ T V) 2
  a * a ≤ 2 * thinQ T V && 0 ≤ a' && 2 * thinQ T V ≤ a' * a' && 0 < b && b * b ≤ honestQ T V && 0 ≤ b' && honestQ T V ≤ b' * b' &&
    0 ≤ reachQ T V a' && 0 ≤ lo && above 256000 (reachQ T V a / b) lo && under 256000 (reachQ T V a' / b') hi

theorem of_between {T V : ℕ} {lo hi : ℚ} (h : between T V lo hi = true) : 100 * share T V ∈ Ioc (lo : ℝ) hi := by
  simp only [between, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, b0⟩, b1⟩, b2⟩, b3⟩, r0⟩, l0⟩, ab⟩, un⟩ := h
  generalize root (2 * thinQ T V) (-1) = a at *
  generalize root (2 * thinQ T V) 2 = a' at *
  generalize root (honestQ T V) (-1) = b at *
  generalize root (honestQ T V) 2 = b' at *
  have t : thin T V = thinQ T V := by simp only [thin, thinQ, sigma]; push_cast; rfl
  have s : sigmaX ^ 2 + (V - fS T V : ℕ) * thin T V = honestQ T V := by
    rw [t, honestQ, sigmaX]; generalize V - fS T V = k; push_cast; rfl
  have A : (a : ℝ) ≤ √(2 * thin T V) := le_sqrt_of_sq_le (by rw [t, sq]; exact_mod_cast a1)
  have A' : √(2 * thin T V) ≤ a' := sqrt_le_iff.2 ⟨by exact_mod_cast a2, by rw [t, sq]; exact_mod_cast a3⟩
  have B : (b : ℝ) ≤ honest T V := le_sqrt_of_sq_le (by rw [s, sq]; exact_mod_cast b1)
  have B' : honest T V ≤ b' := sqrt_le_iff.2 ⟨by exact_mod_cast b2, by rw [s, sq]; exact_mod_cast b3⟩
  have B0 : (0 : ℝ) < b := by exact_mod_cast b0
  have R0 : (0 : ℝ) ≤ reachQ T V a' := by exact_mod_cast r0
  have f0 : (0 : ℝ) ≤ fS T V := Nat.cast_nonneg _
  have e : ∀ x : ℚ, (reachQ T V x : ℝ) = reach T V - fS T V * 5 * (x - √(2 * thin T V)) := fun x => by
    rw [reach, bound_edge, s, edge_eq, reachQ]; push_cast; rw [← t]; ring
  have R : reach T V ≤ reachQ T V a := by rw [e]; nlinarith
  have R' : (reachQ T V a' : ℝ) ≤ reach T V := by rw [e]; nlinarith
  have x := of_above ab (by norm_num) l0 (y := reach T V / honest T V) (by
    push_cast; exact div_le_div₀ (R0.trans (R'.trans R)) R B0 B)
  have y := of_under un (by norm_num) (y := reach T V / honest T V) (by
    push_cast; exact div_le_div₀ (R0.trans R') R' (B0.trans_le B) B')
  rw [share]
  push_cast at x y
  constructor <;> linarith

theorem row_holds : ClaimRow := by
  have a := of_between (T := 3) (V := 5) (lo := 0.006) (hi := 0.01) (by decide +kernel)
  have b := of_between (T := 7) (V := 10) (lo := 0.005) (hi := 0.01) (by decide +kernel)
  have c := of_between (T := 13) (V := 25) (lo := 1.1) (hi := 1.2) (by decide +kernel)
  have d := of_between (T := 17) (V := 25) (lo := 0.31) (hi := 0.32) (by decide +kernel)
  have e := of_between (T := 67) (V := 100) (lo := 74) (hi := 75) (by decide +kernel)
  have f := of_between (T := 34) (V := 100) (lo := 100) (hi := 3000) (by decide +kernel)
  push_cast at a b c d e f
  exact ⟨a, b, c, d, e, f.1⟩

end Graupel.Masked.Judge
