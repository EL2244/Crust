import MoulinCores.Proof.Verdict.Threshold

/-! # Lemma 3: the chance of a pass, over the coin -/
noncomputable section
namespace MoulinCores
open Common Finset
namespace Threshold

theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by
  rw [bits, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

theorem bits_pow (x : ℝ) (n : ℕ) : bits x ^ n = bits (x * n) := by
  rw [bits, bits, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]

theorem bits_pos (x : ℝ) : 0 < bits x := Real.rpow_pos_of_pos (by norm_num) _

theorem coinError_le : bits 43.2 ≤ 1e-13 := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
  rw [bits_pow, show (43.2 : ℝ) * (5 : ℕ) = (216 : ℕ) by norm_num, bits_nat]
  norm_num

theorem le_testError : 3.2e-13 ≤ testError := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (bits_pos _).le ?_
  rw [testError, bits_pow, show (41.5 : ℝ) * (2 : ℕ) = (83 : ℕ) by norm_num, bits_nat]
  norm_num

theorem testError_le : testError ≤ 3.3e-13 := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
  rw [testError, bits_pow, show (41.5 : ℝ) * (2 : ℕ) = (83 : ℕ) by norm_num, bits_nat]
  norm_num

section
variable {β : Type} (p : PMF β)
theorem chance_le_one (s : Set β) : p.toOuterMeasure s ≤ 1 := by
  rw [← (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
  exact p.toOuterMeasure.mono (Set.subset_univ _)
theorem chance_mono {s t : Set β} (h : ∀ x ∈ p.support, x ∈ s → x ∈ t) : (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono ((chance_le_one p t).trans_lt ENNReal.one_lt_top).ne (p.toOuterMeasure_mono fun x hx => h x hx.2 hx.1)
theorem chance_real_le_one (s : Set β) : (p.toOuterMeasure s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using chance_le_one p s)
end

/-- The tail of the coin at an integer threshold under `2^40`. -/
theorem tail_at (h : CoinTail) {k : ℕ} (hk : Scale k) {y : ℤ} (hy : y ≤ 2 ^ 40) :
    let b := ((coin k).toOuterMeasure {E | y ≤ E}).toReal
    let t := Real.exp (-(y / 2 ^ 41 * circle k))
    b ≤ t * (1 + 1e-13) ∧ (0 ≤ y → t * (1 - 1e-13) ≤ b) ∧ (y ≤ 0 → b = 1) := by
  intro b t
  have ht : 0 < t := Real.exp_pos _
  have near (h0 : 0 ≤ y) : |b / t - 1| ≤ 1e-13 := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := ((h k hk).2 n (by exact_mod_cast hy)).trans coinError_le
    have e : (n : ℝ) * circle k / 2 ^ 41 = ((n : ℤ) : ℝ) / 2 ^ 41 * circle k := by push_cast; ring
    rw [e] at this
    simpa only [b, t, Nat.cast_le] using this
  have one (h0 : y ≤ 0) : b = 1 := by
    simp only [b]
    rw [((coin k).toOuterMeasure_apply_eq_one_iff {E : ℕ | y ≤ E}).2 fun E _ => h0.trans (Int.natCast_nonneg E), ENNReal.toReal_one]
  refine ⟨?_, fun h0 => ?_, one⟩
  · rcases le_total 0 y with h0 | h0
    · have := (abs_le.1 (near h0)).2
      rw [mul_comm, ← div_le_iff₀ ht]; linarith
    · have hy0 : (y : ℝ) ≤ 0 := by exact_mod_cast h0
      have : 1 ≤ t := Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hy0 (by norm_num)) (circle_pos hk).le))
      rw [one h0]; nlinarith
  · have := (abs_le.1 (near h0)).1
    rw [mul_comm, ← le_div_iff₀ ht]; linarith

theorem exp_small {x : ℝ} (h : |x| ≤ 2.11e-13) : Real.exp x * (1 + 1e-13) ≤ 1 + 3.2e-13 ∧ 1 - 3.2e-13 ≤ Real.exp x * (1 - 1e-13) := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := x) (h.trans (by norm_num))
  have h2 : x ^ 2 ≤ 1e-24 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [abs_le] at h h1
  constructor <;> nlinarith

end Threshold
open Threshold

theorem verdict (h : CoinTail) : Verdict := by
  intro k s₁ c n known hidden hk hc hν hn D ω p θ b
  obtain ⟨y, δ, hy, hδ, e⟩ := threshold hk s₁ hc n known hidden hν.1 hn D rfl
  obtain ⟨s0, s1⟩ := slack_mem (k := k) n.toCover known hc D
  have L0 := circle_pos hk
  have L1 := circle_le hk
  have hp : p = Real.exp (-level k - ω) := rfl
  have hω : ω = circle k * slack k n.toCover known c D := rfl
  have hθ : θ = logRatio k (scale c s₁) n.x := rfl
  have hb : b = ((coin k).toOuterMeasure {E | ((E : ℤ) - y) % 2 ^ 41 < 33 * 2 ^ 35}).toReal := by
    simp only [b, hy]
  rw [← hθ] at e
  have b16 : bits 16 = 1 / 2 ^ 16 := by exact_mod_cast bits_nat 16
  have b17 : bits 17 = 1 / 2 ^ 17 := by exact_mod_cast bits_nat 17
  have e0 := le_testError
  have e1 := testError_le
  have sup := (h k hk).1
  clear_value b θ p ω D
  generalize slack k n.toCover known c D = σ at e s0 s1 hω
  have e' : (y : ℝ) / 2 ^ 41 * circle k = ω + level k - θ + circle k * δ := by rw [e, hω]; field_simp; ring
  have hd : |circle k * δ| ≤ 2.11e-13 := by
    rw [abs_mul, abs_of_pos L0]; nlinarith [abs_nonneg δ]
  have w0 : -7.2e-7 ≤ ω := by rw [hω]; nlinarith
  have w1 : ω ≤ circle k / 64 + 3.6e-6 := by rw [hω]; nlinarith
  refine ⟨⟨by rw [b17]; linarith, by rw [b17]; linarith⟩, fun far => ?_⟩
  have hd' := abs_le.1 hd
  have hyu : y < 31 * 2 ^ 35 := by
    have : (y : ℝ) / 2 ^ 41 * circle k < 31 / 64 * circle k := by
      rw [e']; rw [farEnd, b16] at far; linarith
    have := lt_of_mul_lt_mul_right this L0.le
    have : (y : ℝ) < 31 * 2 ^ 35 := by linarith
    exact_mod_cast this
  obtain ⟨t1, t2, t3⟩ := tail_at h hk (y := y) (by omega)
  have et : Real.exp (-(y / 2 ^ 41 * circle k)) = p * Real.exp θ * Real.exp (-(circle k * δ)) := by
    rw [hp, ← Real.exp_add, ← Real.exp_add, e']; congr 1; ring
  rw [et] at t1 t2
  obtain ⟨x1, x2⟩ := exp_small (x := -(circle k * δ)) (by rwa [abs_neg])
  have pp : 0 < p * Real.exp θ := by rw [hp]; positivity
  have up : b ≤ ((coin k).toOuterMeasure {E | y ≤ E}).toReal := by
    rw [hb]
    refine chance_mono _ fun E hE hs => ?_
    have := sup E hE
    simp only [Set.mem_setOf_eq] at hs ⊢
    omega
  have low (top : θ ≤ topEnd k) : ((coin k).toOuterMeasure {E | y ≤ E}).toReal ≤ b := by
    have hyl : -(63 * 2 ^ 29) < y := by
      have : -(63 / 4096) * circle k < (y : ℝ) / 2 ^ 41 * circle k := by
        rw [e']; rw [topEnd, b16] at top; linarith
      have := lt_of_mul_lt_mul_right this L0.le
      have : -(63 * 2 ^ 29 : ℝ) < y := by linarith
      exact_mod_cast this
    rw [hb]
    refine chance_mono _ fun E hE hs => ?_
    have := sup E hE
    simp only [Set.mem_setOf_eq] at hs ⊢
    omega
  have pos (h0 : 0 ≤ y) (top : θ ≤ topEnd k) : p * Real.exp θ * (1 - testError) ≤ b := by
    refine le_trans ?_ ((t2 h0).trans (low top))
    rw [mul_assoc (p * Real.exp θ)]
    exact mul_le_mul_of_nonneg_left (by linarith) pp.le
  refine ⟨(up.trans t1).trans ?_, fun mid => pos ?_ ?_, fun top => ?_⟩
  · rw [mul_assoc (p * Real.exp θ)]
    exact mul_le_mul_of_nonneg_left (by linarith) pp.le
  · have : 0 * circle k < (y : ℝ) / 2 ^ 41 * circle k := by rw [e']; rw [b16] at mid; linarith
    have := lt_of_mul_lt_mul_right this L0.le
    have : (0 : ℝ) < y := by linarith
    exact_mod_cast this.le
  · rw [topEnd]; linarith
  · rcases le_total 0 y with h0 | h0
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (pos h0 top)
    · refine le_trans ?_ ((t3 h0).ge.trans (low top))
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans (by linarith)

end MoulinCores
