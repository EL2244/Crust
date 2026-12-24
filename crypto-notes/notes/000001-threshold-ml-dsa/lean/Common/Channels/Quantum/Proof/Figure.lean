import Common.Channels.Quantum.Statement
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The terms in numbers -/
noncomputable section
namespace Common.Channels.Quantum
open Common.Threshold
set_option exponentiation.threshold 1024

/-- The root term is at most `2^-115`, and the added terms stay under `255/256` of `2^-87`. -/
theorem terms_small {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} (Γ : Suite ρ) {n q d h b : ℕ}
    (hT : Fintype.card Γ.Tag = 2 ^ 256) (hR : Fintype.card Γ.Rnd = 2 ^ 512) (hF : Fintype.card Γ.Fp = 2 ^ 512)
    (hN : ρ.N ≤ 256) (hb : b ≤ 256) (hn : n ≤ 2 ^ 128) (hd : d ≤ q) (hq : q + h ≤ 2 ^ 140) :
    root Γ n q d h b ≤ 1 / 2 ^ 115 ∧ extra Γ n q d h b ≤ 255 / 2 ^ 95 := by
  have calls : (gameCalls ρ n b : ℝ) ≤ 2 ^ 137 := by
    have : gameCalls ρ n b ≤ 2 ^ 128 * 512 := Nat.mul_le_mul hn (by omega)
    exact_mod_cast this.trans_eq (by norm_num)
  have tags : (n : ℝ) * ρ.N ≤ 2 ^ 136 := by exact_mod_cast (Nat.mul_le_mul hn hN).trans_eq (by norm_num)
  have depth : (d : ℝ) * q ≤ 2 ^ 280 := by
    have : q ≤ 2 ^ 140 := by omega
    exact_mod_cast (Nat.mul_le_mul (hd.trans this) this).trans_eq (by norm_num)
  have both : (q : ℝ) + h ≤ 2 ^ 140 := by exact_mod_cast hq
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  simp only [root, extra, Gains.quantum, hT, hR, hF, Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  generalize gameCalls ρ n b = c at calls ⊢
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hide : √((d : ℝ) * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 116 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ (2 : ℝ) ^ 280 * (1 / 2 ^ 512) := by gcongr
      _ ≤ _ := by norm_num
  have factor : Real.pi ^ 2 * (2 * (q : ℝ) + (c + h)) ^ 3 / (3 * 2 ^ 512) ≤ 3.15 ^ 2 * (2 ^ 141 + 2 ^ 137) ^ 3 / (3 * 2 ^ 512) := by
    have := Real.pi_pos
    gcongr ?_ ^ 2 * ?_ ^ 3 / _
    · exact Real.pi_lt_d2.le
    · linarith
  have guess : (n : ℝ) * ρ.N / 2 ^ 256 ≤ 2 ^ 136 / 2 ^ 256 := by gcongr
  have look : ((c : ℝ) + h) * (1 / 2 ^ 512) ≤ 2 ^ 141 * (1 / 2 ^ 512) := by gcongr; linarith
  refine ⟨(mul_le_mul_of_nonneg_left hide zero_le_two).trans (by norm_num),
    (add_le_add (add_le_add guess factor) look).trans (by norm_num)⟩
theorem figure_holds : Figure := fun _ _ _ Γ _ _ _ _ _ hT hR hF hN hb hn hd hq =>
  (terms_small Γ hT hR hF hN hb hn hd hq).imp (·.trans (by norm_num)) (·.trans (by norm_num))
/-- The root form without roots, for a right side of at most 2. -/
theorem Near.le_add {L R x e : ℝ} (h : Near L R x e) (h0 : 0 ≤ R + e) (h2 : R + e ≤ 2) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    L ≤ R + e + 4 * x := by
  have s : √(R + e) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have l : L ≤ (√(R + e) + x) ^ 2 := (Real.sqrt_le_iff.1 h).2
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (R + e)]
theorem root_nonneg {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} (Γ : Suite ρ) (n q d h b : ℕ) : 0 ≤ root Γ n q d h b := by
  simp only [root, Gains.quantum]; positivity
theorem extra_nonneg {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} (Γ : Suite ρ) (n q d h b : ℕ) : 0 ≤ extra Γ n q d h b := by
  simp only [extra, Gains.quantum]; positivity
theorem linear_holds : Linear := fun _ _ _ Γ n q d h b L R hT hR hF hN hb hn hd hq R0 R1 near => by
  obtain ⟨x, e⟩ := terms_small Γ hT hR hF hN hb hn hd hq
  have x0 := root_nonneg Γ n q d h b
  have e0 := extra_nonneg Γ n q d h b
  have e1 : extra Γ n q d h b ≤ 1 := e.trans (by norm_num)
  have := Near.le_add near (by linarith) (by linarith) x0 (x.trans (by norm_num))
  have k : (255 : ℝ) / 2 ^ 95 + 4 * (1 / 2 ^ 115) ≤ 1 / 2 ^ 87 := by norm_num
  linarith
end Common.Channels.Quantum
