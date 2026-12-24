import RimeCapped.Proof.Rows.Plan
/-! # Each row meets the premises -/
namespace RimeCapped.Rows
open Classical Finset Real Common Row

/-- Plain facts on the integers. -/
theorem plain : ∀ r ∈ rows, (1 ≤ r.ns ∧ r.ns ≤ r.K ∧ r.m ≤ 256 ∧ (r.L.toPNat' * r.L'.toPNat' : ℕ) ∣ 523776) ∧
    (0 < r.b1 ∧ 0 < r.bA ∧ r.bA < r.bB) ∧ (r.f1 ≤ 1024 ∧ r.f2 ≤ 1024) ∧ (0 < r.X1 ∧ 0 < r.X2 ∧ 0 < r.chi ∧ 0 < r.lm) ∧
    (2 ≤ r.picked.a ∧ 2 ≤ r.picked.R ∧ 4 ≤ r.picked.a ∧ 0 ≤ r.picked.Γ0) ∧
    (0 < r.counts.length ∧ r.counts.getD (r.counts.length - 1) 0 = 0) := by decide +kernel
theorem piece_widths : ∀ r ∈ rows, ((1 + r.a1 / 2 ^ 15 : ℚ) ≤ r.X1 ∧ (1 + r.a2 / 2 ^ 15 : ℚ) ≤ r.X2) ∧
    (2 ^ 20 / r.X1 + (1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48 : ℚ) < 2 ^ 18 ∧
    (2 ^ 20 / r.X2 + (1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40 : ℚ) < 2 ^ 18 := by decide +kernel

theorem piece_ok {X a : ℕ} {pool : ℝ} (h0 : 0 < X) (h1 : (1 + a / 2 ^ 15 : ℚ) ≤ X) (h2 : (2 ^ 20 / X + pool : ℝ) < 2 ^ 18) :
    1 + 2 * (a / 2 ^ 16 / (X / 2 ^ 20) : ℝ) * √(X / 2 ^ 20) ^ 2 ≤ 2 ^ 20 * √(X / 2 ^ 20) ^ 2 ∧ 1 / √(X / 2 ^ 20) ^ 2 + pool < 2 ^ 18 := by
  have p : (0 : ℝ) < X := by exact_mod_cast h0
  have h1' : (1 + a / 2 ^ 15 : ℝ) ≤ X := by have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  rw [sq_sqrt (by positivity), mul_assoc, div_mul_cancel₀ _ (by positivity), one_div_div]
  exact ⟨by linarith, h2⟩

theorem level_mono {ρ : Row} {n : ℕ} (h : ∀ z < n, ρ.level z ≤ ρ.level (z + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ρ.level a ≤ ρ.level b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (h b (by omega))

theorem half_pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)

theorem rowsFit_of (hs : Smooth) (hc : Coarse) (hf : Fine) (hl : Levels) (hk : Costs) : RowsFit := by
  intro r hr t ht n f
  obtain ⟨p1, ⟨v1, v2, v3⟩, ⟨s1, s2⟩, ⟨x1, x2, x3, x4⟩, ⟨o1, o2, o3, o4⟩, c1, c2⟩ := plain r hr
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := piece_widths r hr
  have lv := hl r hr t n f
  have v1' : (0 : ℝ) < r.b1 := by exact_mod_cast v1
  have v2' : (0 : ℝ) < r.bA := by exact_mod_cast v2
  have v3' : (r.bA : ℝ) < r.bB := by exact_mod_cast v3
  have share {k : ℕ} (h : k ≤ 1024) : (0 : ℝ) ≤ 1 - k / 2 ^ 10 ∧ (1 : ℝ) - k / 2 ^ 10 ≤ 1 := by
    have : (k : ℝ) ≤ 1024 := by exact_mod_cast h
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith
  have x1' : (0 : ℝ) < r.X1 := by exact_mod_cast x1
  have x2' : (0 : ℝ) < r.X2 := by exact_mod_cast x2
  have o1' : (4 : ℝ) ≤ r.picked.a := by exact_mod_cast o3
  have o2' : (2 : ℝ) ≤ r.picked.R := by exact_mod_cast o2
  refine ⟨p1, ⟨?_, ?_, ?_⟩, hc r hr t, hf r hr t, ⟨share s1, share s2, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨?_, ?_, ?_⟩, ⟨?_, half_pow_le (by norm_num)⟩, ⟨?_, ?_⟩, ?_, ?_, hs r hr t n f⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, (hk r hr t n f).1⟩,
    ⟨sqrt_nonneg _, lv⟩, ht.passes, ht.admits, fun x s h => ⟨(ht.check x s h).1, fun z hz => ?_⟩⟩
  · exact div_pos (by positivity) v1'
  · exact div_pos (by positivity) (v2'.trans v3')
  · exact div_lt_div_of_pos_left (by positivity) v2' v3'
  · show (0 : ℝ) ≤ 1 / 4; norm_num
  · intro h; have : (1 / 4 : ℝ) = 0 := h; norm_num at this
  · show (0 : ℝ) < 490; norm_num
  · dsimp only; positivity
  · dsimp only; positivity
  · exact sqrt_pos.2 (by positivity)
  · exact sqrt_pos.2 (by positivity)
  · show (0 : ℝ) < r.chi; exact_mod_cast x3
  · dsimp only; positivity
  · dsimp only; positivity
  · rw [if_neg (by simp)]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact piece_ok x1 w1 (by have := (Rat.cast_lt (K := ℝ)).2 w3; push_cast at this; exact this)
    · exact piece_ok x2 w2 (by have := (Rat.cast_lt (K := ℝ)).2 w4; push_cast at this; exact this)
  · show (0 : ℝ) < 0.14; norm_num
  · show (0.14 : ℝ) < 1; norm_num
  · show (0.14 : ℝ) ≤ 1 - 1 / 4; norm_num
  · exact div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  · show (0 : ℝ) < 1 / 2 ^ 8; norm_num
  · show (1 : ℝ) / 2 ^ 8 < 1; norm_num
  · show (0 : ℝ) < 110; norm_num
  · exact div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  · exact one_lt_exp_iff.2 (div_pos (by exact_mod_cast x4) (by positivity))
  · show (2 : ℝ) ≤ r.picked.a; linarith
  · show (1 : ℝ) < r.picked.R; linarith
  · show (1 : ℝ) < r.picked.a * (1 - 1 / r.picked.R)
    have : (1 : ℝ) / r.picked.R ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) o2'
    nlinarith
  · show (0 : ℝ) ≤ r.picked.Γ0; exact_mod_cast o4
  · show (0 : ℝ) ≤ 1 / 2 ^ 57; norm_num
  · by_cases hz' : z < r.counts.length
    · exact (ht.check x s h).2 z hz'
    · have k := (ht.check x s h).2 (r.counts.length - 1) (by omega)
      have m := level_mono (n := 40) (fun z hz => (lv z hz).1) (a := r.counts.length - 1) (b := z) (by omega) (le_of_lt hz)
      refine (card_le_card fun i hi => ?_).trans (k.trans ((le_of_eq c2).trans (Nat.zero_le _)))
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact fun y hy => ⟨(hi y hy).1, m.trans_lt (hi y hy).2⟩
end RimeCapped.Rows
