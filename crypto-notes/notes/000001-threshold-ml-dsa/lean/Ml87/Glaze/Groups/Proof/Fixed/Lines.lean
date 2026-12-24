import Ml87.Glaze.Centred.Game.Proof.Fixed.ScoreProgram
import Ml87.Glaze.Groups.Statement.Fixed
import Ml87.Glaze.Groups.Proof.Check.Rows
import Ml87.Glaze.Groups.Proof.Ripple.Lines
-- A copy of `Ml87.Glaze.Joined.Proof.Fixed.Lines` for keys on small groups.
/-! # The variances of the lines, and the constants of the programs against the reals -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Real Finset Rip
open Fixed.Score (log_two_mem)
variable {L : Line} {x : Common.Pair} {κ : Fin 128 → ℤ}

theorem lines_var : ∀ L ∈ lines, let ρ := L.toRow; 0 < ρ.T' ∧ 256 * ρ.T' < ρ.dev₁ ^ 2 ∧ (∀ d ∈ [ρ.dev₂, if ρ.dev₀ = 0 then ρ.dev₂ else ρ.dev₀], ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') < 12 * d ^ 2) ∧
    0 < ρ.D ∧ ρ.D ≤ 2520 ∧ ∀ b, let v := Spec.variance ρ b; let w := Spec.variance ρ 2
      1000 ^ 2 * v.2 ≤ v.1 ∧ v.1 ≤ 44500 ^ 2 * v.2 ∧ w.1 * v.2 ≤ v.1 * w.2 ∧ 100 * (v.1 * w.2) ≤ 3844 * (w.1 * v.2) := by decide +kernel

theorem variance_pos (h : L ∈ lines) (b : Fin 3) : 0 < (Spec.variance L.toRow b).1 ∧ 0 < (Spec.variance L.toRow b).2 := by
  obtain ⟨T, -, -, -, -, v⟩ := lines_var L h
  have p : 0 < (Spec.variance L.toRow b).2 := by rw [Spec.variance]; split_ifs <;> omega
  exact ⟨by have := (v b).1; omega, p⟩

theorem dev_root (h : L ∈ lines) (p : Fin 15) : (L.checked x κ).dev p = √((Spec.variance L.toRow (Spec.part L.toRow p)).1 / (Spec.variance L.toRow (Spec.part L.toRow p)).2) := by
  obtain ⟨T, v1, v2, -⟩ := lines_var L h
  have T : (0 : ℝ) < L.T' := by exact_mod_cast T
  have second (d : ℕ) (l : L.T' * L.cell ^ 2 + 256 * (12 * L.T') < 12 * d ^ 2) :
      L.second d ^ 2 - 16 ^ 2 = (12 * d ^ 2 - L.T' * L.cell ^ 2 - 256 * (12 * L.T') : ℕ) / (12 * L.T' : ℕ) := by
    have v3 : (L.T' : ℝ) * L.cell ^ 2 ≤ 12 * d ^ 2 := by exact_mod_cast (Nat.le_add_right ..).trans l.le
    rw [Row.second, sq_sqrt (div_nonneg (sub_nonneg.2 v3) (by positivity)), Nat.sub_sub, Nat.cast_sub l.le]
    push_cast; field_simp; ring
  simp only [Line.checked, Row.checked, Spec.part]
  by_cases c : p.val < 7
  · simp only [c, if_true, Spec.variance, Row.dev]
    rw [sq_sqrt (by positivity), Nat.cast_sub v1.le]
    congr 1; push_cast; field_simp; ring
  by_cases c' : p.val = 7
  · by_cases z : L.dev₀ = 0 <;> simp only [c', Row.devZero, second _ (v2 _ (.tail _ (.head _)))] <;> simp [z, Spec.variance]
  · simp only [c, c', Row.dev, second _ (v2 _ (.head _))]; simp [Spec.variance]

theorem dev_eq (h : L ∈ lines) (p : Fin 15) : (L.checked x κ).dev p ^ 2 = (Spec.variance L.toRow (Spec.part L.toRow p)).1 / (Spec.variance L.toRow (Spec.part L.toRow p)).2 := by
  rw [dev_root h, sq_sqrt (by positivity)]

theorem dev_mem (h : L ∈ lines) : ∃ V : ℝ, 0 < V ∧ ∀ p, V ≤ (L.checked x κ).dev p ^ 2 ∧ (L.checked x κ).dev p ^ 2 ≤ 6.2 ^ 2 * V ∧
    1000 ≤ (L.checked x κ).dev p ∧ (L.checked x κ).dev p ≤ 44500 := by
  obtain ⟨-, -, -, -, -, v⟩ := lines_var L h
  have p1 (b) : (0 : ℝ) < (Spec.variance L.toRow b).1 := Nat.cast_pos.2 (variance_pos h b).1
  have p2 (b) : (0 : ℝ) < (Spec.variance L.toRow b).2 := Nat.cast_pos.2 (variance_pos h b).2
  refine ⟨_, div_pos (p1 2) (p2 2), fun p => ?_⟩
  obtain ⟨v1, v2, v3, v4⟩ := v (Spec.part L.toRow p)
  have v4 := (Nat.cast_le (α := ℝ)).2 v4
  rw [dev_eq h, dev_root h, div_le_div_iff₀ (p2 _) (p2 _), ← mul_div_assoc, div_le_div_iff₀ (p2 _) (p2 _), le_sqrt' (by norm_num), le_div_iff₀ (p2 _),
    sqrt_le_left (by norm_num), div_le_iff₀ (p2 _)]
  push_cast at v4
  exact ⟨by exact_mod_cast v3, by linarith, by exact_mod_cast v1, by exact_mod_cast v2⟩

theorem root_mem (h : L ∈ lines) : 1 ≤ √(1 + L.t) ∧ √(1 + L.t) ≤ 1.001 :=
  ⟨le_sqrt_of_sq_le (by linarith [(lineFacts h).t.1]), sqrt_le_iff.2 ⟨by norm_num, by linarith [(lineFacts h).t.2]⟩⟩
theorem len_le (h : L ∈ lines) : (L.checked x κ).len ≤ 0.129 :=
  (div_le_self (by linarith [(lineFacts h).B.1]) (root_mem h).1).trans ((Check.B_mem h).2.trans (by
    simpa using (Rat.cast_le (K := ℝ)).2 ((by decide +kernel : ∀ L ∈ lines, Check.lenOf L Qty.lnHi ≤ 0.129) L h)))

/-! ## The constants -/
def lo : ℚ := 966106166171702452789019208761976768099341 / 2 ^ 140
def hi : ℚ := 966106166171702452789019208761976768099345 / 2 ^ 140
theorem lo_le : (lo : ℝ) ≤ log 2 := by rw [lo]; push_cast; exact log_two_mem.1
theorem le_hi : log 2 ≤ (hi : ℝ) := by rw [hi]; push_cast; exact log_two_mem.2
theorem lo_pos : (0 : ℝ) < lo := by rw [lo]; positivity
open Check (lenOf tOf)
def series (x : ℚ) : ℚ := -∑ i ∈ range 10, (-x) ^ (i + 1) / (i + 1)
theorem series_near {x : ℚ} (h0 : (0 : ℝ) ≤ x) (h1 : (x : ℝ) ≤ 1 / 800) : |log (1 + x) - series x| ≤ 1 / 2 ^ 105 := by
  have a := abs_log_sub_add_sum_range_le (x := -(x : ℝ)) (by rw [abs_neg, abs_of_nonneg h0]; linarith) 10
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add, add_comm] at a
  rw [series]; push_cast; rw [sub_neg_eq_add]
  refine a.trans ((div_le_div₀ (by positivity) (pow_le_pow_left₀ h0 h1 _) (show (0 : ℝ) < 799 / 800 by norm_num) (by linarith)).trans (by norm_num))
theorem near : ∀ L ∈ lines, let f := L.follow; let w (l : ℚ) : ℚ := L.m₀ / (6 * 2 ^ 21) * l; let v : ℤ := ln126 * f.m₀ / (6 * 2 ^ 21)
    (0 ≤ tOf L lo ∧ tOf L hi ≤ 1 / 800 ∧ 0 ≤ lenOf L lo ∧ w hi ≤ 1 / 2 ^ 18 ∧ f.b ^ 2 ≤ 2 ^ 32 ∧ 2 ≤ f.root96 ∧ 4 ≤ f.inverse) ∧
    (2 ^ 95 * tOf L hi ≤ f.halfT + 1 ∧ f.halfT - 1 ≤ 2 ^ 95 * tOf L lo) ∧
    (2 ^ 192 * (1 + tOf L hi) ≤ (f.root96 + 1 : ℚ) ^ 2 ∧ (f.root96 - 1 : ℚ) ^ 2 ≤ 2 ^ 192 * (1 + tOf L lo)) ∧
    (2 ^ 126 * w hi ≤ (v : ℚ) + 2 ∧ (v : ℚ) - 2 ≤ 2 ^ 126 * w lo) ∧
    ((2 ^ 126 * w hi) ^ 2 ≤ (f.inverse + 3 : ℚ) ^ 2 * (1 + tOf L lo) ∧ (f.inverse - 3 : ℚ) ^ 2 * (1 + tOf L hi) ≤ (2 ^ 126 * w lo) ^ 2) ∧
    2 ^ 80 * (257 / 2 * (series (tOf L hi) + 1 / 2 ^ 105) + lenOf L hi ^ 2 / 2 - lenOf L lo ^ 2 / (2 * (1 + tOf L hi))) ≤ f.lift + 1 ∧
    f.lift - 1 ≤ 2 ^ 80 * (257 / 2 * (series (tOf L lo) - 1 / 2 ^ 105) + lenOf L lo ^ 2 / 2 - lenOf L hi ^ 2 / (2 * (1 + tOf L lo))) := by decide +kernel
/-- The constants of Follow lie near their real values. -/
structure Consts (L : Line) : Prop where
  small : 0 < 1 / L.scale ∧ 1 / L.scale ≤ 1 / 2 ^ 18 ∧ (L.b : ℝ) ^ 2 ≤ 2 ^ 32
  half : |L.follow.halfT - 2 ^ 95 * L.t| ≤ 1
  root : |L.follow.root96 - 2 ^ 96 * √(1 + L.t)| ≤ 1
  plain : |((ln126 * L.follow.m₀ / (6 * 2 ^ 21) : ℤ) : ℝ) - 2 ^ 126 * (1 / L.scale)| ≤ 2
  inverse : |L.follow.inverse - 2 ^ 126 * (1 / (L.scale * √(1 + L.t)))| ≤ 3
  lift : |L.follow.lift - 2 ^ 80 * (L.B ^ 2 / 2 + L.Ct)| ≤ 1
theorem consts (h : L ∈ lines) : Consts L := by
  obtain ⟨⟨z₁, z₂, z₃, z₄, z₅, z₆, z₇⟩, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩, e₁, e₂⟩ := near L h
  have p := lo_pos; have l₁ := lo_le; have l₂ := le_hi
  have m : (0 : ℝ) < L.m₀ := Nat.cast_pos.2 (Check.agree L h).1
  have b : (0 : ℝ) < L.follow.b := Int.cast_pos.2 (Check.agree L h).2.1
  have t₁ : (tOf L lo : ℝ) ≤ L.t := by rw [Check.t_eq, tOf]; push_cast; gcongr
  have t₂ : L.t ≤ (tOf L hi : ℝ) := by rw [Check.t_eq, tOf]; push_cast; gcongr
  have B₁ : (lenOf L lo : ℝ) ≤ L.B := by rw [Check.B_eq, Check.b_eq h, lenOf]; push_cast; gcongr
  have B₂ : L.B ≤ (lenOf L hi : ℝ) := by rw [Check.B_eq, Check.b_eq h, lenOf]; push_cast; gcongr
  have s : 1 / L.scale = L.m₀ / (6 * 2 ^ 21) * log 2 := by rw [Line.scale, one_div_div]; ring
  have w₁ : ((L.m₀ / (6 * 2 ^ 21) * lo : ℚ) : ℝ) ≤ 1 / L.scale := by rw [s]; push_cast; gcongr
  have w₂ : 1 / L.scale ≤ ((L.m₀ / (6 * 2 ^ 21) * hi : ℚ) : ℝ) := by rw [s]; push_cast; gcongr
  have w₀ : (0 : ℝ) < ((L.m₀ / (6 * 2 ^ 21) * lo : ℚ) : ℝ) := by push_cast; positivity
  replace z₁ : (0 : ℝ) ≤ tOf L lo := by exact_mod_cast z₁
  replace z₂ := (Rat.cast_le (K := ℝ)).2 z₂
  replace z₃ : (0 : ℝ) ≤ lenOf L lo := by exact_mod_cast z₃
  replace z₄ := (Rat.cast_le (K := ℝ)).2 z₄
  replace z₅ : (L.follow.b : ℝ) ^ 2 ≤ 2 ^ 32 := by exact_mod_cast z₅
  replace z₆ : (2 : ℝ) ≤ L.follow.root96 := by exact_mod_cast z₆
  replace z₇ : (4 : ℝ) ≤ L.follow.inverse := by exact_mod_cast z₇
  have s₁ := (abs_le.1 (series_near z₁ (by push_cast at z₂; linarith))).1
  have s₂ := (abs_le.1 (series_near (z₁.trans (t₁.trans t₂)) (by push_cast at z₂; exact z₂))).2
  have g₁ : log (1 + tOf L lo) ≤ log (1 + L.t) := log_le_log (by linarith) (by linarith)
  have g₂ : log (1 + L.t) ≤ log (1 + tOf L hi) := log_le_log (by linarith) (by linarith)
  have q₁ : L.B ^ 2 / (2 * (1 + L.t)) ≤ (lenOf L hi : ℝ) ^ 2 / (2 * (1 + tOf L lo)) := by gcongr; linarith
  have q₂ : (lenOf L lo : ℝ) ^ 2 / (2 * (1 + tOf L hi)) ≤ L.B ^ 2 / (2 * (1 + L.t)) := by gcongr; linarith
  have q₃ := pow_le_pow_left₀ z₃ B₁ 2
  have q₄ := pow_le_pow_left₀ (z₃.trans B₁) B₂ 2
  have r := sq_sqrt (show 0 ≤ 1 + L.t by linarith)
  have r₀ : 0 < √(1 + L.t) := sqrt_pos.2 (by linarith)
  replace a₁ := (Rat.cast_le (K := ℝ)).2 a₁; replace a₂ := (Rat.cast_le (K := ℝ)).2 a₂
  replace b₁ := (Rat.cast_le (K := ℝ)).2 b₁; replace b₂ := (Rat.cast_le (K := ℝ)).2 b₂
  replace c₁ := (Rat.cast_le (K := ℝ)).2 c₁; replace c₂ := (Rat.cast_le (K := ℝ)).2 c₂
  replace d₁ := (Rat.cast_le (K := ℝ)).2 d₁; replace d₂ := (Rat.cast_le (K := ℝ)).2 d₂
  replace e₁ := (Rat.cast_le (K := ℝ)).2 e₁; replace e₂ := (Rat.cast_le (K := ℝ)).2 e₂
  beta_reduce at z₄ c₁ c₂ d₁ d₂
  generalize (L.m₀ / (6 * 2 ^ 21) * lo : ℚ) = u at *
  generalize (L.m₀ / (6 * 2 ^ 21) * hi : ℚ) = u' at *
  have plain : |((ln126 * L.follow.m₀ / (6 * 2 ^ 21) : ℤ) : ℝ) - 2 ^ 126 * (1 / L.scale)| ≤ 2 := by
    generalize (ln126 * L.follow.m₀ / (6 * 2 ^ 21) : ℤ) = v at c₁ c₂ ⊢
    push_cast at c₁ c₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  clear c₁ c₂
  push_cast at z₄ a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂
  refine ⟨⟨by linarith, by linarith, by rwa [Check.b_eq h]⟩, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨?_, ?_⟩, plain, ?_, abs_le.2 ⟨by rw [Line.Ct]; linarith, by rw [Line.Ct]; linarith⟩⟩
  · have : 2 ^ 96 * √(1 + L.t) ≤ L.follow.root96 + 1 := (abs_le_of_sq_le_sq' (by rw [mul_pow, r]; linarith) (by linarith)).2
    linarith
  · have : L.follow.root96 - 1 ≤ 2 ^ 96 * √(1 + L.t) := (abs_le_of_sq_le_sq' (by rw [mul_pow, r]; linarith) (by positivity)).2
    linarith
  · rw [← div_div, ← mul_div_assoc]
    have x₁ : 2 ^ 126 * (1 / L.scale) ≤ (L.follow.inverse + 3) * √(1 + L.t) := (abs_le_of_sq_le_sq' (by
      rw [mul_pow _ √_, r]
      exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans (d₁.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)))) (by positivity)).2
    have x₂ : (L.follow.inverse - 3) * √(1 + L.t) ≤ 2 ^ 126 * (1 / L.scale) := (abs_le_of_sq_le_sq' (by
      rw [mul_pow _ √_, r]
      exact ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans d₂).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)) (by linarith)).2
    rw [← div_le_iff₀ r₀] at x₁; rw [← le_div_iff₀ r₀] at x₂
    exact abs_le.2 ⟨by linarith, by linarith⟩

end Glaze.Game.Joined.Fix
