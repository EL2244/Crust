import MoulinTables.Statement.Engine.Digested
import MoulinTables.Statement.Two.Engine.Digested
import MoulinCores.Proof.Join.Figures

/-! # The topmost bound at one set of caps -/
noncomputable section
set_option exponentiation.threshold 800
namespace MoulinTables
open MoulinCores (bits)
open MoulinCores.Join

theorem factors_le {N : ℕ} (h : N ≤ 25) : 0 ≤ factors N ∧ factors N ≤ 1.00181 := by
  have b : bits 23.4 ≤ 1 / 2 ^ 23 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num) : bits 23.4 ≤ bits 23).trans_eq (bits_ofNat 23)
  have n : (N : ℝ) ≤ 25 := by exact_mod_cast h
  have x : (N : ℝ) * bits 23.4 ≤ 25 * (1 / 2 ^ 23) := mul_le_mul n b (bits_pos _).le (by norm_num)
  have e : Real.exp (25 * (1 / 2 ^ 23)) ≤ 1 / (1 - 25 * (1 / 2 ^ 23)) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  refine ⟨by unfold factors; positivity, ?_⟩
  have := (Real.exp_le_exp.2 x).trans e
  unfold factors; norm_num at this ⊢; linarith
theorem floor_le (r : Row) (Q : ℕ) {h m : ℕ} (hh : h ≤ 2 ^ 150) (hm : m ≤ 2 ^ 144) : r.floor Q h m ≤ 1 / 2 ^ 181 + 2 * Q * bits r.farBits := by
  have a : (h : ℝ) ≤ 2 ^ 150 := by exact_mod_cast hh
  have b : (m : ℝ) ≤ 2 ^ 144 := by exact_mod_cast hm
  simp only [Row.floor, bits_ofNat 217, bits_ofNat 299, bits_ofNat 333, bits_ofNat 490]
  refine add_le_add ?_ le_rfl
  calc _ ≤ (1 : ℝ) / 2 ^ 217 + 1 / 2 ^ 299 + (2 ^ 144 + 1) * (1 / 2 ^ 333) + (2 ^ 150 + 2 ^ 18 * (2 ^ 144 + 1)) * (2 ^ 144 + 1) * (1 / 2 ^ 490) := by gcongr
    _ ≤ _ := by norm_num
theorem far_le {Q : ℕ} (h : Q ≤ 2 ^ 65) {x : ℝ} (k : ℕ) (e : bits x ≤ 1 / 2 ^ k) : 2 * (Q : ℝ) * bits x ≤ 2 * 2 ^ 65 * (1 / 2 ^ k) := by
  have : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast h
  have := bits_pos x
  gcongr

theorem Run.topNumbers (s : Run.SpecifiedNumbers) (l : Run.LayeredNumbers) (d : Run.DigestNumbers) : Run.TopNumbers := by
  intro p F C C' X V L z b N c q r ε δ J hε hN most dg fresh key mac fam k link apart zm first hb zδ zη k₁ k₂ k₃ hδ cap h raw fn h' moves hq hr steps items
  have sq : p.N ^ 2 ≤ 625 := Nat.pow_le_pow_left hN 2
  have a := s p F C C' X V z b { c with h' := c.h' + r, moves := c.moves + r, steps := c.steps + p.N ^ 2 } ε J hε hN most dg fresh key mac fam k link apart zm first hb zδ zη
    (by dsimp only; omega) raw fn (by dsimp only; omega) (by dsimp only; omega) items
  have e : F.relayed { c with h' := c.h' + r, moves := c.moves + r, steps := c.steps + p.N ^ 2 } = F.relayed c + r := by simp only [Run.Frame.relayed]; ring
  rw [e] at a
  have a₂ := l p F C C' V L δ (q + r) (c.moves + r) hN k₁ k₂ k₃ hδ (by omega) (by omega)
  have a₃ := d p F r c.moves dg (by omega) (by omega)
  have m : F.relayed c + r ≤ 1538 * 2 ^ 128 := by
    have := Nat.mul_le_mul most (show 6 * c.items + 3 * c.fn ≤ 6 * 2 ^ 100 + 3 * 2 ^ 128 by omega)
    simp only [Run.Frame.relayed]; omega
  have f := floor_le .three N (h := c.h + 544 * (F.relayed c + r)) (m := 33 * (F.relayed c + r)) (by omega) (by omega)
  have g := far_le cap 160 (bits_ofNat 160).le
  obtain ⟨f₀, f₁⟩ := factors_le hN
  have p₀ : 0 ≤ 2 * (N : ℝ) * bits 160 := by have := bits_pos 160; positivity
  intro h₁ m₁ sum
  have t : factors p.N * (2 * ((h₁ : ℝ) + m₁) * ε + floor N (c.h + 544 * m₁) (33 * m₁)) ≤
      factors p.N * (2 * N * bits 160) + 1.00181 * (bits 116 + 1 / 2 ^ 181) := by
    have u : 2 * ((h₁ : ℝ) + m₁) * ε + floor N (c.h + 544 * m₁) (33 * m₁) ≤ 2 * N * bits 160 + (bits 116 + 1 / 2 ^ 181) := by
      have := a.2.le; have f' : floor N (c.h + 544 * m₁) (33 * m₁) ≤ 1 / 2 ^ 181 + 2 * N * bits 160 := f
      dsimp only at this; linarith
    refine (mul_le_mul_of_nonneg_left u f₀).trans ((mul_add ..).trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right f₁ ?_)))
    have := bits_pos 116; positivity
  have w : factors p.N * (2 * N * bits 160) ≤ 1.00181 * (2 * 2 ^ 65 * (1 / 2 ^ 160)) := mul_le_mul f₁ g p₀ (by norm_num)
  have a₁ := a.1
  dsimp only at a₁
  simp only [sum, bits_ofNat 118, bits_ofNat 126, bits_ofNat 223, bits_ofNat 116, bits_ofNat 94] at a₁ a₂ a₃ t ⊢
  constructor <;> norm_num at a₁ a₂ a₃ t w ⊢ <;> linarith

theorem Two.Run.topNumbers (s : Two.Run.SpecifiedNumbers) (l : Two.Run.LayeredNumbers) (d : Two.Run.DigestNumbers) : Two.Run.TopNumbers := by
  intro p F C C' X V L z b N c q r ε δ J hε hN most dg fresh key mac fam k link apart zm first hb zδ zη k₁ k₂ k₃ hδ cap h raw fn h' moves hq hr steps items
  have sq : p.N ^ 2 ≤ 625 := Nat.pow_le_pow_left hN 2
  have a := s p F C C' X V z b { c with h' := c.h' + r, moves := c.moves + r, steps := c.steps + p.N ^ 2 } ε J hε hN most dg fresh key mac fam k link apart zm first hb zδ zη
    h (by dsimp only; omega) raw fn (by dsimp only; omega) (by dsimp only; omega) items
  have e : F.relayed { c with h' := c.h' + r, moves := c.moves + r, steps := c.steps + p.N ^ 2 } = F.relayed c + r := by simp only [Two.Run.Frame.relayed]; ring
  rw [e] at a
  have a₂ := l p F C C' V L δ (q + r) (c.moves + r) hN k₁ k₂ k₃ hδ (by omega) (by omega)
  have a₃ := d p F r c.moves dg (by omega) (by omega)
  have m : F.relayed c + r ≤ 258 * 2 ^ 128 := by
    have := Nat.mul_le_mul most (show 4 * c.items + 2 * c.fn ≤ 4 * 2 ^ 100 + 2 * 2 ^ 128 by omega)
    simp only [Two.Run.Frame.relayed]; omega
  have f := floor_le p.row N (h := c.h + 1088 * (F.relayed c + r)) (m := 49 * (F.relayed c + r)) (by omega) (by omega)
  obtain ⟨f₀, f₁⟩ := factors_le hN
  intro h₁ m₁ sum
  have t (k : ℕ) (e : bits p.row.farBits ≤ 1 / 2 ^ k) : factors p.N * (2 * ((h₁ : ℝ) + m₁) * ε + p.row.floor N (c.h + 1088 * m₁) (49 * m₁)) ≤
      1.00181 * (bits 118 + 1 / 2 ^ 181 + 2 * 2 ^ 65 * (1 / 2 ^ k)) := by
    have u : 2 * ((h₁ : ℝ) + m₁) * ε + p.row.floor N (c.h + 1088 * m₁) (49 * m₁) ≤ bits 118 + 1 / 2 ^ 181 + 2 * 2 ^ 65 * (1 / 2 ^ k) := by
      have := a.2.1.le; have := far_le cap k e
      have f' : p.row.floor N (c.h + 1088 * m₁) (49 * m₁) ≤ 1 / 2 ^ 181 + 2 * N * bits p.row.farBits := f
      dsimp only at *; linarith
    refine (mul_le_mul_of_nonneg_left u f₀).trans (mul_le_mul_of_nonneg_right f₁ ?_)
    have := bits_pos 118; positivity
  have le (k : ℕ) (e : (k : ℝ) ≤ p.row.farBits) : bits p.row.farBits ≤ 1 / 2 ^ k :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg e) : (2 : ℝ) ^ (-p.row.farBits) ≤ 2 ^ (-(k : ℝ))).trans_eq
      (by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div])
  have a₁ := a.1
  dsimp only at a₁
  refine ⟨fun row => ?_, ?_⟩
  · have t := t 500 (le 500 (by rcases row with e | e <;> rw [e] <;> norm_num [Row.farBits]))
    simp only [sum, bits_ofNat 118, bits_ofNat 126, bits_ofNat 223, bits_ofNat 117] at a₁ a₂ a₃ t ⊢
    norm_num at a₁ a₂ a₃ t ⊢; linarith
  · have t := t 160 (le 160 (by cases p.row <;> norm_num [Row.farBits]))
    simp only [sum, bits_ofNat 118, bits_ofNat 126, bits_ofNat 223, bits_ofNat 94] at a₁ a₂ a₃ t ⊢
    norm_num at a₁ a₂ a₃ t ⊢; linarith

end MoulinTables
