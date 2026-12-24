import Ogive.Proof.Rows.ThreeBase
/-! # Theorem 1 in numbers -/
noncomputable section
set_option exponentiation.threshold 900
namespace Ogive.Ints
open Real Common
open Rime.Constants (ec)

theorem half_le : (1 / 2 : ℝ) ≤ 1 - 1 / 2 ^ 14 ∧ (1 - 1 / 2 ^ 14 : ℝ) ≤ 1 ∧ (1 / 2 : ℝ) ≤ 1 - 1 / 2 ^ 24 ∧ (1 - 1 / 2 ^ 24 : ℝ) ≤ 1 := by norm_num
/-- The two outer powers, on a floor a and a part that the level x drives. -/
theorem outer_le {core a x p w l m e b c : ℝ} (x0 : 0 ≤ x) (w0 : 0 ≤ w) (a0 : 0 ≤ a) (h : core ≤ a + exp (0.0041901 + w) * x ^ p) (hl : l ≤ 0.00151)
    (hm : m ≤ 0.000115) (e0 : 0 ≤ e) (hb : a ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ b) (hc : (e + 1.0016 * b) ^ (1 - 1 / 2 ^ 24 : ℝ) ≤ c) :
    exp m * (e + exp l * core ^ (1 - 1 / 2 ^ 14 : ℝ)) ^ (1 - 1 / 2 ^ 24 : ℝ) ≤
      1.001 * c + exp 0.000115 * (exp (0.0057001 + w) * x ^ (p * (1 - 1 / 2 ^ 14) * (1 - 1 / 2 ^ 24))) := by
  obtain ⟨p0, p1, r0, r1⟩ := half_le
  have b0 : 0 ≤ b := (rpow_nonneg a0 _).trans hb
  have Y0 := rpow_nonneg x0 p
  have Z0 := rpow_nonneg x0 (p * (1 - 1 / 2 ^ 14))
  have G : exp 0.00151 ≤ 1.0016 := (exp_le_inv le_rfl (by norm_num) (by norm_num)).trans (by norm_num)
  have H : exp 0.000115 ≤ 1.001 := (exp_le_inv le_rfl (by norm_num) (by norm_num)).trans (by norm_num)
  have two := (rpow_mono h (by positivity) p0 p1).trans ((rpow_add_le_add_rpow a0 (by positivity) (by linarith) p1).trans
    (add_le_add hb (mul_rpow_le (one_le_exp (by positivity)) Y0 p1)))
  rw [← rpow_mul x0] at two
  have mid := mul_le_of (exp_pos _).le (exp_le_exp.2 hl) two (by positivity)
  rw [mul_add, ← mul_assoc (exp _) (exp _), ← exp_add, show 0.00151 + (0.0041901 + w) = 0.0057001 + w by ring] at mid
  have sum := add_le_add_right (mid.trans (add_le_add_left (mul_le_mul_of_nonneg_right G b0) _)) e
  rw [← add_assoc] at sum
  have three := (rpow_mono sum (by positivity) r0 r1).trans ((rpow_add_le_add_rpow (by positivity) (by positivity) (by linarith) r1).trans
    (add_le_add hc (mul_rpow_le (one_le_exp (by positivity)) Z0 r1)))
  rw [← rpow_mul x0] at three
  have c0 : 0 ≤ c := (rpow_nonneg (by positivity) _).trans hc
  refine (mul_le_of (exp_pos _).le (exp_le_exp.2 hm) three (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_right H c0) _
variable {r : Three.Line} {Γ : Setting} {w : ℝ}
theorem Read.inner (R : Read r Γ w) {x y : ℝ} (h : x ≤ y) (y0 : 0 ≤ y) :
    Ints.factor r Γ * (ec ^ (2 * Γ.Qa) * x) ^ (1 - 1 / r.α : ℝ) ≤ Ints.factor r Γ * exp (1 / 2 ^ 35) * y ^ (1 - 1 / r.α : ℝ) := by
  obtain ⟨z0, z1⟩ := R.order
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((rpow_mono (mul_le_of R.images.1 R.images.2 h y0) (by positivity) (by linarith) (by linarith)).trans
    (mul_rpow_le (one_le_exp (by positivity)) y0 (by linarith))) R.factor.1
theorem atLevel_of (figs : AllFigures) : Three.AtLevel := by
  intro r h Γ atRow hq x hx
  obtain ⟨w, R⟩ := read figs h hq
  obtain ⟨-, l1, -, m1⟩ := loss_mem h hq
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have core := (R.inner le_rfl x0).trans (mul_le_mul_of_nonneg_right R.factor.2.1 (rpow_nonneg x0 _))
  have := outer_le (a := 0) (e := 0) (b := 0) (c := 0) x0 R.cost.1 le_rfl (core.trans_eq (zero_add _).symm) l1 m1 le_rfl
    (zero_rpow (by norm_num)).le (by rw [mul_zero, add_zero]; exact (zero_rpow (by norm_num)).le)
  rw [zero_add, mul_zero, zero_add] at this
  unfold Three.driven
  rw [atRow.1]
  exact this.trans (top_le hx R.order.1 R.order.2 R.cost.1 R.room)
/-- The term ε₃ after the factor and the first power. -/
theorem Read.loop (R : Read r Γ w) {e : ℝ} (e0 : 0 ≤ e) (h : e ≤ 1.0001 * Γ.Qa / 2 ^ 197) :
    Ints.factor r Γ * exp (1 / 2 ^ 35) * e ^ (1 - 1 / r.α : ℝ) ≤ 3.3 * Γ.Qa / 2 ^ 197 := by
  obtain ⟨z0, z1⟩ := R.order
  have q0 : (0 : ℝ) ≤ Γ.Qa := Nat.cast_nonneg _
  rcases le_total (Γ.Qa : ℝ) (2 ^ 64) with c | c
  · have b : 1.0001 * (Γ.Qa : ℝ) = 0 ∨ 1 ≤ 1.0001 * (Γ.Qa : ℝ) := (Nat.eq_zero_or_pos Γ.Qa).imp (fun z => by rw [z]; norm_num) fun p => by
      have : (1 : ℝ) ≤ Γ.Qa := by exact_mod_cast p
      linarith
    have a := (rpow_scaled 197 e0 b h z0.le (by linarith)).trans (mul_le_mul_of_nonneg_left
      (exp_le_pow (y := 1.067) (b := 2.92) (by push_cast; linarith) (by norm_num) (by norm_num) (by norm_num)) (by positivity))
    have f := (R.factor.2.2 c).trans (exp_le_inv le_rfl (by norm_num) (by norm_num))
    exact (mul_le_mul f a (rpow_nonneg e0 _) (by norm_num)).trans (by linarith)
  · have a := (rpow_scaled (b := 1.0001 * Γ.Qa / 2 ^ 64) 133 e0 (.inr (by rw [le_div_iff₀ (by positivity)]; linarith)) (by linarith) z0.le (by linarith)).trans
      (mul_le_mul_of_nonneg_left (exp_le_pow (y := 0.7203) (b := 2.058) (by push_cast; linarith) (by norm_num) (by norm_num) (by norm_num)) (by positivity))
    have f := R.factor.2.1.trans (exp_le_pow (y := 0.4642) (b := 1.6) (by linarith [R.cost.2]) (by norm_num) (by norm_num) (by norm_num))
    exact (mul_le_mul f a (rpow_nonneg e0 _) (by norm_num)).trans (by linarith)
/-- The floor after the two outer powers. -/
theorem floor_le (m : ℕ) : (3.81 * m / 2 ^ 197 : ℝ) ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ 3.85 * m / 2 ^ 197 ∧
    (Three.εA + 1.0016 * (3.85 * m / 2 ^ 197)) ^ (1 - 1 / 2 ^ 24 : ℝ) ≤ 1.01 / 2 ^ 219 + 3.87 * m / 2 ^ 197 := by
  have q0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have b (c : ℝ) (c1 : 1 ≤ c) : c * (m : ℝ) = 0 ∨ 1 ≤ c * (m : ℝ) := (Nat.eq_zero_or_pos m).imp (fun z => by rw [z]; norm_num) fun p =>
    one_le_mul_of_one_le_of_one_le c1 (by exact_mod_cast p)
  have A : 0 ≤ Three.εA ∧ Three.εA ≤ 1.001 / 2 ^ 219 := by unfold Three.εA; norm_num
  refine ⟨(rpow_scaled 197 (by positivity) (b 3.81 (by norm_num)) le_rfl (by norm_num) (by norm_num)).trans ((mul_le_mul_of_nonneg_left
    (exp_le_inv (y := 0.0084) (by norm_num) (by norm_num) (by norm_num)) (by positivity)).trans (by linarith)),
    (rpow_add_le_add_rpow A.1 (by positivity) (by norm_num) (by norm_num)).trans (add_le_add ?_ ?_)⟩
  · exact (rpow_scaled 219 A.1 (.inr (by norm_num)) A.2 (by norm_num) (by norm_num)).trans ((mul_le_mul_of_nonneg_left
      (exp_le_inv (y := 0.001) (by norm_num) (by norm_num) (by norm_num)) (by positivity)).trans (by norm_num))
  · exact (rpow_scaled 197 (by positivity) (b 3.86 (by norm_num)) (by linarith) (by norm_num) (by norm_num)).trans ((mul_le_mul_of_nonneg_left
      (exp_le_inv (y := 0.001) (by norm_num) (by norm_num) (by norm_num)) (by positivity)).trans (by linarith))
theorem small_terms (hq : Γ.Qa ≤ 2 ^ 70) {n : ℕ} (hn : n ≤ 2 ^ 256) : Three.ε₂ Γ n + Three.εcut Γ ≤ 0.51 * Γ.Qa / 2 ^ 197 ∧
    0 ≤ Three.ε₃ Γ ∧ Three.ε₃ Γ ≤ 1.0001 * Γ.Qa / 2 ^ 197 := by
  have q' : (Γ.Qa : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hq
  have n' : (n : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hn
  have q0 : (0 : ℝ) ≤ Γ.Qa := Nat.cast_nonneg _
  have a : Three.ε₂ Γ n ≤ Γ.Qa * 2 ^ 257 / 2 ^ 500 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) q0) (by positivity)
    (pow_le_pow_right₀ one_le_two (by norm_num))
  have b : 2 ^ 20 * (Γ.Qa : ℝ) / 2 ^ 700 ≤ 2 ^ 20 * Γ.Qa / 2 ^ 300 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have c : 0 ≤ 2 ^ 20 * (Γ.Qa : ℝ) / 2 ^ 700 := div_nonneg (by linarith) (pow_nonneg zero_le_two _)
  unfold Three.εcut Three.ε₃
  generalize 2 ^ 20 * (Γ.Qa : ℝ) / 2 ^ 700 = y at b c ⊢
  refine ⟨by linarith, ?_, ?_⟩ <;> split_ifs <;> linarith

theorem toThree : ToThree := by
  intro figs fit smp unf r h Γ atRow hq 𝒜 q n cnt x hx adv
  obtain ⟨w, R⟩ := read figs h hq
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have top := top_le hx R.order.1 R.order.2 R.cost.1 R.room
  have q0 : (0 : ℝ) ≤ Γ.Qa := Nat.cast_nonneg _
  clear hx
  by_cases big : 2 ^ 256 ≤ hashes q n
  · have f0 := front_ge (hashes q n)
    have one := Hop.chance_le_one (Three.game Unopened) 𝒜
    have : (2 : ℝ) ^ 256 ≤ hashes q n := by exact_mod_cast big
    have : 1 ≤ 7 * (hashes q n : ℝ) / 2 ^ 256 := by rw [le_div_iff₀ (by positivity)]; linarith
    have : 0 ≤ (Γ.Qa / 2 ^ 195 + 1 / 2 ^ 218) + 2 ^ (r.lost / 100 : ℝ) * x := by positivity
    linarith
  refine (unf Γ r.choice _ (atRow.1 ▸ fit r (List.mem_append_left _ h)) (smp r h Γ atRow).1 𝒜 q n cnt).trans ?_
  rw [add_assoc]
  refine add_le_add_right ?_ _
  obtain ⟨-, l1, -, m1⟩ := loss_mem h hq
  obtain ⟨s2, s0, s1⟩ := small_terms hq (not_le.1 big).le
  obtain ⟨z0, z1⟩ := R.order
  have core : Three.coreTerm Γ r.choice r.ρ.errors (hashes q n) (Three.keyTerm (Three.front 𝒜)) (Three.targetTerm (Three.front 𝒜)) ≤
      3.81 * Γ.Qa / 2 ^ 197 + exp (0.0041901 + w) * x ^ (1 - 1 / r.α : ℝ) := by
    have a := (R.inner (add_le_add_left adv (Three.ε₃ Γ)) (add_nonneg x0 s0)).trans (mul_le_mul_of_nonneg_left
      (rpow_add_le_add_rpow x0 s0 (by linarith) (by linarith)) (mul_nonneg R.factor.1 (exp_pos _).le))
    have b := (a.trans_eq (mul_add _ _ _)).trans (add_le_add (mul_le_mul_of_nonneg_right R.factor.2.1 (rpow_nonneg x0 _)) (R.loop s0 s1))
    unfold Three.coreTerm
    rw [atRow.1]
    exact (add_le_add s2 b).trans (by linarith)
  obtain ⟨f1, f2⟩ := floor_le Γ.Qa
  exact (outer_le x0 R.cost.1 (by positivity) core l1 m1 (by unfold Three.εA; positivity) f1 f2).trans (add_le_add (by linarith) top)
end Ogive.Ints
