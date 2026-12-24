import RimeCapped.Levers.Earned.Proof.Rows.Plan
/-! # The clipped mass and Λ/a at the two rows -/
namespace RimeCapped.Levers.Earned.Rows
open Real Finset RimeCapped.Num RimeCapped.Rows

def rate (r : Ints) (z : ℕ) : ℚ := r.picked.rates.getD z 0
/-- The weight of ψ at level z after summation by parts. -/
def drop (r : Ints) : ℕ → ℚ
  | 0 => 1 - rate r 0
  | z + 1 => rate r z - rate r (z + 1)
/-- The check of a row. -/
def costsOk (r : Ints) : Bool :=
  fix (r.lm / 2 ^ 16) fun l => fix (up (expUp l)) fun hi => fix (down (expDown l)) fun lo =>
  decide (0 ≤ l ∧ l ≤ 1 ∧ 1 < lo ∧ 0 < r.picked.a ∧ r.picked.a ≤ 2 ^ 60 ∧ 0 < r.picked.R ∧ rate r 40 = 0 ∧ 0 ≤ r.shown.factor) &&
  Setting.walk ⟨l, lo, hi, r.picked.a, r.picked.R, r.picked.Γ0⟩ (fun z => r.square z / 2 ^ 24) (drop r) (fun S => decide (0 ≤ S ∧
    ((2 ^ 44 / r.D : ℕ) * r.picked.Γ0 + r.ng / r.nk * (1 + 1 / 2 ^ 72) * ((2 ^ 44 : ℕ) * 4 / r.picked.R) * S) / r.picked.a + 1 / 2 ^ 100 ≤
      r.shown.factor * lnTwoDown - 1 / 2 ^ 13)) 41 0
theorem costsOk_rows : ∀ r ∈ rows, costsOk r = true := by decide +kernel

theorem eps_small (r : Ints) (n f : ℝ) : 0 ≤ (r.choice n f).ε ∧ (r.choice n f).ε ≤ 1 / 2 ^ 250 :=
  ⟨(one_div_pos.2 (pow_pos two_pos 1500)).le,
    one_div_le_one_div_of_le (pow_pos two_pos 250) (pow_le_pow_right₀ one_le_two (show 250 ≤ 1500 by norm_num))⟩
attribute [local irreducible] up down expUp expDown Setting.walk in
theorem costs_of (ho : Offers) : Costs := by
  intro r hr t n f
  have h := costsOk_rows r hr
  obtain ⟨g0, k0, -⟩ := counts_pos r hr
  simp only [costsOk, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨l0, l1, lo, a0, a1, R0, top, f0⟩, h⟩ := h
  have big : (1 : ℚ) < 2 ^ 64 := by norm_num
  have F : Setting.Fits ⟨r.lm / 2 ^ 16, down (expDown (r.lm / 2 ^ 16)), up (expUp (r.lm / 2 ^ 16)), r.picked.a, r.picked.R, r.picked.Γ0⟩
      (r.choice n f) :=
    ⟨rfl, (Rat.cast_natCast _).symm, (Rat.cast_natCast _).symm, rfl, rfl, eps_small r n f, en_le (eps_small r n f) (narrow r n f),
      ⟨lo, ((Rat.cast_le (K := ℝ)).2 (down_le _)).trans (expDown_le (by linarith))⟩, real_le_up (exp_le_expUp (by linarith)),
      Nat.cast_nonneg _, show ((r.picked.a : ℕ) : ℚ) ≤ 2 ^ 60 by exact_mod_cast a1, Nat.cast_nonneg _⟩
  obtain ⟨⟨S, hS, le⟩, clip⟩ := walk_sound tails F 41 0 h
  have eM : (((r.lm : ℚ) / 2 ^ 16 : ℚ) : ℝ) = r.lm / 2 ^ 16 := by push_cast; rfl
  have eL (z : ℕ) : (((r.square z : ℚ) / 2 ^ 24 : ℚ) : ℝ) = r.square z / 2 ^ 24 := by push_cast; rfl
  simp only [eM, eL] at le clip
  refine ⟨clip 40 (by norm_num), ?_⟩
  obtain ⟨S0, hS⟩ := of_decide_eq_true hS
  have k := by_parts (fun z => (r.choice n f).psi (r.row t).M ((r.row t).level z)) (r.choice n f).p (fun z => drop r z)
    (by simp only [drop, rate, Ints.choice]; push_cast; rfl) (fun z => by simp only [drop, rate, Ints.choice]; push_cast; rfl) 40
  have p40 : (r.choice n f).p 40 = 0 := by show ((rate r 40 : ℚ) : ℝ) = 0; rw [top, Rat.cast_zero]
  rw [p40, zero_mul, add_zero] at k
  rw [Rat.cast_zero, zero_add] at le
  refine (Levers.Rows.loss_le (S := S) (show (0 : ℝ) < (r.picked.a : ℕ) by exact_mod_cast a0) (show (0 : ℝ) < (r.picked.R : ℕ) by exact_mod_cast R0)
    (show ((2 ^ 44 : ℕ) : ℝ) ≤ _ by norm_num) (ho r hr t) (by exact_mod_cast S0) (e1_le (eps_small r n f)) (k.trans_le le)).trans ?_
  have c := (Rat.cast_le (K := ℝ)).2 hS
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at c
  push_cast at c
  have := mul_le_mul_of_nonneg_left lnTwoDown_le (show (0 : ℝ) ≤ r.shown.factor by exact_mod_cast f0)
  rw [show ((r.row t).g : ℕ) = r.ng from PNat.toPNat'_coe g0, show ((r.row t).k : ℕ) = r.nk from PNat.toPNat'_coe k0]
  exact le_trans c (by linarith)
end RimeCapped.Levers.Earned.Rows
