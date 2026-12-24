import Refine.RimeEarned.Proof.Round.Side
/-! # Grids, and Round on a grid whose values stay in range -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar rime_earned rime_earned.capped RimeCapped Fips204 Finset ControlFlow
set_option linter.unusedSectionVars false

/-- Bounds on the two values of Signed at its two uses. -/
def Grid.P (Γ : Grid) : ℕ := (exp (Γ.scale (Γ.D * (Γ.D + 2 * Γ.e)) >>> 5) 4 5).1
def Grid.Z (Γ : Grid) : ℕ := Γ.e * (2 * (Γ.h + 1) * Γ.D + 3 * Γ.e)
def Grid.T (Γ : Grid) : ℕ := (exp (Γ.scale Γ.Z >>> 0) 0 3).1
/-- At the ends of their ranges the working values lie below 2^128, and the ratios at most at 1. -/
def Grid.Ok (Γ : Grid) : Prop :=
  (1 ≤ Γ.N ∧ Γ.N ≤ 2 ^ 12 ∧ 1 ≤ Γ.e ∧ Γ.e ≤ Γ.D ∧ Γ.e < 2 ^ 16 ∧ Γ.D < 2 ^ 30 ∧ Γ.h ≤ 14 ∧ Γ.c < 2 ^ 64 ∧ Γ.KAP < 2 ^ 128 ∧ Γ.sh ≤ 64) ∧
  (Γ.N * Γ.D + Γ.e) * Γ.D < 2 ^ 70 ∧ Γ.scale ((Γ.D + 2 * Γ.e) ^ 2) < 2 ^ 128 ∧ Γ.scale Γ.Z ≤ 2 ^ 126 ∧ Γ.P < 2 ^ 128 ∧
  mul (mul Γ.c0 Γ.P) Γ.T < 2 ^ 128 ∧ mul Γ.gam Γ.P < 2 ^ 128 ∧ mul (mul (mul Γ.gam Γ.P) Γ.P) Γ.T ≤ ONE ∧ mul Γ.gam Γ.T ≤ ONE
instance (Γ : Grid) : Decidable Γ.Ok := by unfold Grid.Ok; infer_instance
/-- The coarse grid of r stays in range and covers the numbers below q. -/
def Fx.Covers (r : RimeCapped.Row) : Prop := Grid.Ok r.coarse ∧ 16 * r.L * r.dA + 1 = q ∧ r.bA < 2 ^ 15 ∧ r.L ∈ [16, 22, 24, 31, 32] ∧ r.hA ≤ 9
instance (r : RimeCapped.Row) : Decidable (Fx.Covers r) := by unfold Fx.Covers; infer_instance
theorem grids_ok : ∀ ρ ∈ rows, Fx.Covers ρ.toRow ∧ Fx.Covers ρ.wide ∧ Grid.Ok ρ.fine ∧
    ρ.fine.N * ρ.fine.D + ρ.fine.e = ρ.bB * q ∧ 2 ^ 13 < ρ.bB - ρ.bA := by decide +kernel
structure IsGrid (y : round.Grid) (Γ : Grid) : Prop where
  (points : y.points.val = Γ.N) (step : y.step.val = Γ.D) (unit : y.unit.val = Γ.e) (side : y.side.val = Γ.h) (kap : y.kap.val = Γ.KAP)
  (shift : y.shift.val = Γ.sh) (inverse : y.inverse.val = 2 ^ 70 / Γ.D + 1) (gam : y.gam.val = Γ.gam) (lam : y.lam.val = Γ.lam)
  (both : y.gam_lam.val = mul Γ.gam Γ.lam) (c0 : y.c0.val = Γ.c0)
namespace Fx
theorem shift_small {x k : ℕ} (h : x < 2 ^ 128) (hk : 2 ≤ k) : x >>> k ≤ 2 ^ 126 := by
  have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_div_left this (by norm_num)).trans (by omega)
theorem constants {Γ : Grid} (h : Γ.Ok) : Γ.scale (Γ.D ^ 2) < 2 ^ 128 ∧ Γ.scale (2 * Γ.e * Γ.D) ≤ 2 ^ 126 ∧ Γ.gam ≤ ONE ∧ Γ.lam ≤ ONE ∧
    ONE ≤ Γ.T := by
  obtain ⟨-, -, h1, h2, -⟩ := h
  have a := (scale_mono Γ (Nat.pow_le_pow_left (Nat.le_add_right Γ.D (2 * Γ.e)) 2)).trans_lt h1
  have b : Γ.scale (2 * Γ.e * Γ.D) ≤ 2 ^ 126 := (scale_mono Γ (by unfold Grid.Z; nlinarith [Nat.zero_le (Γ.e * Γ.h * Γ.D)])).trans h2
  exact ⟨a, b, exp_down_le (shift_small a (by norm_num)) _ _, exp_down_le b _ _, exp_up_ge h2 _ _⟩
theorem new_spec {Γ : Grid} (h : Γ.Ok) (points step unit : U64) (side : Usize) (c : U64) (kap : U128) (shift : U32)
    (e : Γ = ⟨points.val, step.val, unit.val, side.val, c.val, kap.val, shift.val⟩) :
    round.Grid.new points step unit side c kap shift ⦃ (IsGrid · Γ) ⦄ := by
  obtain ⟨k1, k2, k3, k4, -⟩ := constants h
  obtain ⟨⟨-, -, s1, s2, s3, s4, s5, s6, -, s7⟩, -⟩ := h
  have eD : step.val = Γ.D := by rw [e]
  have ee : unit.val = Γ.e := by rw [e]
  have eK : kap.val = Γ.KAP := by rw [e]
  have es : shift.val = Γ.sh := by rw [e]
  have ec : c.val = Γ.c := by rw [e]
  have mx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have sq : step.val * step.val ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
  have o := one_lt
  unfold round.Grid.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl _ _ 70 rfl (by omega)) fun i hi => ?_
  replace hi : i.val = 2 ^ 70 := hi
  refine spec_bind (U128.div_spec _ (by rw [up]; omega)) fun i2 h2 => ?_
  rw [up, hi, eD] at h2
  have := Nat.div_le_self (2 ^ 70) Γ.D
  refine spec_bind (U128.add_spec (by simp [U128.max, U128.numBits]; omega)) fun inv hinv => ?_
  refine spec_bind (U64.mul_spec (by omega)) fun i3 h3 => ?_
  rw [eD, ← pow_two] at h3
  refine spec_bind (scale_spec _ Γ eK es s7 _ (h3 ▸ k1)) fun i4 h4 => ?_
  refine spec_bind (shr _ _ 4 rfl (by omega)) fun i5 h5 => ?_
  rw [h4, h3, ← Nat.shiftRight_eq_div_pow] at h5
  refine spec_bind (exp_down_spec _ _ _ (h5 ▸ shift_small k1 (by norm_num)) (by simp)) fun i6 h6 => ?_
  replace h6 : i6.val = Γ.gam := by rw [h6, h5]; rfl
  refine spec_bind (U64.mul_spec (by simp; omega)) fun i7 h7 => ?_
  replace h7 : i7.val = 2 * Γ.e := by rw [h7, ee]; rfl
  have : i7.val * step.val ≤ 2 ^ 17 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (U64.mul_spec (by omega)) fun i8 h8 => ?_
  rw [h7, eD] at h8
  refine spec_bind (scale_spec _ Γ eK es s7 _ (by rw [h8]; omega)) fun i9 h9 => ?_
  rw [h8] at h9
  refine spec_bind (exp_down_spec _ _ _ (h9 ▸ k2) (by simp)) fun i10 h10 => ?_
  replace h10 : i10.val = Γ.lam := by rw [h10, h9]; rfl
  refine spec_bind (fixed_mul_spec _ _ ((mul_le_left (h10 ▸ k4)).trans_lt (lt128 _))) fun i11 h11 => ?_
  refine spec_bind (shl _ _ 63 rfl (by omega)) fun i13 h13 => ?_
  rw [up, ec, Nat.mod_eq_of_lt (by omega)] at h13
  refine spec_bind (U64.mul_spec (by omega)) fun i14 h14 => ?_
  rw [eD, ← pow_two] at h14
  refine spec_bind (scale_spec _ Γ eK es s7 _ (h14 ▸ k1)) fun i15 h15 => ?_
  refine spec_bind (shr _ _ 6 rfl (by omega)) fun i16 h16 => ?_
  rw [h15, h14, ← Nat.shiftRight_eq_div_pow] at h16
  have b16 : i16.val ≤ 2 ^ 126 := h16 ▸ shift_small k1 (by norm_num)
  refine spec_bind (exp_down_spec _ _ _ b16 (by simp)) fun i17 h17 => ?_
  refine spec_bind (fixed_mul_spec _ _ ((mul_le_left (h17 ▸ exp_down_le b16 _ _)).trans_lt (lt128 _))) fun i18 h18 => (spec_ok _).2 ?_
  exact ⟨by rw [e], eD, ee, by rw [e]; exact usize_cast_u64 _, eK, es, by rw [← h2]; exact hinv, h6, h10, by rw [← h6, ← h10]; exact h11,
    by rw [h18, h13, h17, h16]; rfl⟩
end Fx
end Refine.RimeEarned
