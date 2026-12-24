import Refine.Ogive.Proof.Nonce.Side
import Refine.Mldsa.Proof.Basic
/-! # The grid of a row, whose values stay in range -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive Finset ControlFlow
set_option linter.unusedSectionVars false

/-- Bounds on the first value of Exp at its two uses. -/
def Row.top (Γ : Row) : ℕ := (exp (Γ.scale (Γ.D * (Γ.D + 2)) >>> 5) 4 5).1
def Row.far (Γ : Row) : ℕ := 2 * (Γ.side + 1) * Γ.D + 3
def Row.gap (Γ : Row) : ℕ := (exp (Γ.scale Γ.far) 0 3).1
/-- At the ends of their ranges the working values lie below 2^128, and the ratios at most at 1. -/
def Row.Ok (Γ : Row) : Prop :=
  (1 ≤ Γ.m ∧ Γ.m ≤ 2 ^ 12 ∧ 1 ≤ Γ.D ∧ Γ.D ≤ 2 ^ 15 ∧ Γ.side ≤ 13 ∧ Γ.c < 2 ^ 64 ∧ Γ.m * Γ.D + 1 = 8380417) ∧
  Γ.scale ((Γ.D + 2) ^ 2) < 2 ^ 128 ∧ Γ.scale Γ.far ≤ 2 ^ 126 ∧ Γ.top < 2 ^ 128 ∧
  mul (mul Γ.c0 Γ.top) Γ.gap < 2 ^ 128 ∧ mul Γ.gam Γ.top < 2 ^ 128 ∧ mul (mul (mul Γ.gam Γ.top) Γ.top) Γ.gap ≤ ONE ∧
  mul Γ.gam Γ.gap ≤ ONE
instance (Γ : Row) : Decidable Γ.Ok := by unfold Row.Ok; infer_instance
/-- What Grid::new asks of a row. -/
def Row.Made (Γ : Row) : Prop := Γ.L ≤ 32 ∧ 2 ^ 26 < Γ.V ∧ Γ.V < 2 ^ 28 ∧ 1 ≤ Γ.side ∧ 144 * Γ.V ≤ Γ.side * Γ.side * Γ.D * Γ.D ∧
  (∀ h < Γ.side, h * h * Γ.D * Γ.D < 144 * Γ.V) ∧
  (Γ.V = 133300000 ∨ Γ.V = 126800000 ∨ Γ.V = 222800000 ∨ Γ.V = 210000000)
instance (Γ : Row) : Decidable Γ.Made := by unfold Row.Made; infer_instance
theorem grids_ok : ∀ ρ ∈ rows, ρ.L ≠ 0 → ρ.Ok ∧ ρ.Made := by decide +kernel
structure IsGrid (y : round.Grid) (Γ : Row) : Prop where
  (points : y.points.val = Γ.m) (step : y.step.val = Γ.D) (side : y.side.val = Γ.side) (kap : y.kap.val = 2 ^ 155 / (2 * Γ.V))
  (inverse : y.inverse.val = 2 ^ 70 / Γ.D + 1) (gam : y.gam.val = Γ.gam) (lam : y.lam.val = Γ.lam)
  (both : y.gam_lam.val = mul Γ.gam Γ.lam) (c0 : y.c0.val = Γ.c0)
namespace Fx
theorem shift_small {x k : ℕ} (h : x < 2 ^ 128) (hk : 2 ≤ k) : x >>> k ≤ 2 ^ 126 := by
  have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_div_left this (by norm_num)).trans (by omega)
theorem constants {Γ : Row} (h : Γ.Ok) : Γ.scale (Γ.D ^ 2) < 2 ^ 128 ∧ Γ.scale (2 * Γ.D) ≤ 2 ^ 126 ∧ Γ.gam ≤ ONE ∧ Γ.lam ≤ ONE ∧
    ONE ≤ Γ.gap := by
  obtain ⟨-, h1, h2, -⟩ := h
  have a := (scale_mono Γ (Nat.pow_le_pow_left (Nat.le_add_right Γ.D 2) 2)).trans_lt h1
  have b : Γ.scale (2 * Γ.D) ≤ 2 ^ 126 := (scale_mono Γ (by unfold Row.far; nlinarith [Nat.zero_le (Γ.side * Γ.D)])).trans h2
  exact ⟨a, b, exp_down_le (shift_small a (by norm_num)) _ _, exp_down_le b _ _, exp_up_ge h2 _ _⟩
theorem reach_spec (step v : U64) {H : ℕ} (hs : step.val ≤ 2 ^ 15) (hv : v.val < 2 ^ 28) (h1 : 1 ≤ H) (h13 : H ≤ 13)
    (hi : 144 * v.val ≤ H * H * step.val * step.val) (lo : ∀ h < H, h * h * step.val * step.val < 144 * v.val) :
    round.reach step v ⦃ r => r.val = H ⦄ := by
  have mx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  unfold round.reach round.reach_loop
  refine loop.spec_decr_nat (fun x => H - x.val) (fun x => x.val ≤ H) _ _ _ ?_ h1
  intro h hh
  have a : h.val * h.val ≤ 13 * 13 := Nat.mul_le_mul (by omega) (by omega)
  have b : h.val * h.val * step.val ≤ 13 * 13 * 2 ^ 15 := Nat.mul_le_mul a hs
  have c : h.val * h.val * step.val * step.val ≤ 13 * 13 * 2 ^ 15 * 2 ^ 15 := Nat.mul_le_mul b hs
  unfold round.reach_loop.body
  refine spec_bind (U64.mul_spec (by omega)) fun i e0 => ?_
  refine spec_bind (U64.mul_spec (by rw [e0]; omega)) fun i1 e1 => ?_
  refine spec_bind (U64.mul_spec (by rw [e1, e0]; omega)) fun i2 e2 => ?_
  refine spec_bind (U64.mul_spec (by simp; omega)) fun i3 e3 => ?_
  rw [e1, e0] at e2
  replace e3 : i3.val = 144 * v.val := e3
  split
  · next k =>
    have k : i2.val < i3.val := k
    have : h.val ≠ H := fun e => by rw [e] at e2; omega
    refine spec_bind (U64.add_spec (by simp; omega)) fun h1 e4 => (spec_ok _).2 ?_
    replace e4 : h1.val = h.val + 1 := e4
    exact ⟨by omega, by omega⟩
  · next k =>
    have k : ¬ i2.val < i3.val := k
    refine (spec_ok _).2 ?_
    by_contra n
    have := lo h.val (lt_of_le_of_ne hh n)
    omega
theorem height_spec (v : U64) {Γ : Row} (e : v.val = Γ.V)
    (h : Γ.V = 133300000 ∨ Γ.V = 126800000 ∨ Γ.V = 222800000 ∨ Γ.V = 210000000) : round.height v ⦃ c => c.val = Γ.c ⦄ := by
  have t : ∀ a < 4, ((round.HEIGHT.val[a]!).val[0]!).val = [133300000, 126800000, 222800000, 210000000][a]! ∧
      ((round.HEIGHT.val[a]!).val[1]!).val =
        [10431884462742158593, 10695208508771563893, 11728001769879543431, 11079237579241571114][a]! := by
    unfold round.HEIGHT; decide +kernel
  unfold round.height round.height_loop
  simp only [lift, bind_tc_ok]
  refine index_loop _ (fun k (c : U64) => (∃ a < k, [133300000, 126800000, 222800000, 210000000][a]! = Γ.V) → c.val = Γ.c) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' c hi nx hc
    have hi : i.val < 4 := by simpa using hi
    obtain ⟨t1, t2⟩ := t _ hi
    simp only [round.height_loop.body, nx, bind_tc_ok]
    refine spec_bind (Mldsa.read_spec _ i hi) fun a ha => spec_bind (Mldsa.read_spec _ 0#usize (by simp)) fun u hu => ?_
    have hu : u.val = [133300000, 126800000, 222800000, 210000000][i.val]! := by rw [hu, ha]; exact t1
    split
    · next k =>
      refine spec_bind (Mldsa.read_spec _ i hi) fun a' ha' => spec_bind (Mldsa.read_spec _ 1#usize (by simp)) fun w hw => ?_
      refine (spec_ok _).2 ⟨_, rfl, fun _ => ?_⟩
      have hw := (show w.val = _ by rw [hw, ha']; rfl).trans t2
      rw [k, e] at hu
      rw [hw, Row.c, hu]
      clear * - hi
      generalize i.val = j at hi
      interval_cases j <;> rfl
    · next k =>
      refine (spec_ok _).2 ⟨_, rfl, fun ⟨b, hb, eb⟩ => hc ⟨b, ?_, eb⟩⟩
      refine lt_of_le_of_ne (by omega) fun n => k (UScalar.eq_of_val_eq ?_)
      rw [hu, e, ← eb, n]
  · intro it it' c nx hc
    simp only [round.height_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hc ?_⟩
    have l : (Slice.len (Array.to_slice round.HEIGHT)).val = 4 := by simp
    rw [l]
    rcases h with h | h | h | h
    exacts [⟨0, by omega, h.symm⟩, ⟨1, by omega, h.symm⟩, ⟨2, by omega, h.symm⟩, ⟨3, by omega, h.symm⟩]
theorem grid_new_spec {x : params.Row} {Γ : Row} (hr : IsRow x Γ) (hL : Γ.L ≠ 0) : round.Grid.new x ⦃ (IsGrid · Γ) ⦄ := by
  obtain ⟨h, m1, m2, m3, m4, m5, m6, m7⟩ := grids_ok Γ hr.1 hL
  obtain ⟨k1, k2, k3, k4, -⟩ := constants h
  obtain ⟨⟨-, -, s1, s4, s5, s6, -⟩, -⟩ := h
  have eL : x.grid.val = Γ.L := (congrArg Row.L hr.2.2.2).symm
  have eV : x.v.val = Γ.V := (congrArg Row.V hr.2.2.2).symm
  have mx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have o := one_lt
  have eC : params.CELL.val = 523776 := by unfold params.CELL; rfl
  unfold round.Grid.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (U64.mul_spec (by rw [core.convert.num.FromU64U32.from_val_eq]; simp; omega)) fun points hp => ?_
  replace hp : points.val = Γ.m := by rw [hp, core.convert.num.FromU64U32.from_val_eq, eL, Row.m, if_neg hL]; rfl
  refine spec_bind (U32.div_spec _ (by omega)) fun i1 h1 => ?_
  have eD : (core.convert.num.FromU64U32.from i1).val = Γ.D := by rw [core.convert.num.FromU64U32.from_val_eq, h1, eC, eL]; rfl
  generalize core.convert.num.FromU64U32.from i1 = step at eD ⊢
  have sq : step.val * step.val ≤ 2 ^ 15 * 2 ^ 15 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (reach_spec step x.v (H := Γ.side) (by omega) (by omega) m4 s5 (by rw [eD, eV]; exact m5) (by rw [eD, eV]; exact m6))
    fun side hside => ?_
  refine spec_bind (U64.mul_spec (by simp; omega)) fun i2 h2 => ?_
  replace h2 : i2.val = 2 * Γ.V := by rw [h2, eV]; rfl
  refine spec_bind (power_over_spec _ (by omega)) fun kap eK => ?_
  rw [h2] at eK
  refine spec_bind (shl _ _ 70 rfl (by omega)) fun i hi => ?_
  replace hi : i.val = 2 ^ 70 := hi
  refine spec_bind (U128.div_spec _ (by rw [up]; omega)) fun i2 h2 => ?_
  rw [up, hi, eD] at h2
  have := Nat.div_le_self (2 ^ 70) Γ.D
  refine spec_bind (U128.add_spec (by simp [U128.max, U128.numBits]; omega)) fun inv hinv => ?_
  refine spec_bind (U64.mul_spec (by omega)) fun i3 h3 => ?_
  rw [eD, ← pow_two] at h3
  refine spec_bind (scale_spec _ Γ eK _ (h3 ▸ k1)) fun i4 h4 => ?_
  refine spec_bind (shr _ _ 4 rfl (by omega)) fun i5 h5 => ?_
  rw [h4, h3, ← Nat.shiftRight_eq_div_pow] at h5
  refine spec_bind (exp_down_spec _ _ _ (h5 ▸ shift_small k1 (by norm_num)) (by simp)) fun i6 h6 => ?_
  replace h6 : i6.val = Γ.gam := by rw [h6, h5]; rfl
  refine spec_bind (U64.mul_spec (by simp; omega)) fun i8 h8 => ?_
  replace h8 : i8.val = 2 * Γ.D := by rw [h8, eD]; rfl
  refine spec_bind (scale_spec _ Γ eK _ (by rw [h8]; omega)) fun i9 h9 => ?_
  rw [h8] at h9
  refine spec_bind (exp_down_spec _ _ _ (h9 ▸ k2) (by simp)) fun i10 h10 => ?_
  replace h10 : i10.val = Γ.lam := by rw [h10, h9]; rfl
  refine spec_bind (fixed_mul_spec _ _ ((mul_le_left (h10 ▸ k4)).trans_lt (lt128 _))) fun i11 h11 => ?_
  refine spec_bind (height_spec _ eV m7) fun c ec => ?_
  refine spec_bind (shl _ _ 63 rfl (by omega)) fun i13 h13 => ?_
  rw [up, ec, Nat.mod_eq_of_lt (by omega)] at h13
  refine spec_bind (U64.mul_spec (by omega)) fun i14 h14 => ?_
  rw [eD, ← pow_two] at h14
  refine spec_bind (scale_spec _ Γ eK _ (h14 ▸ k1)) fun i15 h15 => ?_
  refine spec_bind (shr _ _ 6 rfl (by omega)) fun i16 h16 => ?_
  rw [h15, h14, ← Nat.shiftRight_eq_div_pow] at h16
  have b16 : i16.val ≤ 2 ^ 126 := h16 ▸ shift_small k1 (by norm_num)
  refine spec_bind (exp_down_spec _ _ _ b16 (by simp)) fun i17 h17 => ?_
  refine spec_bind (fixed_mul_spec _ _ ((mul_le_left (h17 ▸ exp_down_le b16 _ _)).trans_lt (lt128 _))) fun i18 h18 => (spec_ok _).2 ?_
  exact ⟨hp, eD, hside, eK, by rw [← h2]; exact hinv, h6, h10, by rw [← h6, ← h10]; exact h11, by rw [h18, h13, h17, h16]; rfl⟩
end Fx
end Refine.Ogive
