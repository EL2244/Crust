import Ogive.Proof.Integers.WidthsExp
import Ogive.Proof.Integers.Weights
import Ogive.Proof.Rows.Grids
/-! # The words of Round -/
noncomputable section
namespace Ogive.Ints
open Finset Round
namespace Fx
variable {γ : Grid} {κ : ℝ} {A X : ℕ}

theorem shift_le {x b : ℕ} (r : ℕ) (h : x ≤ 2 ^ r * b) : x >>> r ≤ b := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_of_le_mul h
theorem signed_lt {Z : ℤ} {r s n : ℕ} (h : γ.scale Z.natAbs >>> r ≤ 2 ^ 126) (up : (Exp (γ.scale Z.natAbs >>> r) s n).1 < 2 ^ 128) :
    (γ.signed Z r s n).1 < 2 ^ 128 ∧ (γ.signed Z r s n).2 < 2 ^ 128 ∧ (0 ≤ Z → (γ.signed Z r s n).2 ≤ ONE) := by
  have dn := exp_down h s n
  unfold Grid.signed
  dsimp only
  split_ifs with c
  exacts [⟨dn.trans_lt one_lt, up, fun z => absurd c z.not_gt⟩, ⟨up, dn.trans_lt one_lt, fun _ => dn⟩]

variable (F : Sized γ κ)
include F
theorem scale_le {b : ℕ} (hX : X < 2 ^ 30) (h : κ * X * 2 ^ 127 ≤ b) : γ.scale X ≤ b := by
  exact_mod_cast (scale_near F (by omega)).2.trans h
theorem scale_wide (hX : X ≤ γ.D ^ 2) : γ.ScaleFits X ∧ γ.scale X ≤ 41 * 2 ^ 122 := by
  have l : X < 2 ^ 30 := hX.trans_lt ((Nat.pow_lt_pow_left F.sizes.2.2.2.2.1 two_ne_zero).trans_eq (by norm_num))
  have r : (X : ℝ) ≤ γ.D ^ 2 := by exact_mod_cast hX
  have u := mul_le_mul_of_nonneg_left r (rate_pos F).le
  have v := (square_le F (t := 0) (by simp; positivity)).2.2
  have := scale_le F (b := 41 * 2 ^ 122) l (by push_cast; linarith)
  exact ⟨⟨l, by omega⟩, this⟩
theorem scale_narrow (hX : X ≤ 2 * (γ.h + 1) * γ.D + 3) : γ.ScaleFits X ∧ γ.scale X ≤ 2 ^ 126 := by
  obtain ⟨-, h9, -, -, D15, -⟩ := F.sizes
  have hD : 2 * (γ.h + 1) * γ.D ≤ 20 * 2 ^ 15 := Nat.mul_le_mul (by omega) D15.le
  have l : X < 2 ^ 30 := by omega
  have r : (X : ℝ) ≤ 2 * (γ.h + 1) * γ.D + 3 := by exact_mod_cast hX
  have u := mul_le_mul_of_nonneg_left r (rate_pos F).le
  have v := F.widths.2.2.1
  have := scale_le F (b := 2 ^ 126) l (by push_cast; linarith)
  exact ⟨⟨l, by omega⟩, this⟩
theorem twice : γ.ScaleFits (2 * γ.D) ∧ γ.scale (2 * γ.D) ≤ 2 ^ 126 := scale_narrow F (by nlinarith [Nat.zero_le (γ.h * γ.D)])
theorem lam_le : γ.lam ≤ ONE := exp_down (twice F).2 0 7
theorem gam_le : γ.gam ≤ 2 ^ 125 := by
  have a := (gam_near F).le
  have b : Real.exp (-(2 * κ * γ.D ^ 2)) ≤ 1 / 5 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have w := F.widths.1
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := 2 * κ * γ.D ^ 2) (by linarith)]
  have : (γ.gam : ℝ) ≤ 2 ^ 125 := by
    rw [div_le_iff₀ (by positivity)] at a
    push_cast at a
    linarith
  exact_mod_cast this
theorem c0_le : γ.c0 ≤ 2 ^ 126 := by
  have a := (c0_near F).le
  have b : Real.exp (0 + -(κ * γ.D ^ 2 / 4)) ≤ 32 / 41 := by
    rw [zero_add, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have w := F.widths.1
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := κ * γ.D ^ 2 / 4) (by linarith)]
  have c : (γ.c : ℝ) / 2 ^ 64 ≤ 16 / 25 := by
    have : (25 * γ.c : ℝ) ≤ 16 * 2 ^ 64 := by exact_mod_cast F.sizes.2.2.2.2.2.2
    rw [div_le_iff₀ (by positivity)]; linarith
  have d := mul_le_mul c b (Real.exp_pos _).le (by norm_num)
  have : (γ.c0 : ℝ) ≤ 2 ^ 126 := by
    rw [div_le_iff₀ (by positivity)] at a
    generalize (γ.c : ℝ) / 2 ^ 64 * Real.exp (0 + -(κ * γ.D ^ 2 / 4)) = z at a d
    push_cast at a
    linarith
  exact_mod_cast this
theorem constants_fit (hK : γ.KAP < 2 ^ 128) : γ.ConstantsFit := by
  obtain ⟨a, b⟩ := scale_wide F (X := γ.D ^ 2) le_rfl
  have c := F.sizes.2.2.2.2.2.2
  have x4 := shift_le (b := 2 ^ 126) 4 (b.trans (by decide))
  have x6 := shift_le (b := 2 ^ 126) 6 (b.trans (by decide))
  exact ⟨hK, a, (twice F).1, exp_fits_down x4 5 7, exp_fits_down (twice F).2 0 7, exp_fits_down x6 4 7,
    fits_one ((gam_le F).trans (by decide)) (lam_le F), fits_one (by simp only [ONE]; omega) (exp_down x6 4 7)⟩
theorem weights_lt (S : Spare γ κ) (hA : A < γ.N * γ.D + 1) : (γ.weights A).sum < 2 ^ 112 := by
  obtain ⟨len, W⟩ := weights γ κ F A hA
  have a : ∑ i ∈ range (2 * γ.h), weight γ κ A (nth γ A i) ≤ 1 - 1 / 2 ^ 21 := by
    rw [← sum_image (f := weight γ κ A) fun i _ j _ e => nth_inj γ A e, ← ENNReal.ofReal_le_ofReal_iff (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun k _ => weight_nonneg k]
    exact (ENNReal.sum_le_tsum _).trans (S A)
  have b := sum_le_sum fun i (hi : i ∈ range (2 * γ.h)) => (W i (mem_range.1 hi)).2
  rw [← sum_mul, ← sum_div, div_le_iff₀ (by positivity), ← Nat.cast_sum, ← take_sum_eq, ← len, List.take_length, len] at b
  have c : ((γ.weights A).sum : ℝ) < 2 ^ 112 := b.trans_lt (by nlinarith)
  exact_mod_cast c

theorem round_fits (S : Spare γ κ) (hA : A < γ.N * γ.D + 1) : γ.RoundFits A := by
  obtain ⟨hs, k0N, sD⟩ := cell F hA
  set k0 := γ.below A with hk0
  set s := A - k0 * γ.D with hs'
  set t : ℤ := 2 * s - γ.D with ht
  set cu := min (γ.N - 1 - k0) γ.h with hcu
  set cd := min (k0 + 1) γ.h with hcd
  set Y : ℤ := if cu < γ.h then γ.D - s + cu * γ.D else s + cd * γ.D with hY
  have tn : t.natAbs ≤ γ.D := by omega
  have cdD : (cd : ℤ) * γ.D ≤ γ.h * γ.D := by gcongr; exact min_le_right _ _
  have cuD : (cu : ℤ) * γ.D ≤ γ.h * γ.D := by gcongr; exact min_le_right _ _
  have cd0 : (0 : ℤ) ≤ cd * γ.D := by positivity
  have cu0 : (0 : ℤ) ≤ cu * γ.D := by positivity
  have Y0 : 0 ≤ Y := by rw [hY]; split_ifs <;> omega
  have Y1 : Y ≤ γ.h * γ.D + γ.D := by rw [hY]; split_ifs <;> omega
  obtain ⟨a1, b1⟩ := scale_wide F (X := (γ.D * t).natAbs) (by rw [Int.natAbs_mul, Int.natAbs_natCast, sq]; exact Nat.mul_le_mul_left _ tn)
  obtain ⟨a2, b2⟩ := scale_wide F (X := t.natAbs ^ 2) (Nat.pow_le_pow_left tn 2)
  obtain ⟨a3, b3⟩ := scale_narrow F (X := (2 * Y + 1).natAbs) (by zify; rw [abs_of_nonneg (by omega)]; linarith)
  have x5 := shift_le (b := 41 * 2 ^ 117) 5 (b1.trans (by decide))
  have x6 := shift_le (b := 2 ^ 126) 6 (b2.trans (by decide))
  obtain ⟨e1, u1⟩ := exp_fits_four x5 5
  obtain ⟨e3, u3⟩ := exp_fits_plain b3 3
  obtain ⟨p, m, -⟩ := signed_lt (x5.trans (by decide)) u1
  obtain ⟨Tp, -, Tm⟩ := signed_lt (r := 0) b3 u3
  replace Tm := Tm (by omega)
  have e := exp_down x6 4 4
  have g := gam_le F
  have g1 : γ.gam ≤ ONE := g.trans (by decide)
  have l := lam_le F
  have w := (mul_le_left e).trans (c0_le F)
  have half {a b : ℕ} (ha : a ≤ 2 ^ 126) (hb : b < 2 ^ 128) : mul a b ≤ ONE := (mul_mono ha hb.le).trans (by decide)
  have quarter {a b : ℕ} (ha : a ≤ 2 ^ 125) (hb : b < 2 ^ 128) : mul a b ≤ 2 ^ 126 := (mul_mono ha hb.le).trans (by decide)
  have one {a : ℕ} (ha : a ≤ 2 ^ 126) : a ≤ ONE := ha.trans (by decide)
  have gl := (mul_le_left l).trans g
  have side {x cx : ℕ} (hx : x < 2 ^ 128) :=
    side_fits (cx := cx) Tm (mul_le_one g1 Tm) (one (quarter gl Tp)) (half w hx) (half (quarter g hx) hx) g1 l
  refine ⟨(Nat.le_add_right _ s).trans_eq hs.symm, k0N, Y0, ?_, e1, exp_fits_down x6 4 4, e3, ?_, side m, side p, weights_lt F S hA⟩
  · simp only [List.forall_mem_cons]
    exact ⟨a1, a2, a3, nofun⟩
  · simp only [List.forall_mem_cons]
    exact ⟨fits_one (one (c0_le F)) e, fits_left (one w) m, fits_left (one w) p, fits_left g1 m, fits_left (one (quarter g m)) m,
      fits_left g1 p, fits_left (one (quarter g p)) p, fits_one g1 Tm, fits_left (gl.trans (by decide)) Tp, nofun⟩
end Fx
open Fx OnGrids

theorem scales : ∀ ρ ∈ rows, ρ.L = 0 ∨ ρ.grid.KAP < 2 ^ 128 := by decide +kernel
theorem widths : Widths := fun ρ h hL => ⟨constants_fit (sized h hL) ((scales ρ h).resolve_left hL),
  fun _ hA => round_fits (sized h hL) (spare h hL) (hA.trans_eq (turn h hL).symm)⟩
end Ogive.Ints
