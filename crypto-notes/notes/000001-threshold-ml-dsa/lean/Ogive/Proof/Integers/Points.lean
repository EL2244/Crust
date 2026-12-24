import Ogive.Proof.Integers.Round
import RimeCapped.Proof.BasicsGrid
/-! # The points of a grid on the integers, and the exact weights as densities -/
noncomputable section
namespace Ogive.Ints.Points
open Classical Finset Function Common
open RimeCapped (OnGrid dens normaliser partly roundTo)
open Round
open scoped ENNReal

/-- An injective map carries masses along. -/
theorem map_partly {α β : Type} {f : α → β} (hf : Injective f) {w : α → ℝ≥0∞} {w' : β → ℝ≥0∞} (h : tsum w ≤ 1) (e : ∀ a, w' (f a) = w a)
    (z : ∀ b, b ∉ Set.range f → w' b = 0) : Option.map f <$> partly w = partly w' := by
  have s : tsum w' = tsum w := by
    rw [← hf.tsum_eq (f := w') fun b hb => by_contra fun c => hb (z b c)]; exact tsum_congr e
  refine RimeCapped.ext_some fun b => ?_
  rw [RimeCapped.partly_some (s.trans_le h)]
  by_cases c : b ∈ Set.range f
  · obtain ⟨a, rfl⟩ := c
    rw [RimeCapped.map_some_apply hf, RimeCapped.partly_some h, e]
  · rw [z b c, RimeCapped.map_apply', mean_ind_eq_zero]
    intro o _ ho
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 ho
    exact c ⟨a, rfl⟩
theorem dens_div {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (x : ℝ) :
    dens v x / (2 ^ 64 / (c * √(2 * Real.pi * v))) = c / 2 ^ 64 * Real.exp (-(1 / (2 * v)) * x ^ 2) := by
  have : 0 < √(2 * Real.pi * v) := by positivity
  rw [show -(1 / (2 * v)) * x ^ 2 = -x ^ 2 / (2 * v) by ring]
  unfold RimeCapped.dens; field_simp

/-! ## The window -/
variable {γ : Grid}
/-- Within one turn, at most one gap is longer. -/
theorem point_le (hN : 0 < γ.N) {k k' : ℤ} (h : k' ≤ k + γ.N) : γ.point k' ≤ γ.point k + (k' - k) * γ.D + 1 := by
  have n0 : (0 : ℤ) < γ.N := by exact_mod_cast hN
  have := Int.ediv_le_ediv n0 h
  rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self n0.ne'] at this
  unfold Grid.point; linarith
theorem round_window {A U : ℕ} {k : ℤ} (h : γ.round A U = some k) : γ.below A - (γ.h : ℤ) < k ∧ k ≤ γ.below A + (γ.h : ℤ) := by
  rw [round_passed] at h
  have := passed_le (γ.weights A) (2 * γ.h) U
  split at h; · cases h
  cases h
  unfold nth
  split <;> omega
theorem short (hN : 0 < γ.N) (hD : 0 < γ.D) (hh : γ.h ≤ γ.N) {A : ℕ} (hA : A < γ.N * γ.D + 1) {k : ℤ}
    (h : γ.below A - (γ.h : ℤ) < k ∧ k ≤ γ.below A + (γ.h : ℤ)) : |γ.point k - A| ≤ γ.h * γ.D + 1 := by
  have lo := below_le (A := A) hN
  have hi := le_above hN hD hA
  have d0 : (0 : ℤ) ≤ γ.D := Int.natCast_nonneg _
  have a := point_le hN (show (γ.below A : ℤ) + 1 ≤ k + γ.N by omega)
  have b := point_le hN (show k ≤ γ.below A + γ.N by omega)
  have a' := mul_le_mul_of_nonneg_right (show (γ.below A : ℤ) + 1 - k ≤ γ.h by omega) d0
  have b' := mul_le_mul_of_nonneg_right (show k - γ.below A ≤ (γ.h : ℤ) by omega) d0
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## A grid with N steps of D in a turn -/
variable (h : γ.N * γ.D + 1 = q)
include h
theorem pos : 0 < γ.N ∧ 0 < γ.D := by
  have : γ.N * γ.D ≠ 0 := fun z => by rw [z] at h; cases h
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul this), Nat.pos_of_ne_zero (right_ne_zero_of_mul this)⟩
theorem point_injective : Injective γ.point := by
  obtain ⟨n0, d0⟩ := pos h
  refine StrictMono.injective fun k k' l => ?_
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right l (by exact_mod_cast d0)) (Int.ediv_le_ediv (by exact_mod_cast n0) l.le)
theorem point_turn (k o : ℤ) : γ.point (k + γ.N * o) = γ.point k + o * q := by
  rw [Grid.point, Grid.point, Int.add_mul_ediv_left _ _ (by exact_mod_cast (pos h).1.ne'), ← h]; push_cast; ring
/-- Modulo q, point k is the multiple k mod N of D. -/
theorem val_point (k : ℤ) : ∃ j < γ.N, k % γ.N = j ∧ (γ.point k : Fq).val = j * γ.D := by
  obtain ⟨n0, d0⟩ := pos h
  have nz : (0 : ℤ) < γ.N := by exact_mod_cast n0
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k nz.ne')
  have jN : j < γ.N := by have := Int.emod_lt_of_pos k nz; omega
  have lt : j * γ.D < q := h ▸ (Nat.mul_lt_mul_of_pos_right jN d0).trans (Nat.lt_succ_self _)
  have e : γ.point k = (j * γ.D : ℕ) + k / γ.N * q := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k γ.N, hj]
    rw [point_turn h, Grid.point, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast jN)]; push_cast; ring
  have val : (((γ.point k : Fq).val : ℕ) : ℤ) = γ.point k % q := ZMod.val_intCast _
  conv_rhs at val => rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lt)]
  exact ⟨j, jN, hj, Int.natCast_inj.1 val⟩
theorem onGrid_iff (g : ℤ) : OnGrid γ.D (g : Fq) ↔ ∃ k, γ.point k = g := by
  have top : q - 1 = γ.N * γ.D := by rw [← h]; rfl
  rw [OnGrid, top]
  constructor
  · rintro ⟨⟨j, hj⟩, lt⟩
    have val : (((g : Fq).val : ℕ) : ℤ) = g % q := ZMod.val_intCast g
    have jN : j < γ.N := by rw [hj, mul_comm γ.N] at lt; exact lt_of_mul_lt_mul_left lt (Nat.zero_le _)
    refine ⟨j + γ.N * (g / q), ?_⟩
    rw [point_turn h, Grid.point, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast jN), add_zero, mul_comm (j : ℤ), ← Nat.cast_mul,
      ← hj, val, mul_comm, Int.emod_add_mul_ediv]
  · rintro ⟨k, rfl⟩
    obtain ⟨j, jN, -, e⟩ := val_point h k
    rw [e]
    exact ⟨Dvd.intro_left _ rfl, Nat.mul_lt_mul_of_pos_right jN (pos h).2⟩
/-- The densities at the points sum to the normaliser. -/
theorem tsum_dens {v M : ℝ} (hv : 0 < v) (hM : 0 < M) (a : ℝ) :
    ∑' k, ENNReal.ofReal (dens v (γ.point k - a) / M) = .ofReal (normaliser γ.D v a / M) := by
  rw [ENNReal.ofReal_div_of_pos hM, RimeCapped.ofReal_normaliser hv, div_eq_mul_inv,
    ← (point_injective h).tsum_eq (f := fun g : ℤ => if OnGrid γ.D (g : Fq) then ENNReal.ofReal (dens v (g - a)) else 0), ← ENNReal.tsum_mul_right]
  · exact tsum_congr fun k => by rw [if_pos ((onGrid_iff h _).2 ⟨k, rfl⟩), ENNReal.ofReal_div_of_pos hM, div_eq_mul_inv]
  · intro g hg
    by_contra c
    exact hg (if_neg fun o => c ((onGrid_iff h g).1 o))
/-- Masses on the numbers of points give roundTo. -/
theorem map_roundTo {w : ℤ → ℝ≥0∞} (hw : tsum w ≤ 1) {v M : ℝ} (a : Fq) (e : ∀ k, w k = .ofReal (dens v (γ.point k - a.val) / M)) :
    Option.map (γ.point · - a.val) <$> partly w = roundTo γ.D v M a 0 := by
  have hit (x : ℤ) : OnGrid γ.D (a + x) ↔ ∃ k : ℤ, γ.point k - a.val = x := by
    rw [show a + x = ((a.val + x : ℤ) : Fq) by simp, onGrid_iff h]
    exact exists_congr fun k => sub_eq_iff_eq_add'.symm
  refine map_partly (fun k k' l => point_injective h (sub_left_injective l)) hw (fun k => ?_) fun x hx => ?_
  · rw [if_pos ((hit _).2 ⟨k, rfl⟩), e, sub_zero, Int.cast_sub, Int.cast_natCast]
  · exact if_neg fun c => hx ((hit x).1 c)
end Ogive.Ints.Points
