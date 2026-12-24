import UniformFunctionStatements
import Mathlib.FieldTheory.Finite.GaloisField
/-! An instance of the bounds for layers: one layer of two parallel queries on a superposition of addresses. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
namespace DeepToy
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [AddGroup Y]
theorem par_mat (q : ℕ) (a : ℕ → Z → X) (H : X → Y) (t : ℕ) : (par (Y := Y) q a).mat H t
    = pm fun w : Z × (Fin q → Y) => (w.1, fun l : Fin q => if l.1 < t then H (a l w.1) + w.2 l else w.2 l) := by
  induction t with
  | zero => simp [Stage.mat, par]
  | succ t ih =>
    rw [Stage.mat, ih]
    simp only [par]
    rw [qm_pm (fun w : Z × (Fin q → Y) => a t w.1)
      (σ := fun y w => (w.1, fun l => if l.1 = t then y + w.2 l else w.2 l)) fun _ _ => rfl, pm_mul, pm_mul]
    refine congrArg pm (funext fun w => Prod.ext rfl (funext fun l => ?_))
    rcases lt_trichotomy l.1 t with c | c | c
    · simp [c, c.ne, Nat.lt_succ_of_lt c]
    · simp [c]
    · simp [c.ne', c.not_gt, Nat.lt_succ_iff, c.not_ge]
/-- Digests of 128 bits; an answer has one more bit. -/
abbrev Dg := GaloisField 2 128
instance : Fintype Dg := Fintype.ofFinite _
theorem cardDg : Fintype.card Dg = 2 ^ 128 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
abbrev An := Dg × ZMod 2
abbrev Wk := Bool × (Fin 2 → An)
/-- Query j of a layer asks the address (j = 0, z). -/
def ad (j : ℕ) (z : Bool) : Bool × Bool := (decide (j = 0), z)
theorem lay : (par (Y := An) 2 ad).Lay ∧ (par (Y := An) 2 ad).Grp := par_works 2 ad fun z j hj j' hj' e => by
  interval_cases j <;> interval_cases j' <;> simp [ad] at e ⊢
/-- q layers of width 2. -/
def deep (q : ℕ) : Deep Wk (Bool × Bool) An := ⟨q, fun _ => pm fun w => w, fun _ => pm_uni fun _ _ e => e,
  fun _ => par 2 ad, fun _ => lay.1⟩
/-- Both values of z with amplitude 1/√2, and empty answer registers. -/
def init (w : Wk) : ℂ := if w.2 = 0 then ((√2)⁻¹ : ℝ) else 0
theorem init_unit : ∑ w, ‖init w‖ ^ 2 = 1 := by
  simp [init, Fintype.sum_prod_type, apply_ite]
theorem pre : Pre Prod.fst ((deep 1).out init) (fun w (j : Fin 2) => (w.2 j).1) fun w j => ad j w.1 := fun H w ne j => by
  simp only [Deep.out, deep, Deep.mat] at ne
  rw [par_mat, pm_mul, pm_mul] at ne
  obtain ⟨w', -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [mul_ne_zero_iff] at n
  have z : w'.2 = 0 := by by_contra c; exact n.2 (if_neg c)
  obtain rfl : w = (w'.1, fun l : Fin 2 => if l.1 < 2 then H (ad l w'.1) + w'.2 l else w'.2 l) := by
    by_contra c; exact n.1 (if_neg c)
  simp [z, Nat.lt_succ_iff.1 j.2]
/-- The hypotheses of game_gap_bound_layers, with two registers, p = 2^-128, a first stage of one layer and a second
stage of any depth. -/
theorem works (q : ℕ) : Flat (Prod.fst : An → Dg) (1 / 2 ^ 128) ∧ ∑ w, ‖init w‖ ^ 2 = 1 ∧
    (∀ j < (deep 1).q, (deep 1).wd j ≤ 2) ∧ (∀ t < (deep q).q, (deep q).wd t * ((2 : ℕ) * (1 / 2 ^ 128 : ℝ)) ≤ 1 / 2 ^ 16) ∧
    Pre Prod.fst ((deep 1).out init) (fun w (j : Fin 2) => (w.2 j).1) (fun w j => ad j w.1) ∧
    (∀ t, ((deep 1).lay t).Grp) ∧ ∀ t, ((deep q).lay t).Grp :=
  ⟨by rw [show (1 / 2 ^ 128 : ℝ) = 1 / Fintype.card Dg by rw [cardDg]; norm_num]; exact flat_fst, init_unit, fun _ _ => le_rfl,
    fun _ _ => by simp only [Deep.wd, deep, par]; norm_num, pre, fun _ => lay.2, fun _ => lay.2⟩
/-- game_gap_bound_layers on this data, for any verdict. -/
theorem gap (q : ℕ) (acc : Wk → Prop) : ∃ β u : ℝ, (0 ≤ β ∧ β ≤ √(28 / 2 ^ 128)) ∧
    u = 3.03 * (q * √2 + 1) * √(2 / 2 ^ 128) ∧
    |accPr ((deep 1).out init) acc (fun H => (deep q).mat H q) (fun w (j : Fin 2) => (w.2 j).1)
      - accPr ((deep 1).out init) acc (fun H => (deep q).mat H q) fun w => (fun j : Fin 2 => (w.2 j).1, fun j : Fin 2 => ad j w.1)|
      ≤ β ^ 2 + 6 * β * u + 3 * u ^ 2 := by
  obtain ⟨f, hi, hw, sm, pr, g, g'⟩ := works q
  refine ⟨_, _, ⟨Real.sqrt_nonneg _, ?_⟩, ?_,
    EngineResults.game_gap_bound_layers f hi hw two_pos (by norm_num) sm pr acc rfl g g' rfl rfl⟩
  · refine Real.sqrt_le_sqrt ((add_le_add (pow_le_pow_left₀ (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (min_le_left _ _) 2) le_rfl).trans_eq ?_)
    simp only [Deep.σ, Deep.tot, Deep.wd, deep, par]
    rw [Real.sq_sqrt (by positivity)]; norm_num
  · simp only [Deep.σ, Deep.wd, deep, par, sum_const, card_range, nsmul_eq_mul, mul_one_div, Nat.cast_ofNat]
/-- Up to depth 2^32 the bound is below 2^-56. -/
theorem gap_small {q : ℕ} (hq : q ≤ 2 ^ 32) {β u : ℝ} (b : 0 ≤ β ∧ β ≤ √(28 / 2 ^ 128))
    (e : u = 3.03 * (q * √2 + 1) * √(2 / 2 ^ 128)) : β ^ 2 + 6 * β * u + 3 * u ^ 2 ≤ 1 / 2 ^ 56 := by
  have q1 : (q : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hq
  have b1 : β ≤ 6 / 2 ^ 64 := b.2.trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  have s : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have t : √(2 / 2 ^ 128) ≤ 3 / 2 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have u0 : 0 ≤ u := by rw [e]; positivity
  have u1 : u ≤ 3.03 * (2 ^ 32 * (3 / 2) + 1) * (3 / 2 / 2 ^ 64) := by rw [e]; gcongr
  have b0 := b.1
  refine le_trans (b := (6 / 2 ^ 64) ^ 2 + 6 * (6 / 2 ^ 64) * (3.03 * (2 ^ 32 * (3 / 2) + 1) * (3 / 2 / 2 ^ 64))
    + 3 * (3.03 * (2 ^ 32 * (3 / 2) + 1) * (3 / 2 / 2 ^ 64)) ^ 2) (by gcongr) (by norm_num)
end DeepToy

end QueryEngine
