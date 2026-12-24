import Ml87.Glaze.JointTest.Proof.LoopLaw
import Ml87.Pingo.Proof.Core.Steering
import Ml87.Glaze.JointTest.Proof.CosetSum
-- A copy of `Ml87.Glaze.JointTest.Proof.LoopRound` with the bits of a cell free.
/-! # The rounds of the pick loop -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Ml87.Pingo.Proof.Loop
open _root_.JointTest hiding Test Rules cells summed Forges ForgerCalls CellsUniform
open Common Common.KeyOnly Function Classical Ml87.Pingo.Test _root_.JointTest.Proof.Loop
open _root_.JointTest.Proof hiding high_injective high_rare pick_fit pick_none pick_first inside_cells inside_low fixed_picking picked_some picked_none cellsUniform card_cell cells_uniform cell_high
open Finset hiding image
open scoped ENNReal

theorem ite_same {α : Type} (P : Prop) (i i' : Decidable P) (a b : α) : @ite _ P i a b = @ite _ P i' a b := by congr
/-- Writes a commitment hash into one of the 64 values. -/
def plant (σ : Dig) (j : Fin 64) (y : Fin 64 → Out) : Fin 64 → Out :=
  update y j fun i => if h : i.val < 64 then σ ⟨i, h⟩ else y j i
theorem seedOf_plant (σ : Dig) (j : Fin 64) (y : Fin 64 → Out) : seedOf (plant σ j y j) = σ := by
  funext i; simp [seedOf, plant]
theorem plant_plant (σ σ' : Dig) (j : Fin 64) (y : Fin 64 → Out) : plant σ j (plant σ' j y) = plant σ j y := by
  simp only [plant, update_idem, update_self]
  congr 1; funext i; split_ifs <;> rfl
theorem plant_self (j : Fin 64) (y : Fin 64 → Out) : plant (seedOf (y j)) j y = y := by
  rw [plant, update_eq_self_iff]; funext i; split_ifs <;> rfl
theorem plant_law {ν : PMF (Fin 64 → Out)} {c : ℝ≥0∞} (hν : ∀ y, ν y = c) (σ : Dig) (j : Fin 64) (y : Fin 64 → Out) :
    ν.map (plant σ j) y = if seedOf (y j) = σ then ∑' _ : Dig, c else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · have inj : Injective fun σ' => plant σ' j y := fun a b e => by
      rw [← seedOf_plant a j y, show plant a j y = plant b j y from e, seedOf_plant]
    rw [← inj.tsum_eq]
    · exact tsum_congr fun σ' => by rw [if_pos (by rw [plant_plant, ← h, plant_self]), hν]
    · intro y' hy
      have e : y = plant σ j y' := by by_contra x; exact hy (if_neg x)
      exact ⟨seedOf (y' j), by simp only [e, plant_plant, plant_self]⟩
  · exact ENNReal.tsum_eq_zero.2 fun y' => if_neg fun e => h (by rw [e, seedOf_plant])

theorem count_le {n : ℕ} (hn : n ≤ 2048) {e : ℝ} (e0 : 0 < e) (he : e ≤ 10001 / 9999) :
    (((q - 1 : ℕ) : ℝ≥0∞) ^ n)⁻¹ * .ofReal (1 / 1025) ≤ (64 : ℝ≥0∞)⁻¹ * ((.ofReal e)⁻¹ * ((q : ℝ≥0∞) ^ n)⁻¹ * (1 / 16)) := by
  have e1 : (ENNReal.ofReal e)⁻¹ ≠ ⊤ := by simpa using e0
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by simp) (by simp))
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.mul_ne_top e1 (by simp)) (by simp)))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofReal e0.le,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / 1025 by norm_num), ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  have r : 1 + (n : ℝ) * (-1 / 8380417) ≤ (1 + -1 / 8380417) ^ n := one_add_mul_le_pow (by norm_num) n
  have s : (((q - 1 : ℕ) : ℝ)) ^ n = (q : ℝ) ^ n * (1 + -1 / 8380417) ^ n := by rw [← mul_pow]; norm_num
  have n' : (n : ℝ) ≤ 2048 := by exact_mod_cast hn
  have B : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  rw [s]
  generalize (1 + -1 / 8380417 : ℝ) ^ n = r' at r
  generalize (q : ℝ) ^ n = B' at B
  have r0 : 0 < r' := by linarith
  field_simp
  linarith

theorem smooth_range {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 10 ^ 4) : 1 ≤ smoothFactor η ∧ smoothFactor η ≤ 10001 / 9999 := by
  have : 0 < 1 - η := by linarith
  exact ⟨by rw [smoothFactor, le_div_iff₀ this]; linarith, by rw [smoothFactor, div_le_iff₀ this]; linarith⟩

variable (T : Test) [T.Sized] (o : T.Open) (k : Public) (ball : Dig → Out) (z : T.Seen) (shift : Pad T.bits) (p : Dig × Chal)
/-- The summed response before it is tied to an image. -/
def wide : PMF Pair := around (widened #(T.crew z.team) (T.dev z.team)) (-shifted p.2 (T.off o z.team))
/-- The last image that a summed response gives. -/
def solved (s : Pair) : Common.Vec 8 Fq := image k.1.2 s - scale p.2 k.2 - ∑ l ∈ T.crew z.team, (z.images l).getD 0
/-- The pick for an image and 64 values. -/
def choice (A : T.Team) (w : Common.Vec 8 Fq) (y : Fin 64 → Out) : Option (Fin 64) := (T.rules A).pick k (cells T.bits w + shift) (chals ball y)
theorem round_eq : fixed ball (T.round o k z shift p) = turn (Common.unif (Fin 64)) (wide T o z p) (solved T k z p) Inside
    (fun j => (Common.unif (Fin 64 → Out)).map (plant p.1 j)) (choice T k ball shift z.team) := by
  simp only [Test.round, fixed_bind, fixed_sample, fixed_challenges, fixed_pure, turn, PMF.map_comp, PMF.pure_bind,
    show ∀ (α : Type) (a : α), (pure a : PMF α) = PMF.pure a from fun _ _ => rfl]
  refine congrArg _ (funext fun j => congrArg _ (funext fun s => congrArg _ (funext fun y => congrArg PMF.pure ?_)))
  exact ite_same _ _ _ _ _
variable {ball p} (hp : p.2 = sampleInBall (ball p.1) ∧ Fit p.2)
include hp
theorem givenPick_eq {A} : T.givenPick ball A k shift p = given (inside.bind fun w => (Common.unif (Fin 64 → Out)).map (w, ·))
    (Hit (choice T k ball shift A) fun j y => seedOf (y j) = p.1) := by
  rw [givenPick]
  congr 1; funext r
  simp only [picked, Option.map_eq_some_iff, Hit, choice, eq_iff_iff]
  refine exists_congr fun j => and_congr_right fun _ => ⟨fun e => congrArg Prod.fst e, fun e => Prod.ext e ?_⟩
  rw [hp.1, ← e, chals]
theorem choice_first {A} {w : Common.Vec 8 Fq} {y : Fin 64 → Out} (hy : seedOf (y 0) = p.1) (low : ((cells T.bits w + shift) 0).val % 16 = 0) :
    choice T k ball shift A w y = some 0 := pick_first _ _ low (by rw [chals, hy, ← hp.1]; exact hp.2)
variable {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 10 ^ 4) (s1 : 2 ≤ (T.dev z.team).1) (s2 : 2 ≤ (T.dev z.team).2)
  (even : Smoothing.Even η ((T.dev z.team).1 / √2) ((T.dev z.team).2 / √2) k.1.2) (crew : (T.crew z.team).Nonempty)
include h0 h1 s1 s2 even crew
/-- **The loop against its target.** -/
theorem loop_ratio (L : ℕ) (x : Common.Vec 8 Fq × (Fin 64 → Out) × Pair) :
    ((T.givenPick ball z.team k shift p).bind fun r => (given (wide T o z p) (solved T k z p · = r.1)).map fun s => (r.1, r.2, s)) x *
      .ofReal (1 - Real.exp (-L / 1025)) ≤ .ofReal (smoothFactor η) ^ 2 * fixed ball (firstSome (T.round o k z shift p) L) (some x) := by
  obtain ⟨e1, e2⟩ := smooth_range h0 h1
  have e0 : ENNReal.ofReal (smoothFactor η) ≠ 0 := by simp; linarith
  have band (w) : (.ofReal (smoothFactor η))⁻¹ * ((q : ℝ≥0∞) ^ 2048)⁻¹ ≤ (wide T o z p).map (solved T k z p) w ∧
      (wide T o z p).map (solved T k z p) w ≤ .ofReal (smoothFactor η) * ((q : ℝ≥0∞) ^ 2048)⁻¹ := by
    have := image_band h0 (by linarith) s1 s2 even crew.card_pos (-shifted p.2 (T.off o z.team))
      (w + ∑ l ∈ T.crew z.team, (z.images l).getD 0 + scale p.2 k.2)
    simpa only [← map_event, solved, sub_eq_iff_eq_add, wide] using this
  have hν (y : Fin 64 → Out) : Common.unif (Fin 64 → Out) y = Common.unif (Fin 64 → Out) 0 := by
    rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
  have hit : ∃ w y, Inside w ∧ Hit (choice T k ball shift z.team) (fun j y => seedOf (y j) = p.1) (w, y) := by
    have := inside_low shift
    by_contra x
    rw [(mean_ind_eq_zero _ _).2 fun w hw low => x ⟨w, plant p.1 0 0, by_contra fun i => hw (by rw [inside_apply, if_neg i]), 0,
      choice_first T k shift hp (seedOf_plant p.1 0 0) low, seedOf_plant p.1 0 0⟩] at this
    exact ENNReal.div_ne_zero.2 ⟨one_ne_zero, by simp⟩ this.symm
  refine first_ratio ball _ ?_ ?_
  · rw [round_eq, givenPick_eq T k shift hp]
    refine turn_band (a := Common.unif (Fin 64) 0) (fun j => by rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply])
      (fun j y => (plant_law hν p.1 j y).trans (ite_same _ _ _ _ _)) inside_apply hν hit band
      (mul_ne_zero (by simp) (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (by simp)))) (le_of_eq ?_) x
    rw [← mul_assoc, sq, mul_assoc (ENNReal.ofReal _), ENNReal.mul_inv_cancel e0 ENNReal.ofReal_ne_top, mul_one]
  · have l := turn_kept (pJ := Common.unif (Fin 64)) (N := fun j => (Common.unif (Fin 64 → Out)).map (plant p.1 j))
      (pk := choice T k ball shift z.team) 0 (fun w => ((cells T.bits w + shift) 0).val % 16 = 0) (fun w y hy low => by
        obtain ⟨y', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact choice_first T k shift hp (seedOf_plant ..) low) inside_apply fun w => (band w).1
    rw [inside_low, ← round_eq, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat] at l
    have l' := (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (by simp)))
      (ENNReal.inv_ne_top.2 (pow_ne_zero _ (by simp)))).1 ((count_le le_rfl (by linarith) e2).trans l)
    have n : fixed ball (T.round o k z shift p) none ≤ .ofReal (Real.exp (-1 / 1025)) := by
      refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (((add_le_add_right l' _).trans (kept_add _).le).trans ?_)
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num), ENNReal.one_le_ofReal]
      linarith [Real.add_one_le_exp (-1 / 1025)]
    have x1 : Real.exp (-L / 1025) ≤ 1 := Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ L := L.cast_nonneg; linarith)
    refine (add_le_add_right (pow_le_pow_left' n L) _).trans ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, show (L : ℝ) * (-1 / 1025) = -L / 1025 by ring,
      ← ENNReal.ofReal_add (by linarith) (Real.exp_pos _).le]
    simp
end Ml87.Pingo.Proof.Loop
