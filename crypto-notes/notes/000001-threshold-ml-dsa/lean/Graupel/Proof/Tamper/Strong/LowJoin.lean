import Graupel.Proof.Strong.Release.Join
import Graupel.Proof.Tamper.SignCounts
import Graupel.Proof.Tamper.Strong.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel after a steered key generation: the hops below the table, joined -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Finset Function Common.Threshold Real
open Common (Game Gains)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eb xb eCell eTau eName eSmooth eApart gap six phi_nonneg Positive)
variable (h : Low) {D : Type} {law : D → Pair → Gamma → PMF Gamma} {shift : D → Fin 128 → ℝ} (turn : Turn law shift) {v : Gains}
theorem bounds_inner {B} (b : v.Bounds ora B) : (v.under (max · 1) 0).Bounds ora ((inner D).run B) :=
  (stepped_passing Sign.inner_shaped).1.gains (none, fun _ => none) b
include h turn
/-- The game with no table, from a bound y on the simulated game. -/
theorem core_le (B) (p : Positive v) (b : v.Bounds ora B) {y : ℝ} (hy : (plain shift).chance ((inner D).run B) ≤ y) :
    Game.chance (tableFree law) B ≤ (√(eb caps v + (Lock.advantages (Sign.setup caps engine) ((toLock law).run ((inner D).run B)) +
      gap (Sign.blocks engine.toEngine) ((toBlocks law).run B ())) + phi ^ caps.tries * (proved.CG *
        (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) + xb caps v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := (Actual.premised caps _ _ _ _ ready).signs
  have b2 := bounds_inner b
  have a12 := h.hop12 D law B v p b
  have a7 := chains.1 _ _ _ (h.hop7 D law ((inner D).run B))
  have a8 := h.hop8 D law _ _ b2
  have a9 := h.hop9 D law _ _ p.under b2
  have a10 := h.hop10 D law _ _ p.under b2
  have u : Game.chance (tried law .sim) ((inner D).run B) ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * y := (h.hop15 D law shift turn _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hy (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  have a13 := chains.1 _ _ _ ((h.hop13 D law ((inner D).run B)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((h.hop14 D law shift turn _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Sign.chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9 a10
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own caps) m μ h
  have ⟨_, e1, _⟩ := s eTau caps.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName caps.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell caps.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass caps.tries (by unfold Lock.mass; positivity)
  have ⟨_, _, x5, e5⟩ := s Sign.eSeed 0 (by unfold Sign.eSeed; positivity)
  have g3 : 0 ≤ gap (Sign.blocks engine.toEngine) ((toBlocks law).run B ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (Sign.setup caps engine) ((toLock law).run ((inner D).run B)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have y0 : 0 ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * y := (Sign.chance_nonneg ..).trans u
  have tail : 0 ≤ phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est) :=
    mul_nonneg (pow_nonneg phi_nonneg _) (add_nonneg (mul_nonneg cg (Real.rpow_nonneg y0 _)) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have j := six a12 a7 a8 a9 a10 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) e5 m1 x3 (two x4) x5
  have := chains.2.2.1 _ _ (eb caps v + (Lock.advantages (Sign.setup caps engine) ((toLock law).run ((inner D).run B)) +
      gap (Sign.blocks engine.toEngine) ((toBlocks law).run B ())) + phi ^ caps.tries * (proved.CG *
        (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) _ (xb caps v) _ 0
    (by unfold eb; linarith) (by unfold xb; linarith) j
  simpa only [add_zero] using chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) this
omit h turn in
set_option exponentiation.threshold 600 in
variable (law) in
/-- The advantages against the lock's module-LWE and the generator. -/
def lowTerms (B : Sign.Given → Prog _ (Named Sign.MidReply D) Sign.Output) : ℝ :=
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run ((toLock law).run ((inner D).run B)) ()) +
    advantage generator ((toBlocks law).run B ())
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The game with no table, bounded by the lock's module-LWE, the generator and key-only forgery. -/
theorem free_le {M : ℕ} (B) (p : Positive (atSign v M)) (b : ((atSign v M).under (max · 1) 0).Bounds ora B)
    (asks : Asks ((toBlocks law).run B ()) (2 ^ 64)) :
    Game.chance (tableFree law) B ≤ (√(eb caps (atSign v M) + lowTerms law B + phi ^ caps.tries * (proved.CG * (proved.eγ +
      proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((toForger shift).run ((inner D).run B)) +
        Graupel.Release.Marks.beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + xb caps (atSign v M)) ^ 2 := by
  have y := h.ending D law shift turn ((inner D).run B) _ (bounds_inner b)
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  have c := core_le h turn _ p.under b (y.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..)))
  have e : xb caps ((atSign v M).under (max · 1) 0) = xb caps (atSign v M) ∧
      eb caps ((atSign v M).under (max · 1) 0) = eb caps (atSign v M) := by
    simp only [xb, eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at c
  have l : lowTerms law B = _ := congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq asks)
  rw [l]
  exact c
end Graupel.Tamper.Strong
