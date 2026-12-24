import Graupel.Adaptive.Quantum.Proof.SignStrings
open Common.Hop
/-! # Below the ideal signer, with gains: the hops joined -/
noncomputable section
namespace Graupel.Falls.Signer.Steady
open Classical Finset Function Real Common Graupel.Adaptive Graupel.Proof
open Common (Gains)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart Positive join)

set_option exponentiation.threshold 6000 in
/-- The static game in which a shut lock shows nothing ends in key-only forgery. -/
theorem hidden_le (rel : Bool) (X : Given → Prog (Sign.Call Inner (Fin 8)) Sign.InReply Output) {v : Gains} (p : Positive v)
    (b : v.Bounds Sign.Call.isOra X) (few : ∀ i, Leaves Key.Hinted (X i)) (top : beside v ≤ 1 / 2 ^ 197) :
    (hidden caps engine rel).chance X ≤
      rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * World.rom.nma65 true ((toForger rel).run X)) := by
  have P := Two.Actual.premised caps _ _ _ _ ready
  have small : eSmooth ≤ 1 / 2 ^ 150 := by unfold eSmooth; norm_num
  have e0 : 0 ≤ v.freshE 1 (Sign.own caps) caps.tries eCell := (p _ _ _ _ (by unfold eCell; positivity)).2.1
  have l0 := le_max_left (0 : ℝ) (v.search 1 (Sign.own caps) (1 / 2 ^ 512))
  have x0 := sq_nonneg (v.freshX 1 (Sign.own caps) caps.tries eCell)
  have b0 : 0 ≤ beside v := by unfold beside; positivity
  cases rel
  · have a := three (z := World.rom.nma65 true ((Graupel.toForger caps engine).run X) + beside v) (Two.Sign.hop13 caps engine X)
      (Two.Sign.hop14 caps engine proved P X) (Two.Sign.hop15 caps engine proved P X) (Sign.chance_nonneg ..)
      ((Key.plain_le caps engine X _ b few).trans (add_le_add_right (by unfold beside; linarith [show (0 : ℝ) ≤ 1 / 2 ^ 198 by positivity]) _))
    rw [if_neg nofun, one_mul]
    exact a.trans ((add_le_add_right small _).trans (LastMessage.rejection_le ENNReal.toReal_nonneg b0 top))
  · have y := (Release.ending caps engine.toEngine X _ rfl LastMessage.capped p b few).trans
      (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg e0) _) (add_assoc ..))
    have a := three (Release.hop13 caps engine X) (Release.hop14 caps engine proved P X) (Release.hop15 caps engine proved P X)
      (Sign.chance_nonneg ..) y
    exact a.trans ((add_le_add_right small _).trans (LastMessage.rejection_le
      (mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg) b0 top))
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 6000 in
theorem chain : Chain := fun rel B v m p g s few top => by
  obtain ⟨g1, s1⟩ := through_core caps engine (v := v) (under_mono g fun _ => le_max_left ..) s
  obtain ⟨g2, s2⟩ := through_inner caps g1 s1
  have a := rows rel proved B (Two.Actual.premised caps _ _ _ _ ready)
  have a12 := hop12 caps engine rel p g1 (128 * m)
  have a8 := hop8 caps engine rel p g2 (128 * m)
  have a9 := hop9 caps engine rel (by decide) p g2 s2
  have a10 := hop10 caps engine rel g2 s2
  have w := past_positive p (128 * m)
  have a13 := hidden_le rel _ w (through_late caps engine g2 s2) (hinted_late few) top
  have c : advGenerator rel B = _ := generator_eq (asks_blocks rel B)
  have d : advLock rel B = Centre.advantages (Sign.setup caps engine) ((toLock caps engine rel).run (freshBlocks B)) :=
    sum_congr rfl fun m _ => lock_eq (asks_lock rel B m)
  have c0 : 0 ≤ advGenerator rel B := abs_nonneg _
  have d0 : 0 ≤ advLock rel B := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨-, t1, -⟩ := w 1 (Sign.own caps) caps.blocks eTau (by unfold eTau; positivity)
  obtain ⟨-, t2, -⟩ := w 1 (Sign.own caps) caps.blocks eName (by unfold eName; positivity)
  obtain ⟨x3, t3, -⟩ := w 1 (Sign.own caps) caps.tries eCell (by unfold eCell; positivity)
  obtain ⟨x4, t4, -⟩ := w 1 (Sign.own caps) caps.tries Lock.mass (by unfold Lock.mass; positivity)
  obtain ⟨-, -, x5, t5⟩ := p 1 0 0 eSeed (by unfold eSeed; positivity)
  have t6 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have t7 : 0 ≤ eApart := by unfold eApart; positivity
  have t8 : (0 : ℝ) ≤ m / 2 ^ 960 := by positivity
  rw [← show advGenerator rel B = Sign.gap (Sign.blocks engine) ((toBlocks caps engine rel).run ((toCore caps engine).run B) ()) from c] at a12
  rw [← show advLock rel B = Centre.advantages (Sign.setup caps engine)
    ((toLock caps engine rel).run ((toInner caps).run ((toCore caps engine).run B))) from d] at a9
  have near := join (join (join a12 a8 (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x3) a9
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) (by linarith)) a10
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x5
  have core := chains.2.2.2 _ _ _ _ (chance_nonneg ..) (chains.2.2.1 _ _
    (rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel B)) _ (beyond v m) _
    (within v m + (advGenerator rel B + advLock rel B)) (add_le_add a13 (by unfold within below; dsimp only; linarith))
    (by unfold beyond below; dsimp only; linarith) near)
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [add_comm (rejection _)] at core
  rw [add_comm]
  exact add_le_add_right core _
end Graupel.Falls.Signer.Steady
