import Graupel.Adaptive.Quantum.Proof.Strong.Plan
import Graupel.Adaptive.Quantum.Proof.Strong.SignLabel
import Graupel.Adaptive.Quantum.Proof.Strong.SignRows
import Graupel.Adaptive.Quantum.Proof.Strong.SignSet
import Graupel.Adaptive.Quantum.Proof.Strong.SignStrings
open Common.Hop
/-! # With the record of picked points: the hops below the ideal signer, joined -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed
open Classical Finset Function Real Common Graupel.Adaptive Graupel.Proof
open Common (Gains)
open Graupel.Falls.Signer.Steady (past past_positive through_core through_inner through_late within beyond)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart Positive join)

theorem sign_eq : Strong.sign = signed caps engine := by
  unfold Strong.sign signed Strong.pointed Release.recorded Signer.sign Game.on
  simp only [Hop.lower, keeping, Hop.via_map, Functor.map_map]
  rfl
set_option exponentiation.threshold 6000 in
/-- The static game in which a shut lock shows nothing ends in key-only forgery. -/
theorem hidden_le (X : Given → Prog (Sign.Call Inner (Fin 8)) Sign.InReply Output) {v : Gains} (p : Positive v)
    (b : v.Bounds Sign.Call.isOra X) (top : Strong.beside v ≤ 1 / 2 ^ 197) : (Release.Marks.tried caps engine .hidden).chance X ≤
      rejection (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Release.Marks.toForger caps engine).run X)) := by
  have P := Two.Actual.premised caps _ _ _ _ ready
  have small : eSmooth ≤ 1 / 2 ^ 150 := by unfold eSmooth; norm_num
  have e0 : 0 ≤ v.freshE 1 (OneMore.own caps + 2) caps.tries eCell := (p _ _ _ _ (by unfold eCell; positivity)).2.1
  have l0 := le_max_left (0 : ℝ) (v.search 1 (Sign.own caps) (1 / 2 ^ 512))
  have b0 : 0 ≤ Strong.beside v := by unfold Strong.beside; positivity
  have h := Release.Marks.hops
  have y := (h.ending Filter.rate caps engine.toEngine X _ rfl LastMessage.capped b).trans
    (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg e0) _) (add_assoc ..))
  have a := three (h.hop13 caps engine X) (h.hop14 caps engine proved P X) (h.hop15 caps engine proved P X) (Sign.chance_nonneg ..) y
  exact a.trans ((add_le_add_right small _).trans (LastMessage.rejection_le
    (mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg) b0 top))
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 6000 in
theorem chain : Strong.Chain := fun B v m p g s top => by
  obtain ⟨g1, s1⟩ := through_core caps engine (v := v) (under_mono g fun _ => le_max_left ..) s
  obtain ⟨g2, s2⟩ := through_inner caps g1 s1
  have a := rows proved B (Two.Actual.premised caps _ _ _ _ ready)
  obtain ⟨few, a12⟩ := hop12 caps engine (tableless B)
  replace a12 := a12 v (128 * m) p g1
  have a8 := hop8 caps engine p g2 (128 * m)
  have a9 := hop9 caps engine (by decide) p g2 s2
  have a10 := hop10 caps engine g2 s2
  have w := past_positive p (128 * m)
  have a13 := hidden_le _ w (through_late caps engine g2 s2) top
  have c : advantage generator (Strong.toBlocks.run (tableless B) ()) = _ := generator_eq (few ())
  have d : ∑ j, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run (Strong.toLock.run (freshBlocks B)) ()) =
      Centre.advantages (Sign.setup caps engine) ((locking caps engine).run (freshBlocks B)) :=
    sum_congr rfl fun j _ => lock_eq (asks_centre _ j _)
  have c0 : 0 ≤ advantage generator (Strong.toBlocks.run (tableless B) ()) := abs_nonneg _
  have d0 : 0 ≤ ∑ j, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run (Strong.toLock.run (freshBlocks B)) ()) :=
    sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨-, t1, -⟩ := w 1 (Sign.own caps) caps.blocks eTau (by unfold eTau; positivity)
  obtain ⟨-, t2, -⟩ := w 1 (Sign.own caps) caps.blocks eName (by unfold eName; positivity)
  obtain ⟨x3, t3, -⟩ := w 1 (Sign.own caps) caps.tries eCell (by unfold eCell; positivity)
  obtain ⟨x4, t4, -⟩ := w 1 (Sign.own caps) caps.tries Lock.mass (by unfold Lock.mass; positivity)
  obtain ⟨-, -, x5, t5⟩ := p 1 0 0 eSeed (by unfold eSeed; positivity)
  have t6 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have t7 : 0 ≤ eApart := by unfold eApart; positivity
  have t8 : (0 : ℝ) ≤ m / 2 ^ 960 := by positivity
  rw [← show advantage generator (Strong.toBlocks.run (tableless B) ()) =
    Sign.gap (Sign.blocks engine) ((blocking caps engine).run (tableless B) ()) from c] at a12
  rw [← show _ = Centre.advantages (Sign.setup caps engine)
    ((locking caps engine).run ((toInner caps).run ((toCore caps engine).run B))) from d] at a9
  generalize advantage generator (Strong.toBlocks.run (tableless B) ()) = G at *
  generalize ∑ j : Fin 5, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run (Strong.toLock.run (freshBlocks B)) ()) = K at *
  have near := join (join (join a12 a8 (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x3) a9
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) (by linarith)) a10
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x5
  have core := chains.2.2.2 _ _ _ _ (chance_nonneg ..) (chains.2.2.1 _ _ (rejection (2 ^ (1.21 : ℝ) * Strong.advForgery B)) _ (beyond v m) _
    (within v m + (G + K)) (add_le_add a13 (by unfold within Steady.below; dsimp only; linarith))
    (by unfold beyond Steady.below; dsimp only; linarith) near)
  rw [sign_eq]
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [add_comm (rejection _)] at core
  rw [add_comm]
  exact add_le_add_right core _
end Graupel.Falls.Signer.Pointed
theorem Graupel.Adaptive.Strong.chain : Graupel.Adaptive.Strong.Chain := Graupel.Falls.Signer.Pointed.chain
