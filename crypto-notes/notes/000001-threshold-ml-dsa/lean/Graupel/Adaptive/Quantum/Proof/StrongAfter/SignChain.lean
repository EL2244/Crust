import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignLabel
import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignRows
import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignSet
import Graupel.Adaptive.Quantum.Proof.StrongAfter.SignStrings
open Common.Hop
/-! # After an altered dealer, with the record of picked points: the hops below the ideal signer, joined -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed.Shifted
open Classical Finset Function Real Common Graupel.Adaptive Graupel.Proof
open Common (Game Gains onBelow)
open Graupel.Adaptive.After (dealt toStatic)
open Graupel.Adaptive.After.Steady.Low (through_core through_inner through_static)
open Graupel.Falls.Signer.Moved (withGamma gammaOf)
open Graupel.Falls.Signer.Steady (past past_positive within beyond)
open Graupel.IdealKeygen (alike_late chance_alike)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart Positive join)
open Graupel.Tamper (any)

set_option exponentiation.threshold 6000 in
/-- The static game in which a shut lock shows nothing ends in key-only forgery. -/
theorem hidden_le (X) {v : Gains} (p : Positive v) (b : v.Bounds (onBelow Sign.Call.isOra) X) (top : Strong.beside v ≤ 1 / 2 ^ 197) :
    Game.chance (shut dealt.move caps engine) X ≤
      rejection (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Tamper.Strong.toForger dealt.offset).run X)) := by
  have small : eSmooth ≤ 1 / 2 ^ 150 := by unfold eSmooth; norm_num
  have e0 : 0 ≤ v.freshE 1 (OneMore.own caps + 2) caps.tries eCell := (p _ _ _ _ (by unfold eCell; positivity)).2.1
  have l0 := le_max_left (0 : ℝ) (v.search 1 (Sign.own caps) (1 / 2 ^ 512))
  have b0 : 0 ≤ Strong.beside v := by unfold Strong.beside; positivity
  have h := Tamper.Strong.low
  have turn : Tamper.Strong.Turn dealt.gamma dealt.offset := Tamper.Strong.turn
  have y := (h.ending _ _ _ turn X _ b).trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg e0) _) (add_assoc ..))
  have a := three (h.hop13 _ dealt.gamma X) (h.hop14 _ _ _ turn X) (h.hop15 _ _ _ turn X) (Sign.chance_nonneg ..) y
  exact a.trans ((add_le_add_right small _).trans (LastMessage.rejection_le
    (mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg) b0 top))
theorem lock_drawn {S} (D : After.Drift S) (X) : Centre.advantages (Sign.setup caps engine) ((After.Strong.toLock D).run X) =
    Centre.advantages (Sign.setup caps engine) ((onBox (gammaOf D) caps engine).run X) := by
  have a := alike_late (locking caps engine) Call.isOra any false (law (gammaOf D)) (fun _ s => withGamma s.1.1) (fun k s => ((k, s.1.2), s.2)) X
  refine sum_congr rfl fun j _ => congrArg₂ (fun a b => |a - b|) ?_ ?_ <;>
    exact chance_alike _ (IdealKeygen.alike_run _ a)
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 6000 in
theorem chain : After.Strong.Chain := fun B v m p g s top => by
  obtain ⟨g1, s1⟩ := through_core dealt (v := v) (under_mono g fun _ => le_max_left ..) s
  obtain ⟨g2, s2⟩ := through_inner dealt g1 s1
  have a := After.Uniform.Kept.rows B
  have a12 := hop12 dealt p g1 (128 * m)
  have a8 := hop8 (gammaOf dealt) caps engine p g2 (128 * m)
  have a9 := hop9 (gammaOf dealt) caps engine (fun _ _ _ => rfl) (by decide) p g2 s2
  have a10 : Common.Near (Game.chance (fresher dealt .set true) ((After.toInner dealt).run (After.tableless dealt B)))
      (Game.chance (shut dealt.move caps engine) ((toStatic dealt).run ((After.toInner dealt).run (After.tableless dealt B)))) _ _ :=
    hop10 dealt.move caps engine g2 s2
  have w := past_positive p (128 * m)
  have a13 := hidden_le _ w (through_static dealt g2 s2) top
  have c : advantage generator ((After.Strong.toBlocks dealt).run (After.tableless dealt B) ()) = _ :=
    generator_eq (blocks_sends caps engine dealt.move (After.tableless dealt B) ())
  have d : ∑ j, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run ((After.Strong.toLock dealt).run (After.freshBlocks dealt B)) ()) =
      Centre.advantages (Sign.setup caps engine) ((After.Strong.toLock dealt).run (After.freshBlocks dealt B)) :=
    sum_congr rfl fun j _ => lock_eq (asks_centre _ j _)
  have c0 : 0 ≤ advantage generator ((After.Strong.toBlocks dealt).run (After.tableless dealt B) ()) := abs_nonneg _
  have d0 : 0 ≤ ∑ j, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run
    ((After.Strong.toLock dealt).run (After.freshBlocks dealt B)) ()) := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨-, t1, -⟩ := w 1 (Sign.own caps) caps.blocks eTau (by unfold eTau; positivity)
  obtain ⟨-, t2, -⟩ := w 1 (Sign.own caps) caps.blocks eName (by unfold eName; positivity)
  obtain ⟨x3, t3, -⟩ := w 1 (Sign.own caps) caps.tries eCell (by unfold eCell; positivity)
  obtain ⟨x4, t4, -⟩ := w 1 (Sign.own caps) caps.tries Lock.mass (by unfold Lock.mass; positivity)
  obtain ⟨-, -, x5, t5⟩ := p 1 0 0 eSeed (by unfold eSeed; positivity)
  have t6 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have t7 : 0 ≤ eApart := by unfold eApart; positivity
  have t8 : (0 : ℝ) ≤ m / 2 ^ 960 := by positivity
  rw [← show advantage generator ((After.Strong.toBlocks dealt).run (After.tableless dealt B) ()) =
    Sign.gap (Sign.blocks engine) ((After.Strong.toBlocks dealt).run (After.tableless dealt B) ()) from c, tried_at] at a12
  rw [← lock_drawn, ← After.freshBlocks, ← d] at a9
  rw [tried_at, ← After.freshBlocks] at a10
  rw [← After.freshBlocks] at a12 a8 a13
  generalize advantage generator ((After.Strong.toBlocks dealt).run (After.tableless dealt B) ()) = G at *
  generalize ∑ j : Fin 5, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run
    ((After.Strong.toLock dealt).run (After.freshBlocks dealt B)) ()) = K at *
  generalize rejection (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Tamper.Strong.toForger dealt.offset).run
    ((toStatic dealt).run (After.freshBlocks dealt B)))) = J at *
  have near := join (join (join a12 a8 (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x3) a9
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) (by linarith)) a10
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x5
  have core := chains.2.2.2 _ _ _ _ (chance_nonneg ..) (chains.2.2.1 _ _ J _ (beyond v m) _
    (within v m + (G + K)) (add_le_add a13 (by unfold within Steady.below; dsimp only; linarith))
    (by unfold beyond Steady.below; dsimp only; linarith) near)
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [add_comm J] at core
  rw [add_comm]
  exact add_le_add_right core _
end Graupel.Falls.Signer.Pointed.Shifted
theorem Graupel.Adaptive.After.Strong.chain : Graupel.Adaptive.After.Strong.Chain := Graupel.Falls.Signer.Pointed.Shifted.chain
