import Graupel.Adaptive.Quantum.Proof.After.SignStrings
open Common.Hop
/-! # After influenced keys, below the ideal signer, with gains: the hops joined -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Real Common Graupel.Falls Graupel.Proof
open Common (Game Gains onBelow)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart Positive join)
open Graupel.Falls.Signer.Steady (past past_positive below beyond within)
namespace Low

set_option exponentiation.threshold 6000 in
/-- The terms of the last hops lie in the term for the rejection test, at the opening and at a release. -/
theorem folded {a b c p y : ℝ} {v : Gains} (pos : Positive v) (top : Signer.Steady.beside v ≤ 1 / 2 ^ 197) (y0 : 0 ≤ y) (c0 : 0 ≤ c)
    (h13 : a ≤ phi ^ caps.tries * b + eSmooth) (h14 : b ≤ proved.CG * c ^ (1 - 1 / 450 : ℝ) + proved.est)
    (h15 : c ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * p) : let loop := max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512))
    (p ≤ y + loop → a ≤ rejection (1 * y)) ∧
    (p ≤ LastMessage.unseen * (√(y + v.freshE 1 (Sign.own caps) caps.tries eCell) + v.freshX 1 (Sign.own caps) caps.tries eCell) ^ 2 +
      (loop + 1 / 2 ^ 198) → a ≤ rejection (2 ^ (1.21 : ℝ) * y)) := by
  have small : eSmooth ≤ 1 / 2 ^ 150 := by unfold eSmooth; norm_num
  have e0 : 0 ≤ v.freshE 1 (Sign.own caps) caps.tries eCell := (pos _ _ _ _ (by unfold eCell; positivity)).2.1
  have l0 := le_max_left (0 : ℝ) (v.search 1 (Sign.own caps) (1 / 2 ^ 512))
  have x0 := sq_nonneg (v.freshX 1 (Sign.own caps) caps.tries eCell)
  have b0 : 0 ≤ Signer.Steady.beside v := by unfold Signer.Steady.beside; positivity
  refine ⟨fun l => ?_, fun l => ?_⟩
  · rw [one_mul]
    exact (Signer.three (z := y + Signer.Steady.beside v) h13 h14 h15 c0 (l.trans (add_le_add_right
      (by unfold Signer.Steady.beside; linarith [show (0 : ℝ) ≤ 1 / 2 ^ 198 by positivity]) _))).trans
      ((add_le_add_right small _).trans (LastMessage.rejection_le y0 b0 top))
  · exact (Signer.three h13 h14 h15 c0 (l.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold y0 e0) _) (add_assoc ..)))).trans
      ((add_le_add_right small _).trans (LastMessage.rejection_le (mul_nonneg (rpow_nonneg zero_le_two _) y0) b0 top))
/-- The static game ends in key-only forgery. -/
def Ends {S : Source} (D : Drift S) : Prop := ∀ rel X (v : Gains), Positive v → v.Bounds (onBelow Sign.Call.isOra) X →
  (∀ i, Leaves Key.Hinted (X i)) → Signer.Steady.beside v ≤ 1 / 2 ^ 197 →
  (hidden rel D).chance X ≤ rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * World.rom.nma65 true ((toForger rel D).run X))
theorem ends_dealt : Ends dealt := fun rel X v p b few top => by
  cases rel
  · refine (chance_sure (Two.Sign.tried caps engine .hidden) _ _ (fun d s => dealt.move d s.1) (fun (d : Near) s => d.move s.1)
      (fun _ _ => PMF.pure_map ..) (fun k s => (k, s.2)) X).trans_le ?_
    exact (folded p top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (Tamper.hop13 X) (Tamper.hop14 X) (Tamper.hop15 X)).1
      (Tamper.ending X _ b few)
  · refine (chance_sure (Release.tried caps engine .hidden) _ _ (fun d s => dealt.move d s.1.1) (fun (d : Near) s => d.move s.1.1)
      (fun _ _ => PMF.pure_map ..) (fun k s => ((k, s.1.2), s.2)) X).trans_le ?_
    exact (folded p top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (Tamper.Release.hop13 X) (Tamper.Release.hop14 X)
      (Tamper.Release.hop15 X)).2 (Tamper.Release.ending X _ p b few)
theorem ends_drawn : Ends drawn := fun rel X v p b few top => by
  cases rel
  · have e : (hidden false drawn).chance X = Game.chance (Opened.tried .hidden) X := by
      rw [hidden, if_neg nofun, drawn_move]
      exact IdealKeygen.chance_map (Two.Sign.tried caps engine .hidden) _ _ (fun (d : IdealKeygen.Drift) s => IdealKeygen.cutGamma s.1.s d.1)
        (fun d s γ => d.set γ s.1) (fun k s => (k, s.2)) X
    exact e.trans_le ((folded p top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (Opened.hop13 X) (Opened.hop14 X) (Opened.hop15 X)).1
      (Opened.ending _ X _ b few))
  · have e : hidden true drawn = IdealKeygen.tried .hidden := by rw [hidden, if_pos rfl, drawn_move]; rfl
    rw [e]
    exact (folded p top ENNReal.toReal_nonneg (Sign.chance_nonneg ..) (IdealKeygen.hop13 X) (IdealKeygen.hop14 X)
      (IdealKeygen.hop15 X)).2 (IdealKeygen.ending X _ p b few)
attribute [local irreducible] Law.Calls Leaves in
set_option exponentiation.threshold 6000 in
theorem chained {S : Source} {D : Drift S} {table} (rows : Rows D table) (ends : Ends D) : Chain D table := fun rel B v m p g s few top => by
  obtain ⟨g1, s1⟩ := through_core D (v := v) (under_mono g fun _ => le_max_left ..) s
  obtain ⟨g2, s2⟩ := through_inner D g1 s1
  have a := rows rel B
  have a12 := hop12 D rel p g1 (128 * m)
  have a8 := hop8 D rel p g2 (128 * m)
  have a9 : Common.Near (Game.chance (tried rel D .set false) (freshBlocks D B)) (Game.chance (tried rel D .set true) (freshBlocks D B)) _
    (_ + Centre.advantages (Sign.setup caps engine) ((toLock rel D).run (freshBlocks D B))) := lock_near rel D.gamma (by decide) p g2 s2
  have a10 : Common.Near (Game.chance (tried rel D .set true) (freshBlocks D B)) ((hidden rel D).chance ((toStatic D).run (freshBlocks D B))) _ _ :=
    Strings.hides_near caps engine rel D.gamma g2 s2
  have w := past_positive p (128 * m)
  have a13 := ends rel ((toStatic D).run (freshBlocks D B)) _ w (through_static D g2 s2) (hinted_toStatic few) top
  have c : advGenerator rel D B = _ := generator_eq (asks_blocks rel D (tableless D B))
  have d : advLock rel D B = Centre.advantages (Sign.setup caps engine) ((toLock rel D).run (freshBlocks D B)) := centre_eq _
  have c0 : 0 ≤ advGenerator rel D B := abs_nonneg _
  have d0 : 0 ≤ advLock rel D B := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨-, t1, -⟩ := w 1 (Sign.own caps) caps.blocks eTau (by unfold eTau; positivity)
  obtain ⟨-, t2, -⟩ := w 1 (Sign.own caps) caps.blocks eName (by unfold eName; positivity)
  obtain ⟨x3, t3, -⟩ := w 1 (Sign.own caps) caps.tries eCell (by unfold eCell; positivity)
  obtain ⟨x4, t4, -⟩ := w 1 (Sign.own caps) caps.tries Lock.mass (by unfold Lock.mass; positivity)
  obtain ⟨-, -, x5, t5⟩ := p 1 0 0 eSeed (by unfold eSeed; positivity)
  have t6 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have t7 : 0 ≤ eApart := by unfold eApart; positivity
  have t8 : (0 : ℝ) ≤ m / 2 ^ 960 := by positivity
  rw [← c, ← freshBlocks] at a12
  rw [← freshBlocks] at a8
  rw [← d] at a9
  rw [← advForgery] at a13
  have near := join (join (join a12 a8 (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x3) a9
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) (by linarith)) a10
    (chance_nonneg ..) (chance_nonneg ..) (by linarith) (by linarith) x5
  have core := Common.chains.2.2.2 _ _ _ _ (chance_nonneg ..) (Common.chains.2.2.1 _ _
    (rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D B)) _ (beyond v m) _
    (within v m + (advGenerator rel D B + advLock rel D B)) (add_le_add a13 (by unfold within below; dsimp only; linarith))
    (by unfold beyond below; dsimp only; linarith) near)
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [add_comm (rejection _)] at core
  rw [add_comm]
  exact add_le_add_right core _
end Low
theorem chains : Chains := ⟨Low.chained rows_dealt Low.ends_dealt, Low.chained rows_drawn Low.ends_drawn⟩
end Graupel.Adaptive.After.Steady
