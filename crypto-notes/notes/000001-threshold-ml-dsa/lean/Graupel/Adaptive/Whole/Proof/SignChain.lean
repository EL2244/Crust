import Graupel.Adaptive.Whole.Proof.SignCount
import Graupel.Adaptive.Whole.Proof.SignLate
import Graupel.Adaptive.Whole.Proof.SignSet
import Graupel.Proof.LastMessage.NumGains
import Graupel.Proof.Release.EndAll
import Graupel.Proof.Release.SignCore
import Graupel.Proof.Top.NumSizes
open Common.Hop
/-! # Graupel under adaptive corruption: the hops below the ideal signer, joined -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Real Common Graupel.Adaptive Graupel.Proof
open Common (Gains)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eTau eName eSmooth eApart)

/-- Three hops of the static proof in a row. -/
theorem three {a b c y z : ℝ} (h13 : a ≤ phi ^ caps.tries * b + eSmooth) (h14 : b ≤ proved.CG * c ^ (1 - 1 / 450 : ℝ) + proved.est)
    (h15 : c ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) (c0 : 0 ≤ c) (l : y ≤ z) :
    a ≤ phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * z) ^ (1 - 1 / 450 : ℝ) + proved.est) + eSmooth := by
  obtain ⟨cg, -, -, fρ, -⟩ := (Two.Actual.premised caps _ _ _ _ ready).signs
  have u := h15.trans (add_le_add_right (mul_le_mul_of_nonneg_left l (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  exact h13.trans (add_le_add_left (mul_le_mul_of_nonneg_left (h14.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow c0 u (by norm_num)) cg) _)) (pow_nonneg Sign.phi_nonneg _)) _)
set_option exponentiation.threshold 6000 in
/-- The static game in which a shut lock shows nothing ends in key-only forgery. -/
theorem hidden_le (rel : Bool) (X : Given → Prog (Sign.Call Inner (Fin 8)) Sign.InReply Output) {n : ℕ}
    (b : ∀ i, Law.Calls Sign.Call.isOra (X i) n) (few : ∀ i, Leaves Key.Hinted (X i)) (top : n ≤ 2 ^ 256) :
    (hidden caps engine rel).chance X ≤
      rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * World.rom.nma65 true ((toForger rel).run X)) := by
  have P := Two.Actual.premised caps _ _ _ _ ready
  have v : (Gains.counted n).Bounds Sign.Call.isOra X := (Pass.meets _ _ _ _ _).1 X n b
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have n1 : (n : ℝ) ≤ 2 ^ 256 := by exact_mod_cast top
  have small : eSmooth ≤ 1 / 2 ^ 150 := by unfold eSmooth; norm_num
  have loop : max 0 ((Gains.counted n).search 1 (Sign.own caps) (1 / 2 ^ 512)) ≤ 1 / 2 ^ 250 := by
    refine max_le (by positivity) ?_
    simp only [Gains.counted, Sign.own, caps]
    push_cast; linarith
  cases rel
  · have a := three (Two.Sign.hop13 caps engine X) (Two.Sign.hop14 caps engine proved P X) (Two.Sign.hop15 caps engine proved P X)
      (Sign.chance_nonneg ..) (Key.plain_le caps engine X _ v few)
    have r := Graupel.rejection_le (core := World.rom.nma65 true ((Graupel.toForger caps engine).run X)) ENNReal.toReal_nonneg
      (le_max_left ..) loop
    rw [if_neg nofun, one_mul]
    exact a.trans ((add_le_add_right small _).trans r)
  · have e0 : 0 ≤ (Gains.counted n).freshE 1 (Sign.own caps) caps.tries eCell :=
      (counted_positive n _ _ _ _ (by unfold eCell; positivity)).2.1
    have y := (Release.ending caps engine.toEngine X _ rfl LastMessage.capped (counted_positive n) v few).trans
      (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg e0) _) (add_assoc ..))
    have a := three (Release.hop13 caps engine X) (Release.hop14 caps engine proved P X) (Release.hop15 caps engine proved P X)
      (Sign.chance_nonneg ..) y
    refine a.trans ((add_le_add_right small _).trans (LastMessage.rejection_le
      (mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg) (by have := le_max_left (0 : ℝ); positivity) ?_))
    refine le_trans (add_le_add ?_ (add_le_add loop le_rfl)) (show 1 / 2 ^ 250 + (1 / 2 ^ 250 + 1 / 2 ^ 198) ≤ (1 / 2 ^ 197 : ℝ) by norm_num)
    simp only [Gains.counted, Sign.own, caps, eCell]
    push_cast; linarith
attribute [local irreducible] Leaves in
theorem hinted_late {B : Caller} (few : ∀ i, Leaves Key.Hinted (B i)) (i) :
    Leaves Key.Hinted ((late caps engine).run (freshBlocks B) i) := by
  have a (i) : Leaves Key.Hinted (tableless B i) := by refine Key.leaves_run _ few (fun _ _ h => ?_) i; unfold Leaves; exact h
  have b (i) : Leaves Key.Hinted (freshBlocks B i) := by refine Key.leaves_run _ a (fun _ _ h => ?_) i; unfold Leaves; exact h
  refine Key.leaves_run _ b (fun _ _ h => ?_) i; unfold Leaves; exact h
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 6000 in
theorem chain_of (h10 : Hop10) : Chain := fun rel B n b few top => by
  have b1 : ∀ i, Asks (tableless B i) n := calls_core b
  have b2 : ∀ i, Asks (freshBlocks B i) n := calls_inner b1
  have a := rows rel proved B (Two.Actual.premised caps _ _ _ _ ready)
  have a12 := hop12 caps engine rel _ n fun i => calls_ora (b1 i)
  have a8 := hop8 caps engine rel _ n fun i => calls_ora (b2 i)
  have a9 := hop9 caps engine rel _ n (by decide) b2
  have a10 := h10 caps engine rel _ n b2
  have a13 := hidden_le rel _ (calls_late b2) (hinted_late few) top
  have c : advGenerator rel B = _ := generator_eq (asks_blocks rel B)
  have d : advLock rel B = Centre.advantages (Sign.setup caps engine) ((toLock caps engine rel).run (freshBlocks B)) :=
    sum_congr rfl fun m _ => lock_eq (asks_lock rel B m)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have k : proved.eK ≤ 1 / 2 ^ 1480 := Flood.two_small (k := 1480) 1480 (by norm_num)
  have small : ((n : ℝ) + Sign.own caps) * caps.blocks * (2 * eTau + eName) + (eSmooth + eApart + (n + Sign.own caps) * caps.tries * eCell) +
      2 * ((128 * n + 6 + caps.tries) * caps.tries * Lock.mass) + (n / 2 ^ 256 + n / 2 ^ 960) + 1 / 2 ^ 1480 ≤
      1.25 * (n + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 := by
    simp only [Sign.own, caps, eCell, eTau, eName, eSmooth, eApart, Lock.mass]
    push_cast; linarith
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [machinery, c, d, advForgery]
  rw [← freshBlocks] at a12
  linarith
theorem chain : Chain := chain_of hop10
end Graupel.Falls.Signer
