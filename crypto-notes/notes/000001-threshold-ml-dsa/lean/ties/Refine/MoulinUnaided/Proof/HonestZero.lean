import Refine.MoulinUnaided.Proof.Picked
import Refine.MoulinUnaided.Statement.Signing
import Moulin.Witness.Test
import Common.Tools.Norm
import Common.Tools.RingRot
/-! # With the key and all shares 0, an attempt gives a signature -/
noncomputable section
namespace Refine.MoulinUnaided.Wire.Run.Zero
open Common _root_.Moulin _root_.MoulinUnaided Finset Classical

theorem lift_zero {n} (Λ : ℕ) : liftVec Λ (0 : Vec n Fp) 0 = 0 := funext fun _ => by simp [liftVec, Moulin.lift, roundDiv, Moulin.P]
theorem phase_zero : phase 0 = 0 := funext fun _ => by simp [phase, q]
theorem zero_app (v : Vec 5 Fq) : Mat.app 0 v = 0 := funext fun _ => by simp [Mat.app, ringMul]
theorem digits_zero (k j) : bucket (offsetBy 0 (Moulin.unpack 0 + pubDigits k 0 0) j) = 0 := by
  have c (i) : column 0 i = 0 := rfl
  have u : Moulin.unpack 0 = 0 := funext fun _ => by simp [Moulin.unpack]
  simp only [offsetBy, pubDigits, c, u, rot, scale_zero, zero_app, Prod.snd_zero, lift_zero, add_zero, phase_zero]
  funext i
  show (((0 + 512 : ZMod (2 ^ 14)).val / 1024 : ℕ) : ZMod 16) = 0
  rw [zero_add, show (512 : ZMod (2 ^ 14)).val = 512 from ZMod.val_natCast_of_lt (a := 512) (by norm_num)]; rfl
theorem offset_small (j) : size (centred (offsetVec j)) ≤ 2 := by
  have one (g i) : size (centred (rot g (unitAt i))) ≤ 1 := size_le_iff.2 fun n => by
    have one : (1 : Fq).valMinAbs.natAbs ≤ 1 := by decide
    rw [centred, Negacyclic.rot_apply]
    simp only [unitAt]
    split_ifs <;> simp only [neg_zero, ZMod.valMinAbs_zero, ZMod.natAbs_valMinAbs_neg, one, Int.natAbs_zero, zero_le]
  exact (size_add _ _).trans (add_le_add (one _ _) (one _ _))
theorem picked (A mu w) : Gives (fun _ => Moulin.Witness.answer) (pick call A mu w)
    (some ⟨ranked A w 0, take 48 Moulin.Witness.answer, sampleInBall Moulin.Witness.answer⟩) := by
  have := gives_pick (H := fun _ => Moulin.Witness.answer) A mu w
  have first (c : Poly) (h : Filter c) : firstPassing (fun _ => c) = some 0 := by
    rw [firstPassing, List.finRange_succ]; exact List.find?_cons_of_pos (decide_eq_true h)
  have passes : Filter (sampleInBall Moulin.Witness.answer) := by
    have := Moulin.Witness.challenge.2.2
    rwa [Moulin.Witness.challenge_val, ← Moulin.Witness.ball] at this
  rwa [first _ passes] at this
set_option maxRecDepth 4000 in
theorem signs (k : Size) (msg) : ∃ s, Gives (fun _ => Moulin.Witness.answer) (assemble call ⟨0, 0, 0⟩ msg
    ⟨ranked 0 (Moulin.unpack 0 + pubDigits k 0 0) 0, take 48 Moulin.Witness.answer, sampleInBall Moulin.Witness.answer⟩ 0 (pubDigits k 0 0) 0 0) (some s) := by
  let y : Sig := ⟨take 48 Moulin.Witness.answer, reduce 0 + 0 + offsetVec (ranked 0 (Moulin.unpack 0 + pubDigits k 0 0) 0), 0⟩
  have rec' (c z) : recomputed ⟨0, 0, 0⟩ c z = 0 := by
    rw [recomputed, zero_app, show scaleUp 0 = 0 from funext fun _ => by simp [scaleUp], scale_zero, sub_zero]
  have hints (c z) : hintsFor ⟨0, 0, 0⟩ c z 0 = 0 := funext fun i => by
    rw [hintsFor, rec']; exact decide_eq_false (not_not.2 (show useHint false 0 = 0 by decide))
  have ok : Gives (fun _ => Moulin.Witness.answer) (accepts call 55 ⟨0, 0, 0⟩ msg y) True := by
    have g := Gives.bind (H := fun _ => Moulin.Witness.answer) (f := fun b => pure (b ∧ weight y.h ≤ 55)) (p := verify call ⟨0, 0, 0⟩ msg y)
      (Gives.bind (Gives.bind (Gives.bind (.call _) (Gives.bind (.call _) (.pure _))) (Gives.bind (.call _) (.pure _)))
        (Gives.bind (.call _) (.pure _))) (.pure _)
    refine Eq.subst (motive := Gives _ _) (eq_true ⟨⟨?_, rfl⟩, by simp [y, weight]⟩) g
    have z : y.z = offsetVec (ranked 0 (Moulin.unpack 0 + pubDigits k 0 0) 0) := by
      simp only [y, add_zero, show reduce 0 = 0 from funext fun _ => by simp [reduce], zero_add]
    show size (centred y.z) < _
    exact z ▸ (offset_small _).trans_lt (by norm_num)
  refine ⟨y, ?_⟩
  unfold assemble
  simp only [digits_zero, hints]
  exact ok.bind (by rw [if_pos trivial]; exact .pure _)
end Refine.MoulinUnaided.Wire.Run.Zero
