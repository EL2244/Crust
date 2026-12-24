import Graupel.Proof.IdealKeygen.Opened.Known
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops
/-! # Graupel after the ideal key generation, first online round: from ideal commitments down to the ideal signer -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Finset Function Common.Threshold Real
open Common (Game)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up.Held (forging)
open Graupel.Tamper (Change Free hands handsCall handsOp free_silent free_control free_toHanded given lifted_records seedOf_add)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
/-- No layer sends a step of resharing or a list. -/
theorem avoids (i) : Law.Calls (onBelow (onBelow hands)) ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A)) i) 0 := by
  have a : Free (Tamper.toWide F T N C) (onBelow fun _ => false) (onBelow handsCall) := by
    refine free_silent.passing fun _ _ => ?_; exact ⟨le_rfl, fun _ => trivial⟩
  have b : Free (Tamper.control F T N C) (onBelow handsCall) (onBelow handsOp) := by
    refine (free_control ..).passing fun _ _ => ?_; trivial
  have c : Free (Tamper.toHanded F T N C) (onBelow handsOp) (onBelow hands) := by
    refine (free_toHanded ..).passing fun _ _ => ?_; trivial
  exact (Free.relayed c).run ((Free.relayed b).run ((Free.relayed a).run fun i =>
    Whole.calls_unmarked (by rintro ((_ | _) | _) <;> exact Bool.false_ne_true) (A i))) i
set_option exponentiation.threshold 600 in
theorem middle : Middle := fun E F T N C A tn most few e y pos rare below' => by
  have fits : (rosters E T N C).Fits := ⟨fun _ => Actual.fits _ _ _ E.host _ _ _ tn most few, fun _ => le_rfl, most⟩
  let R := rosters E T N C
  let B := (toWide F T N C).run A
  let B' := (toHanded F T N C).run ((control F T N C).run B)
  have waits := waits_le (C := caps) R (links F T N C) 0 given forging Change.passes Change.low Change.below Choice.low halves below none
    (Change.store E T N C) B
  have agrees := agrees_le (C := caps) R (links F T N C) 0 given forging Change.passes Change.low Change.below Choice.low halves below
    (fair _).1 none (Change.records E T N C) (fun _ _ => rfl)
    (fun _ _ _ h => ⟨fun r name j => (iff_of_eq (congrArg (· = true) Option.isSome_map)).trans (h.1 r name j), h.2⟩)
    (fun _ _ _ m => (low_facts m).1) B
  have freshly := fresh_le (C := caps) R 0 given forging Change.passes Change.low Choice.low halves (Prod.map bare id)
    (fun d κ s => (s.1, d.records E T N C κ s.2)) B'
  have relays := relayed_le (C := caps) R 0 forging Change.passes Change.low (Change.records E T N C) (·.disks E T N C 0) Change.below
    Choice.low halves below fits none (fun _ _ => rfl) (fun _ _ => rfl) lifted_records
    (fun _ _ _ m => ⟨(low_facts m).1, congrArg (setup E T N C).secret (low_facts m).2.1⟩) B' (avoids F T N C A)
  have five := five_le (C := caps) R 0 forging Change.passes Change.low Choice.low halves fits le_rfl pos rare ((toHeld E T N C).run B')
  have known := known_le (C := caps) R 0 forging Change.passes Change.low Change.below Choice.low halves below Change.shift
    Tamper.shifted fits le_rfl none (fun _ _ => rfl)
    (fun d κ => congrArg (Prod.mk (d.gamma.move κ.k)) (seedOf_add κ.x d.seed).symm) (fun _ _ h => h)
    (fun _ _ _ m => ⟨(low_facts m).1, fun h => (low_facts m).2.2.1.trans (h.trans ((low_facts m).1 ▸ rfl))⟩) ((toHeld E T N C).run B')
  dsimp only at waits agrees freshly relays five known
  refine waits.trans <| (Up.Pad.uniform (Wide.pads _ (links F T N C))
    (fun x y e => Wide.names engine _ _ x y (congrArg Prod.snd e)) _).trans <| agrees.trans <|
      (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| freshly.trans <| relays.trans <| five.trans <| (add_comm _ _).trans_le <|
        add_le_add_right ((Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) N 0 (2 ^ caps.bits) 4096 _ most
          (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl).trans (rpow_le_rpow
            (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..)) (mul_le_mul_of_nonneg_left (known.trans ?_) (exp_pos _).le)
            (by norm_num))) _
  exact below'
end Graupel.IdealKeygen.Opened
