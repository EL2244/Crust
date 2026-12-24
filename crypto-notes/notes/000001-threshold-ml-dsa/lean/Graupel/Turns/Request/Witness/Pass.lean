import Graupel.Turns.Request.Proof.Release
import Graupel.Turns.Request.Witness.Claims
import Graupel.Turns.Request.Witness.PassSpec
import Graupel.Witness.Release.Bit
/-! # Graupel on request: the controls at a pass, from those at a true release -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {t : Task} {I : Finset Attempt} {msg : Bytes}
theorem passLater : PassLater := fun E F T N C A =>
  ((transfers_hold E F T N C).1 _ A).trans_le ((laterStill E F T N C _).trans_eq (pass_relay C A).symm)
variable (F T N t I msg) in
/-- The forger of afterLocks, in Graupel's game. -/
abbrev lying (lie : Fin P4 → Fin P4) : Adversary F T N := fun i =>
  stopped F T N lie i.1.pk t I msg t.signers >>= fun _ => breaker F T N i.1.pk msg
theorem pass_silent (lie) : forgePass F T N C (afterLocks F T N t I msg lie) = Release.forge F T N C (lying F T N t I msg lie) := by
  refine (pass_recalled ⟨fun _ _ _ => [], fun y _ => read y⟩ (J := fun _ _ => True) (f := blank) trivial
    (fun _ _ _ _ _ _ => ⟨rfl, trivial⟩) C (lying F T N t I msg lie)).trans ?_
  simp only [via_bind, stopped_blank, breaker_blank]
theorem locks_silent (lie) : forge F T N .answered C (afterLocks F T N t I msg lie) =
    Graupel.forge F T N .answered C (lying F T N t I msg lie) := by
  refine (success_relay (blind_goal _) ..).trans ((relay_silent ..).trans ?_)
  simp only [via_bind, stopped_blank, breaker_blank]; rfl
theorem passFalse : PassFalse := fun E F T N C t I msg a b c d e p =>
  (falseValue E F T N C t I msg a b c d e p).imp fun _ h => h.trans_eq (pass_silent ..).symm
theorem passOften : PassOften := excusesOften.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, fun hash T N C t I msg a b c d e f =>
  (h.2.2.2 hash T N C t I msg a b c d e f).imp fun _ u => (pass_silent ..).trans_le u⟩
theorem passGap : PassGap := fun E F T N C t I msg few many good any has ε one small most pos right alike passes => by
  intro δ
  have often := bitOften E F T N C t I msg few many good any has ε one small most pos right alike passes
  have counts := (bitCounts E F T N C t I msg few many good any has ε most pos right alike passes).1
  refine ⟨fun lie => (locks_silent lie).trans_le ((Control.answered E F T N C t I msg few many good any has passes lie).trans
    (sub_le_sub_left often _)), ?_⟩
  rw [locks_silent, pass_silent]
  refine le_trans (add_le_add_right ?_ _) (late_gap id few many good any has passes)
  exact le_trans (by unfold δ; ring_nf; rfl) ((sub_le_sub_right often _).trans counts)
end Graupel.OnRequest
