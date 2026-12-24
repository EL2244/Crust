import Refine.GraupelReshare.Proof.Sha
import Refine.GraupelReshare.Kmac
import Refine.GraupelReshare.Witness.GameJoint
import Refine.Graupel.Sha
/-! # The crates graupel and graupel-reshare: the term on collisions at SHA3-512 -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.GraupelReshare.Sha
open Classical Finset Common _root_.Graupel Graupel.Reshare
open Refine.Graupel.Sha (named named_alike named_right circuit returns same eval_eq blocks written written_length written_inj)
open Refine.Graupel.Witness (reading)
theorem joined : Joined := fun D W τ s moment C ε A qH m _ std own hn hC hε hE hA =>
  have ⟨_, _, _, a, b⟩ := Main.carried D moment C A
  (Main.unforgeable D moment C ε A qH m hC hε hE hA).imp fun _ u => ⟨u.1, u.2.1, u.2.2.trans (Kmac.moved D.M D.F C moment _ ε own hn
    (fun v => ⟨(a qH (fun v => (hA v).1) v).law, (b m (fun v => (hA v).2) v).law⟩)
    (step _ _ D.M D.F C _ W τ s std (fun r => ⟨(D.sizes r).2.1.trans (D.sizes r).2.2, (D.sizes r).2.2⟩) D.short).1)⟩
/-- The law on blocks reads the hash alone. -/
def rebase {E : Evaluator} {h p p'} (W : Graupel.Sha.Blocks (E := E) ⟨h, p⟩) : Graupel.Sha.Blocks (E := E) ⟨h, p'⟩ :=
  ⟨W.words, W.bounds, W.short, W.fixes, W.digest⟩
set_option maxRecDepth 20000 in
theorem met : Met := by
  obtain ⟨E, -, alike, passes, correct⟩ := _root_.Graupel.Evaluator.witnesses.2.1
  have both : (Graupel.Witness.Joint.copy (named E)).Correct (2 ^ (-130.91 : ℝ)) ∧ (Graupel.Witness.Joint.copy (named E)).Passes := ⟨le_trans
    (MeasureTheory.OuterMeasure.mono _ fun κ h r => h (Graupel.Witness.Joint.right (named E) (named_alike E) (named_right alike r))) correct,
    fun t => (passes t).imp fun a h => by rwa [Graupel.Witness.Joint.eval_eq, Graupel.Witness.Joint.passes_iff]⟩
  rw [← same E written] at both
  have W := blocks (circuit E written) id (fun b => written b.2) _ (eval_eq E written) (fun _ => written_length _) (fun _ _ _ => written_inj) fun _ _ => rfl
  obtain ⟨a, b, ⟨τ, c, -, d⟩, -⟩ := Witness.standard (circuit E written) id (returns E written)
  refine ⟨Witness.deploymentOf (circuit E written) id (returns E written), τ, ⟨rebase W⟩,
    ⟨a, c, d⟩, b, both.1, both.2, ?_, fun _ => ?_⟩
  · refine lt_of_le_of_lt (card_le_card (t := {2}) fun j hj => ?_) (show #{(2 : Party)} < 2 by simp)
    simpa [bad] using hj
  · exact show 0 < 2 ∧ 2 ≤ 3 ∧ 3 ≤ 128 by decide
end Refine.GraupelReshare.Sha
