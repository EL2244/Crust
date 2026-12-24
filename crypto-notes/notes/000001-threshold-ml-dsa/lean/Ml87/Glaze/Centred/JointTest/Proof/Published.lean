import Ml87.Glaze.Centred.JointTest.Statement.Published
import Ml87.Glaze.Centred.JointTest.Proof.Ends
import Ml87.Glaze.Common.Ladder.Proof.OracleLaw
import Ml87.Glaze.Common.Tools.Calls
-- A copy of `Ml87.Glaze.JointTest.Proof.Published` for lists of rows, files and three widths.
/-! # The solver of SelfTargetMSIS makes three calls beside those of the forger -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder

theorem joins {K : Type} (B : K → Public → P (Bytes × Sig)) (n : ℕ) (h : ∀ κ k, Law.Calls (fun _ => true) (B κ k) n) : Joins B n :=
  fun known => published.1 (n + 3) _ fun a t => by
    rw [solving, Ladder.sample_bind]
    exact fun κ _ => Ladder.calls_bind (h κ (a, t)) fun ⟨msg, s⟩ =>
      Ladder.calls_bind (n := 3) (m := 0) (Prog.Calls.recompute (k := 1) Prog.Calls.call_one (.of a t) msg s).law fun _ => trivial
theorem endsPublished : EndsPublished := ⟨fun _ => joins, fun T N A q m h => joins _ _ (forgerCalls T N A q m h)⟩
end JointTest.Proof
