import JointTest.Statement.Published
import JointTest.Main
import Common.Ladder.Proof.OnSupport
import Common.Tools.Calls
/-! # The solver of SelfTargetMSIS makes three calls beside those of the forger -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder

theorem joins {K : Type} (B : K → Public → P (Bytes × Sig)) (n : ℕ) (h : ∀ κ k, Law.Calls (fun _ => true) (B κ k) n) : Joins B n :=
  fun known => publishedOnSupport.1 (n + 3) _ fun a t => by
    rw [solving, Ladder.sample_bind]
    exact fun κ _ => Hop.calls_add (h κ (a, t)) fun ⟨msg, s⟩ =>
      Hop.calls_add (n := 3) (m := 0) (Prog.Calls.recompute (k := 1) Prog.Calls.call_one (.of a t) msg s).law fun _ => trivial
theorem endsPublished : EndsPublished := ⟨fun _ => joins, fun T N A q m h => joins _ _ (forgerCalls T N A q m h)⟩
end JointTest.Proof
