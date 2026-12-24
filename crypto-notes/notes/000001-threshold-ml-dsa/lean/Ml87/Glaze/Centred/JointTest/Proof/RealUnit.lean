import Ml87.Glaze.Centred.JointTest.Proof.RealMid
import Ml87.Glaze.Centred.JointTest.Proof.RealTail
import Ml87.Glaze.Centred.JointTest.Proof.RealFail
-- A copy of `Glaze.Centred.JointTest.Proof.RealUnit` at the constants of ML-DSA-87.
/-! # One attempt of the game against the middle host, and two rare events -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Test Units
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {n : Figures} (meets : T.Meets good n) {κ : T.Known} {k : Key} (hk : good κ k)
  (ball : Dig → Out)
include meets hk
/-- The moment on replies with no mark, with the charge `M` at a release. -/
theorem real_mid (u : Prog T.Act Act.Full Unit) (_hu : NoDraw u) :
    value (T.realUnit κ k ball) (T.midUnit κ k ball) (fun _ r => ¬ r.2.2) (fun x r => x.Released r.1) n.α (.ofReal n.M) u
      (point none) (point none) ≤ .ofReal (n.Z * n.k ^ n.h) ^ n.α :=
  View.mid_le meets hk u
/-- A release outside the safe case is rare. -/
theorem real_tail (u : Prog T.Act Act.Full Unit) :
    faulty (T.realUnit κ k ball) (fun _ r => ¬ r.2.2) u none ≤ .ofReal (n.k ^ n.h * n.tail) :=
  View.tail_le meets hk u
/-- The watched signer rarely fails at the pick. -/
theorem real_pick {ε : ℝ} (fails : ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
      (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal n.k * inside w * φ tw c) ∧
      mean (T.toss A) (fun ω => φ (T.twist A ω) c) ≤ .ofReal ε) (u : Prog T.Act Act.Full Unit) :
    mean (lawWith (T.realUnit κ k ball) u none) (fun r => ind (∃ z, r.2 = some z ∧ z.FailedAtPick)) ≤ .ofReal (n.k ^ 2 * ε) :=
  View.pick_le meets hk fails u
end JointTest.Proof
