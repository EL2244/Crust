import Refine.GraupelReshare.Statement.Unforgeable
import Graupel.Reshare.Refused.Statement.Forecast
/-! # The crates graupel and graupel-reshare: the bounds when a refused request to reshare counts for nothing

A machine on the crates' calls that refuses a request to reshare gives no reply and keeps its state, and one that takes it
up replies with bytes. The game of Statement/Game logs both, so one refused request beside t - 1 corrupt members makes the
key count as lost. Here the win is read on the log without the requests that got no reply (Common/Threshold/Refused). The
bounds are those of Unforgeable. The relay first turns the adversary into one on the model's game, and the sieve of
Graupel/Reshare/Refused then answers the requests that the model's machines refuse. A request that was taken up counts as
before, so the key is still lost once such requests and the corrupt members reach the threshold toward a committee of the
line with at least its threshold of corrupt machines. The sieve's forecast is printed in Forecast there. It follows the
name of each machine's share by a few hashes of public messages. As written it replays the log for each request, up to
2 ^ 33 M hashes for M messages, and a table of names makes this a few hashes for each message. No claim counts this work.
A greeting in round 1 already counts as taking a request up. A refused request still uses its run number and counts toward
the cap of 2 ^ 32 requests. The adversary behind the sieve keeps the counts qH and M (Carried and Refused.counts). No other bound of the folder is restated. -/
noncomputable section
namespace Refine.GraupelReshare.Refused
open Common Common.Threshold _root_.Graupel Graupel.Reshare MeasureTheory
variable (D : Deployment)
/-- The stricter chance of a forgery on the crates' calls, when the oracles are the table W. -/
def strictAt (moment : Moment) (C : Finset (Seat D.L)) (A : D.Attacker) (W : Tables) : ℝ :=
  (D.modelWith (D.step W)).adv (.fixed W) C ((D.goal (D.step W) moment).heeded none) fun v => (A v).via (D.pass (D.step W))
/-- The relayed adversary behind the model's sieve. -/
def behind (C : Finset (Seat D.L)) (A : D.Attacker) : Reshare.Adversary (kem := D.M.kem) D.F :=
  ((Reshare.model (kem := D.M.kem) D.F).sieve (Reshare.Refused.refusal (kem := D.M.kem) D.F) C).run (D.relay A)
/-- No reply is the machines' refusal. On a request to reshare a machine gives no reply and keeps its state, or it replies
with bytes, and then the request names its key and two committees of the line. So the requests that stay in the log
name no committee off the line. This is a fact on the caller of Statement/Game, which tests the request against the line
before any call and reads a failed call as a refusal. A deployment must make this test, and Remains rests on it. -/
def Refuses : Prop := ∀ (D : Deployment) W s r h new aux seed m, let y := D.step W s r (.inl (.reshare h new aux)) seed m
  y = ((none, []), m) ∨ (∃ b, y.1 = (some b, [])) ∧
    ∃ old next, h = ⟨m.sign.table.pk, Reshare.committee old⟩ ∧ new = Reshare.committee next
/-- What is left of the loss. At the end of each play, if each committee of the line has fewer corrupt machines than its
threshold, the key is protected on the shorter log, whatever was commanded. The win is at least the win as it stands. -/
def Remains : Prop := ∀ (D : Deployment) W C, let M := D.modelWith (D.step W)
  (∀ (α : Type) (A : Threshold.Adversary (D.schemeWith (D.step W)) α), Leaves (fun r =>
    (∀ p, M.Fit r.2.log ⟨r.2.log.pub.1.pk, Reshare.committee p⟩) →
      M.Protects (r.2.log.heeded none) true ⟨r.2.log.pub.1.pk, Reshare.committee 0⟩) (M.play C A)) ∧
  ∀ moment A, D.forgeAt moment C A W ≤ strictAt D moment C A W
/-- The stricter chance lies below g, and the mean of g over tables keeps the bound, at both moments. -/
def Unforgeable : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset (Seat D.L)) (ε : ℝ) (A : D.Attacker) (qH M : ℕ),
  Fits C → 0 ≤ ε → D.E.Correct ε → (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  ∃ g : Tables → ℝ, Integrable g tables ∧ (∀ W, strictAt D moment C A W ≤ g W) ∧
    ∫ W, g W ∂tables ≤ boundAt (kem := D.M.kem) D.F C ε qH M (behind D C A) moment
end Refine.GraupelReshare.Refused
