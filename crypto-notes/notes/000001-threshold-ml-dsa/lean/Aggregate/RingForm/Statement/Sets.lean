import Aggregate.RingForm.Statement
import Aggregate.RandomSet.Statement.OnDemand
/-! # The ring form with a random set of planted addresses -/
noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop.KeyLists Aggregate.Form Aggregate.Lazy Digest.Family
open Fips204 (real)
open Aggregate.Built (onRequest)

/-- **The scheme meets the premises of the random set.** Each digest of the family on streams is local, which is one premise of
`RandomSet.Meaning`, and a digest of this scheme covers at most 4,080 addresses. -/
def Covers : Prop := (∀ p (S : Streams.Source (KeyMatrix p)) (Place : Type) [Fintype Place], RandomSet.Local (Streams.digest S Place)) ∧
  ∀ F b S, RandomSet.Covers (form F b S) addr 4080
/-- **The random set,** with salts on request: ring-LWE on demand and the inner game on sets are paid `loss` times. -/
def SetOnDemand : Prop := ∀ F₀ sol, sol.Ok → ∀ b U n coin (B : Reader (form (closed F₀ sol) b onRequest) U),
  Hashes B.whole n → 0 < RandomSet.rate coin → RandomSet.rate coin < 1 →
  let P := Streams.pointwise source Addr
  let loss := RandomSet.loss (RandomSet.rate coin) 4080 U
  advantage B.whole.machine ≤ Aggregate.Outer.error n + loss *
      (Lazy.lwe _ (Lazy.mix (ring 4096) 0 (Streams.written source (RandomSet.OnDemand.tester P named B addr coin))) +
        RandomSet.inner (RandomSet.OnDemand.player named B addr coin)) +
    loss * RandomSet.rate coin * ∑ u, (mldsa65 real b).euf .closed (RandomSet.OnDemand.forger P named B addr coin u)
end Aggregate.RingForm
