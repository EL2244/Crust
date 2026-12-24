import Gyre.Async.ReadsOn.Proof
import Gyre.Async.Main
import Fips204.ReadsOn.Main
/-! # Gyre on a log where SampleInBall reads on

The bounds hold for every fixed hash, hence also at `ReadsOn.whole X`. The model has a copy of SampleInBall, which produces the standard's challenge there. -/
namespace Gyre.Async.ReadsOn
open Common Fips204

def Challenge : Prop := ∀ (X : Xof) (b : Bound) (ct : Bytes), ct.length = 48 → ∀ c ∈ Fips204.sampleInBall ml65 X b ct,
  Arith.sampleInBall (ReadsOn.whole X ct) = fun k => (c.get k : Common.Fq)
theorem challenge : Challenge := fun X b ct h c hc => by
  rw [ReadsOn.whole, if_pos h, ← ((ReadsOn.Main.onward _).2 b.ball c hc).2]
  unfold Arith.sampleInBall Common.sampleInBall
  generalize List.ofFn (ReadsOn.onward (X.H ct)) = l
  rfl
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem step : Step L := step_all
theorem lead : Lead L := lead_of Claim.unforgeable
theorem pins : Pins L := pins_all
end Gyre.Async.ReadsOn
