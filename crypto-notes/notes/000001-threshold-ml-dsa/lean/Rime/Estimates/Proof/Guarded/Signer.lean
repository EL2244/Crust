import Rime.Estimates.Model.Signing
/-! # Suites 7 and 11: checks against faults at Offer and Commit

These are checks that an honest value can fail: a handle that repeats or is zero, zero fresh bytes, equal cells in two
attempts, a zero seed and a zero part of a pad. Of these the specification asks only for the test on a repeated handle at Commit. A failed check is a refusal. -/
open Common
noncomputable section
namespace Rime.Estimates
open Classical Finset Function Shared.Games Common
namespace Strict

namespace Masked
open Rime.Estimates.Masked
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W))
/-- An Offer that refuses if the handle is the last one or zero, or if the fresh bytes are zero. -/
def offer (last : Dig) : Z ρ W (Option Dig) := do
  let r ← sample (unif Seed); let u ← Masked.H (.handle r); pure (if u ≠ last ∧ u ≠ 0 ∧ r ≠ 0 then some u else none)
/-- The cells of attempt k. -/
def high (v : Values ρ) (k : Fin ρ.K) : High := encodeHigh (Common.image g.A ((v.nonce k).getD 0))
/-- The cells of the attempts differ, sd is not zero, and no attempt's pad is zero. -/
def Hidden (v : Values ρ) : Prop :=
  Injective (high g v) ∧ v.sd ≠ 0 ∧ ∀ k, (high g v k).wrap + v.pad k ≠ (high g v k).wrap
end Masked

end Strict
end Rime.Estimates
