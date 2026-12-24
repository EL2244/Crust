import Rime.Proof.Lemmas.Sampler.SCertFull

/-! # The divergence of one value of the sampler at a given variance: a computable bound -/
namespace Pingo.Scores.Fixed
open Rime Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert

/-- The bound at the order `2¹⁴`, in units of `2⁻²⁶⁴/(2 · 10⁶)`. -/
def priceAt (V : ℕ) : ℕ :=
  16384 * 1007 * (1001 * chiU (S.K.heavy (ladder V 1)).2.1 V + 1000 * 2 ^ 146) + 2000000 * 16384 * 2 ^ 150 +
    2002000 * linOf (ladder V 1).length V * 2 ^ 160

/-- The bound at the variance `p.1` is at most `p.2` units of `2⁻¹³¹`. -/
def Under (p : ℕ × ℕ) : Prop := priceAt p.1 ≤ p.2 * (2000000 * 2 ^ 133)

instance : DecidablePred Under := fun _ => Nat.decLe _ _

end Pingo.Scores.Fixed
