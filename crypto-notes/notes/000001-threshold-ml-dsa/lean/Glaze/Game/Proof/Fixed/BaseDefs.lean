import Rime.Proof.Lemmas.Sampler.SCertFull

/-! # The divergence of one value of the sampler at a variance that is a fraction: a computable bound -/
namespace Glaze.Game.Fixed
open Rime Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert

/-- The bound at the order `2¹⁴` and the variance `a/b`, in units of `2⁻²⁶⁴/(2 · 10⁶)`. -/
def boundAt (a b : ℕ) : ℕ :=
  16384 * 1007 * (1001 * chiU (S.K.heavy (ladder a b)).2.1 (a / b) + 1000 * 2 ^ 146) + 2000000 * 16384 * 2 ^ 150 +
    2002000 * linOf (ladder a b).length (a / b + 1) * 2 ^ 160

/-- The bound at the variance `p.1` is at most `p.2` units of `2⁻¹³¹`. -/
def Under (p : (ℕ × ℕ) × ℕ) : Prop := boundAt p.1.1 p.1.2 ≤ p.2 * (2000000 * 2 ^ 133)

instance : DecidablePred Under := fun _ => Nat.decLe _ _

end Glaze.Game.Fixed
