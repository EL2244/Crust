import Gyre.Party.Statement.Claim
import Gyre.Party.Bridge.Proof.Encodes
/-! # The claim on bytes from its layers -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators

/-- The party on bytes is unforgeable, from the drawn secrets, the translator, its counts and the claim on typed inputs. -/
theorem joins (hS : Drawn.Seeds) (hT : Translates) (hC : Counts) (hU : Gyre.Keyed.Typed.Unforgeable) (hE : Function.Injective enc) :
    Unforgeable := by
  rintro p κ H E Ends enc₀ 𝒜 NG N Q a F G L ⟨h₀, hp, hc, hT2, hr, hs, hb, h64, hQ, ha, hL⟩
  have s1 := hS p κ H E Ends false NG N 𝒜 Q a (by have := hp.1; omega) h64 fun k => ⟨(hb k).1, (hb k).2.1⟩
  have s2 := hT p κ H E Ends 𝒜 NG N Q a F G hp hc hs hb
  have s3 := hU p (prims κ) enc enc₀ (mat E) H E (translator κ false H E Ends 𝒜) NG N (callsOf p Q a F) (movesOf p a G) L hp hT2 hr hE h₀
    (hC p κ H E Ends 𝒜 Q a F G hp hb).1 hQ ha hL
  unfold bound
  dsimp only at s3 ⊢
  linarith
/-- The same, with the encoding of signed texts shown one to one. -/
theorem unforgeable_of (hS : Drawn.Seeds) (hT : Translates) (hC : Counts) (hU : Gyre.Keyed.Typed.Unforgeable) : Unforgeable :=
  joins hS hT hC hU enc_injective
end Gyre.Party.Bridge
