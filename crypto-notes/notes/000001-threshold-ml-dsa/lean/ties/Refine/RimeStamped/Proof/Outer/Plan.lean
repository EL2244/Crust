import Refine.RimeStamped.Statement.OuterBound
import Rime.Mldsa87.Statement.Claims
/-! # The steps from the outer game of the stamped form to the inner game -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Finset Function Shared.Games Common Common.Hop Rime.Mldsa87.Encoding
variable {ρ : Row} {W : World ρ.n}

abbrev strict : Tests := ⟨true, true⟩
abbrev Wired (w : Wire (setting ρ W)) : Prop := Whole.Wired w 10 "rime/stamped-87/"
def Sound (W : World ρ.n) : Prop :=
  ∀ y c m rnd s, W.identity.sign (W.identity.gen y).2 c m rnd = some s → W.identity.verify (W.identity.gen y).1 c m s
/-- The judge of the inner game for each win. -/
def ending (ρ : Row) (W : World ρ.n) (pair : Bool) : Whole.Last (signer ρ W) :=
  if pair then Joined.pairLast _ else (Mldsa87.game (signer ρ W) .released).last
/-- The inner game under the names of Send. -/
def below (Φ : Face (signer ρ W)) (l : Whole.Last (signer ρ W)) : Game (Keys ρ W) (Lower ρ W Φ.Rep) (Forgery (setting ρ W)) :=
  .on Φ.ν ((raise ((Mldsa87.game (signer ρ W) .weak).first ())).via Φ.text)
    (fun | .inl o, s => (·, s) <$> Φ.shown o | .inr y, s => (Mldsa87.answer y.call s).via Φ.text)
    fun f s => (raise (l f s)).via Φ.text
/-- The calls of the hashes that one step of a session makes. -/
def Works (W : World ρ.n) : Prop := ∀ g a r x l, Law.Calls (fun _ => true) ((signer ρ W).step g a r x l) (Keygen.signerWork ρ)
end Rime.Mldsa87.StampedTie.Model
