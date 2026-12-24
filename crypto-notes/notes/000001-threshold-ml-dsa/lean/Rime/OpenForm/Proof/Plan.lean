import Rime.OpenForm.Statement.Bound
/-! # The steps from the outer game of the open form to the inner game -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Common Common.Hop Rime.Encoding
open Rime.Open (setting signer)
open Model (Face Counts)
variable {ℓ : Line} {W : World ℓ.n}

def Sound (W : World ℓ.n) : Prop :=
  ∀ y c m rnd s, W.identity.sign (W.identity.gen y).2 c m rnd = some s → W.identity.verify (W.identity.gen y).1 c m s
/-- The inner game under the names of Send. -/
def below (Φ : Face (signer ℓ W)) (c : Win) : Game (Keys ℓ W) (Lower ℓ W Φ.Rep) (Forgery (setting ℓ W)) :=
  .on Φ.ν ((raise ((Rime.game (signer ℓ W) c).first ())).via Φ.text)
    (fun | .inl o, s => (·, s) <$> Φ.shown o | .inr y, s => (Rime.answer y.call s).via Φ.text)
    fun f s => (raise ((Rime.game (signer ℓ W) c).last f s)).via Φ.text
def Same : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (Φ : Face (signer ℓ W)) (k : Counts) c (A : Player Φ (Forgery (setting ℓ W))),
  Φ.Steady → Sound W → Covers W k → (game true Φ k False c).chance A ≤ (below Φ c).chance ((down ℓ W Φ.Rep).run A)
def Rare : Prop := ∀ ℓ ∈ lines, ∀ (W : World ℓ.n) (w : Wire (setting ℓ W)), Whole.Wired w "rime/open-65/" →
  ∀ k least c (A : Adversary w) (v : Gains) N, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
    chance (shakes w) k least c A ≤ (game true (shakes w) k least c).chance A + zero W v N
def Least : Prop := ∀ ℓ ∈ lines, ∀ (W : World ℓ.n) (w : Wire (setting ℓ W)) (A : Adversary w), Whole.Wired w "rime/open-65/" →
  (∀ k c, chance (shakes w) k True c A ≤ ∑ h ∈ univ \ W.C, chance (shakes (moveWire h w)) k False c (moved h A)) ∧
  ∀ h, Whole.Wired (moveWire h w) "rime/open-65/" ∧ (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (moved h A)) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (moved h A) N
end Rime.Tie.OpenTie.Outer
