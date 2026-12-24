import Refine.Freshet.Statement.Prepare.Game
import Refine.Freshet.Statement.Live
/-! # The game from Hello on beside the crate's own verifier and hashes -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Fips204
open Refine.Nilas (IsStandard IsReal)
open Refine.Nilas.Code (Hashed)
open Refine.RangeKeys (Wide candidate)
open Refine.RangeKeys.Spec (cut)
open Refine.Mldsa (used)

/-- The table H is SHAKE256 on the inputs that a verifier hashes, and each seed on which ExpandA ends within the bound of the crate mldsa has the standard's matrix. -/
def Standard [Lock] {Y : Setting} (T : Y.Table) (a : Rho × Mat) : Prop := (∀ x, Hashed x → T (.h x) = real.out x) ∧
  ∀ ρ, ∀ A ∈ expandA ml65 real used (.ofFn ρ), (based Y a).mat ρ = toMat A
/-- **The judge of the game is the crate's verifier** where the table H and the matrices are the standard's. Carded::verify returns, and takes exactly the
finalizations that the judge takes and on whose commitment hash SampleInBall ends within 256 bytes. If the fixed functions are FIPS 204's, each seed has
such a table and matrix. -/
def Judges : Prop := ∀ [Lock] (Y : Setting),
  (∀ (T : Y.Table) a (c : card.Carded) (M fin : Slice U8), Wide → Y.s.Ok → Standard T a → CardedGood Y.s c → Short M.val →
    c.verify M fin ⦃ b => b = true ↔ (cardedOf c).Takes (Accepts T a) (bytes M.val) (bytes fin.val) ∧
      (sampleInBall ml65 real used (cut (bytes fin.val) 48 48)).isSome ⦄) ∧
  (IsStandard real Y.O.toRange.toOracles → ∀ ρ, ∃ (T : Y.Table) (A : Mat), Standard T (ρ, A))
/-- **The crate's bodies fit the game.** Let cSHAKE256 never run out of values below q, and take any ML-KEM that returns, which exists. Then the functions of
the standards with the crate's score have the lengths that Ok asks, and the crate's own bodies answer them. Each setting that meets Ok still meets it with these
as its fixed functions and these bodies as their calls. The calls of the game run on other oracles, and no claim has these bodies answer them. -/
def BodiesFit : Prop := (∃ K : Outer, K.Returns) ∧ ((∀ l x head, {j | candidate (Keccak.cshake256 l x) head j < Common.q}.Infinite) →
  ∀ (K : Outer) Q, K.Returns → ∃ O : Oracles, IsReal O.toRange.toOracles ∧ O.score = rowScore ∧ Runs (made K Q) O ∧
    Refine.RangeKeys.Code.Lengths O.toRange ∧ (∀ w t, O.score w t < 2 ^ 32) ∧
    ∀ [Lock] (Y : Setting), Y.Ok → ∃ X, X O = made K Q ∧ Setting.Ok { Y with O, X })

end Refine.Freshet.Whole
