import Refine.Rime.Statement.Adaptive
import Rime.AdaptiveNumbers.Statement
/-! # The adaptive bound with numbers, for the code

The right sides are those of Rime/AdaptiveNumbers/Statement.lean, for the adversary behind the front and twice its messages. The game and its limits
are those of Statement/Adaptive and Statement/Bound. Bound sessions are outside. -/
noncomputable section
namespace Rime.Tie.Adaptive
variable [Form]
open Classical Finset Common
open Model.Adaptive (Guess pairs)
open AdaptiveNumbers (guessTerms guessed factor written Hard)
/-- The sum over the guesses, and the factor written out at bounds x, y and a on the advantages. -/
def Numbers : Prop := EachGame fun φ ρ κ code weak => ∀ (k : Model.Counts) fewest δ d
  (U : ∀ cs, PieceSet (Model.setting ρ (Model.recast (φ.world κ) cs))) (i : Guess ρ → Fin ρ.n), Capped (φ.world κ) → GivesUp (φ.world κ) δ →
  (∀ cs ∈ pairs (φ.world κ) ρ.t fewest weak,
    Premises (W := Model.recast (φ.world κ) cs) (U cs) (i cs) (Model.Adaptive.Moves.wire cs (wire φ κ)) k) →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM → let ε := AdaptiveNumbers.unit ρ qH (2 * qM)
    chance code ρ.t k fewest weak A ≤ ∑ cs ∈ pairs (φ.world κ) ρ.t fewest weak,
      guessTerms (W := Model.recast (φ.world κ) cs) weak (U cs) (i cs) δ d (guessed (w := wire φ κ) cs (toModel A)) ε (2 * qM) ∧
    (ρ.dist = .uniform ∨ ρ.t < ρ.n → ∀ x y a, (∀ cs ∈ pairs (φ.world κ) ρ.t fewest weak,
      Hard (W := Model.recast (φ.world κ) cs) weak (U cs) (i cs) d (guessed (w := wire φ κ) cs (toModel A)) x y a) →
      chance code ρ.t k fewest weak A ≤ factor ρ.n ρ.t (decide fewest) weak * written ρ weak κ.qG κ.qRun (2 * qM) ε δ x y a)
/-- The sum with named rnd, which takes no premise on giving up. -/
def NumbersNamedRnd : Prop := EachGame fun φ ρ κ code weak => ∀ (k : Model.Counts) fewest
  (U : ∀ cs, PieceSet (Model.setting ρ (Model.recast (φ.world κ) cs))) (i : Guess ρ → Fin ρ.n), Capped (φ.world κ) →
  (∀ cs ∈ pairs (φ.world κ) ρ.t fewest weak,
    Premises (W := Model.recast (φ.world κ) cs) (U cs) (i cs) (Model.Adaptive.Moves.wire cs (wire φ κ)) k) →
  ∀ A qH qM, (∀ vk, Law.Calls Sum.isLeft (A vk) qH) → Sends Sum.isLeft A qM →
    chance code ρ.t k fewest weak A ≤ ∑ cs ∈ pairs (φ.world κ) ρ.t fewest weak, AdaptiveNumbers.namedTerms (W := Model.recast (φ.world κ) cs) weak (U cs) (i cs)
      (guessed (w := wire φ κ) cs (toModel A)) (AdaptiveNumbers.unit ρ qH (2 * qM))
omit [Form] in
def WithNumbers : Prop := ∀ [Form], Form.bound = false → Numbers ∧ NumbersNamedRnd
end Rime.Tie.Adaptive
