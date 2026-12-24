import Processor.Game
import Orc.OctetsDef
import Orc.Subst
import Lang.EraseDef
import Quant.Complex
/-! Adversaries with complex amplitudes are covered by those with rational amplitudes, in each game on machine code. -/
namespace MlDsa.Amplitudes.Games
open Skel Skel.Q Skel.QL Classical Processor
open Problems (Y)
open Sig.Real (ofRat)
theorem wins_odds {C R W F : Type} (st : W → C → Orc (R × W)) (w : W) (J : F → W → Orc Bool) (A : Prog C R F) :
    Processor.wins st w J A = Amplitudes.odds st w J A := by
  have e : ∀ i j : DecidableEq XQ, (@lazy _ _ i (FinSum.univ Y)) = @lazy _ _ j (FinSum.univ Y) := fun i j => by
    cases Subsingleton.elim i j; rfl
  unfold Processor.wins Amplitudes.odds
  rw [e _ (fun a b => Classical.propDecidable (a = b))]
/-- **Complex amplitudes**, for each game of the form wins. -/
theorem complex {C R W F : Type} (st : W → C → Orc (R × W)) (w : W) (J : F → W → Orc Bool)
    (l : Prog XQ Y (XQ → Y) → Prog C R (XQ → Y)) {G : Reg XQ Y} (T : CP G C R F) (hT : Quant.PlainC T) {t : Rat} (ht : 0 < t) :
    let B := approx T.real t
    Quant.Plain B ∧ (∀ c cq n, T.Budget c cq n → B.Budget c cq n) ∧
      Amplitudes.oddsC st w J l T ≤ ofRat (Processor.wins st w J (B.den l)) + ofRat t := by
  obtain ⟨a, b, c, -⟩ := Amplitudes.complex st w J l T hT ht
  exact ⟨a, b, by rw [wins_odds]; exact c⟩
end MlDsa.Amplitudes.Games
