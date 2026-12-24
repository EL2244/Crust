import Graupel.Adaptive.Keygen.Statement.ManyRuns
import Graupel.Adaptive.Keygen.Witness.ManyRoundsSpec
/-! # Many key generations with secret tags: the game can be won, and a look between honest parties is refused

The coordinator of ManyRoundsSpec reads no tag by a look, so with no shown name it wins here as it does there, with the limits that
ManyRoundsSpec states. It plays one session, all tags on its path are 0, and a guess would win as well. No claim shows that the cap
plays a part once tags are public. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns.Control
open Classical Finset Function Common Common.Threshold
/-- **A store is reached and the narrowed game is won**, with fewer than T falls from round 24 on. -/
def Won : Prop := ∀ T N (J : Rounds.Joint N) (E : Evaluator) (F : Primitives E) c n Q when msg, 2 ≤ T → T ≤ N → N ≤ 128 → 1 ≤ n → 1 ≤ Q →
  (∀ j, when j ≠ 23 ∧ when j ≠ 30) → #(Wire.Control.falling N when) < T → 0 < forge T J (fun _ => True) F c n Q
    (narrowed T J F (fun _ => False) (ManyRounds.Control.embedded T J F (fun _ => .inl 0) (Rounds.Control.forging T J F when 21 msg)))
/-- With no shown name, a first look at a tag does not reach the game. -/
def Refused : Prop := ∀ T N (J : Rounds.Joint N) (E : Evaluator) (F : Primitives E) z (f : Option (Option Key) → Rounds.Nonces N × Forgery types) s,
  narrowed T J F (fun _ => False) (fun _ => f <$> call (R := Move.Ans T J F) (.early (.look z))) s = pure (f (some none))
def Claims : Prop := Won ∧ Refused
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns.Control
