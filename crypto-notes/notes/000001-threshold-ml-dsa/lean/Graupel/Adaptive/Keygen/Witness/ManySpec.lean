import Graupel.Adaptive.Keygen.Statement.Many
import Graupel.Adaptive.Keygen.Witness.NetSpec
/-! # Many key generations: the game holds that of one session, and it can be won

An adversary of Network that corrupts no party wins at least as often in the game with many sessions, where it moves in the
first one. So the relay of Witness/NetSpec reaches a store there too. A fall is served in each session by the code of Game. No
claim plays a run with falls or with a second session to a store. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many.Control
open Classical Finset Function Common Common.Threshold
variable (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E)

def move (x : Move T N F) : Prog (Move T N F) (Move.Ans T N D F) (x.Ans T N D F) := call x
/-- The moves of Network as moves of this game. -/
def lifted : (x : Net.Move T N F) → Prog (Move T N F) (Move.Ans T N D F) (x.Ans T N D F)
  | .base (.move (.oracle z)) => move T N D F (.ask (.inl z))
  | .base (.move x) => (·.getD (refusal T N F x)) <$> move T N D F (.within 0 (.move x))
  | .base (.stream z) => move T N D F (.ask (.inr z))
  | .base (.reply i r O u) => Option.join <$> move T N D F (.within 0 (.reply i r O u))
  | .base (.fall _) => pure none
  | .start j => move T N D F (.start j)
  | .reply j i r x => move T N D F (.reply j i r x)
  | .coin e d => move T N D F (.coin e d)
  | .pass d => (fun _ => ()) <$> move T N D F (.pass d)
  | .tape j => move T N D F (.tape j)
def embedded (A : Net.Adversary T N D F) : Adversary T N D F := fun s => (0, ·) <$> (A s).via (lifted T N D F)
def isFall : Net.Move T N F → Bool | .base (.fall _) => true | _ => false
/-- **The game holds that of Network** for adversaries with no fall. -/
def Holds : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Net.Adversary T N D F),
  (∀ s, Law.Calls (isFall T N F) (A s) 0) → Net.forge T N loads D F c n A ≤ forge T N loads D F c n (embedded T N D F A)
/-- **A store is reached and the game is won**, with no test on loading. -/
def Won : Prop := Net.Control.Each fun T N D _ F c n => ∀ msg,
  0 < forge T N (fun _ => True) D F c n (embedded T N D F (Net.Control.forging T N D F ∅ 0 msg))
/-- A fall that is served shows one value for each session, and the party has then fallen in each session in which the earlier
falls were served. -/
def Reaches : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n s w L (S : List (Net.Digest N × Later T N loads D F c)) i,
  Falls T N L i → (∀ u ∈ S, fallen T N F u.2.2.2.1 = L.toFinset) → ∃ y S', answer T N loads D F c n s (.fall i) (w, L, S) =
    pure (some y, w, L ++ [i], S') ∧ y.length = S.length ∧ (∀ a ∈ y, a.isSome) ∧ ∀ u ∈ S', fallen T N F u.2.2.2.1 = insert i L.toFinset
def Claims : Prop := Holds ∧ Won ∧ Reaches
end Graupel.Adaptive.Keygen.Many.Control
