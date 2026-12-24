import Graupel.Adaptive.Keygen.Statement.ManyRounds
import Graupel.Adaptive.Keygen.Witness.RoundsSpec
/-! # Many key generations on real messages: a store is reached, a fall reaches all sessions, and sessions begin up to the cap

The coordinator of RoundsSpec plays one session of the game, with no fall before round 24. Its win has a positive chance along one path, with the limits that
RoundsSpec states. The other claims read single states, and Reaches counts the values that a fall shows and does not read them. No
claim plays a second session to a store or opens a session after a fall. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (honest)
open Rounds (Nonces unread)
variable (T : ℕ) {N : ℕ} (J : Rounds.Joint N) {E : Evaluator} (F : Primitives E)

abbrev Player := Prog (Move T J F) (Move.Ans T J F)
def move (x : Move T J F) : Player T J F (x.Ans T J F) := call x
/-- A value in place of a refusal. -/
def instead : (x : Rounds.Move T J F) → x.Ans T J F
  | .late x => unread T J F x | .start _ | .pass .. => false | .begin .. | .reply .. | .look _ | .opening .. => none | .tape _ => []
  | .hash (.commit ..) => (0, 0) | .hash (.toss ..) => (0, 0, 1, 0) | .hash (.crs _) => ()
/-- The moves of Rounds as moves of this game, with the later rounds in the session a. -/
def lifted (a : Nonces N) : (x : Rounds.Move T J F) → Player T J F (x.Ans T J F)
  | .late (.fall i) => (·.bind List.head?) <$> move T J F (.fall i)
  | .late x => (·.getD (unread T J F x)) <$> move T J F (.within a x)
  | .pass j i t => move T J F (.pass j i t)
  | x => (·.getD (instead T J F x)) <$> move T J F (.early x)
def embedded (a : Nonces N) (A : Rounds.Adversary T J F) : Adversary T J F := fun s => (a, ·) <$> (A s).via (lifted T J F a)

/-- **A store is reached and the game is won**, with fewer than T falls from round 24 on. -/
def Reached : Prop := ∀ T N (J : Rounds.Joint N) (E : Evaluator) (F : Primitives E) c n Q when msg, 2 ≤ T → T ≤ N → N ≤ 128 → 1 ≤ n → 1 ≤ Q →
  (∀ j, when j ≠ 23 ∧ when j ≠ 30) → #(Wire.Control.falling N when) < T →
  0 < forge T J (fun _ => True) F c n Q (embedded T J F (fun _ => .inl 0) (Rounds.Control.forging T J F when 21 msg))
/-- A served fall shows one value for each session, and the party has then fallen in each of them. -/
def Reaches : Prop := ∀ T N (J : Rounds.Joint N) loads (E : Evaluator) (F : Primitives E) Q a L l i, Many.Falls T N L i → ∃ y l',
  halls T J loads F Q none (.fall i) (a, L, l) = pure (some y, a, i :: L, l') ∧ y.length = l.length ∧ l'.map (·.1) = l.map (·.1) ∧
    ∀ u ∈ l', i ∈ fallen T N F u.2.2.2.2.1
/-- Rows for an honest party begin a new session while fewer than Q have begun, and the older sessions stay as they are. At the cap
nothing changes. -/
def Begins : Prop := ∀ T N (J : Rounds.Joint N) loads (E : Evaluator) (F : Primitives E) Q a L l s j x, l.lookup s = none → j ∈ honest N L.toFinset →
  if l.length < Q then ∃ v, halls T J loads F Q none (.seat s j x) (a, L, l) = pure ((), s, L, l ++ [(s, v)]) ∧
    (v.2.1 j).round = 22 ∧ (v.2.1 j).held = x ∧ fallen T N F v.2.2.2.1 = L.toFinset
  else halls T J loads F Q none (.seat s j x) (a, L, l) = pure ((), s, L, l)
def Claims : Prop := Reached ∧ Reaches ∧ Begins
end Graupel.Adaptive.Keygen.ManyRounds.Control
