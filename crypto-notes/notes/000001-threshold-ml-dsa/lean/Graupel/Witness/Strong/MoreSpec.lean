import Graupel.Statement.OneMore.Game
import Graupel.Statement.Reductions.Outer
import Graupel.Statement.Strong.Game
/-! # Graupel: the strong game holds the one-more game

An adversary that wins the one-more game gives one that wins the strong game, or a collision of the hash. Without a
collision among the inputs that honest parties hashed, all honest signers of an answered attempt hold one request, one
list of bodies and one list of openers. So each answered attempt picks one commitment hash at most, and a longer list of
valid signatures holds one with an unmarked hash or two with one hash.

Both reductions run the adversary once. The test for answered attempts inside marks is a scan of the log. The reduction
to the hash runs the dealer and the honest parties' steps with the evaluator. It differs from toCollision, which puts
random functions in place of the PRF, so no term on the PRF is needed.

The claim compares classical games and no bounds. It names no quantum program for either reduction, and the way through
the strong bound pays n ^ 2 / 2 ^ 387, which the one-more bound lacks. The count of calls is classical, and no time is
counted. As written, pairOf tests all pairs of signatures against all marks (2 ^ 186.8 steps for 2 ^ 60 signatures and
2 ^ 66.8 marks), and toCollisionReal tests all pairs of up to 2 ^ 70 inputs. Sorting brings both near 2 ^ 76 steps
(estimated). marks ranks the 8,192 offsets again for each attempt in each answer of step W2. -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Common (Layer Nothing)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The log after a move with its reply. -/
def record (w : Log (scheme F T N)) : (x : Move (scheme F T N)) → x.Reply → Log (scheme F T N)
  | .step i run x, some y => w.add (.step i run x y.1 y.2)
  | _, _ => w
/-- The first pair of signatures from the list that meets one of the two goals, where m lists the marks. -/
def pairOf (m : List Bytes) (a : Many) : Forgery types × Sig :=
  let none : Sig := ⟨[], 0, fun _ => false⟩
  let p := ((a.2.2 ×ˢ a.2.2).find? fun p => p.1.ct ∉ m ∨ p.2.ct = p.1.ct ∧ p.2 ≠ p.1).getD (none, none)
  (⟨a.1, a.2.1, p.1⟩, p.2)
/-- Runs A once and keeps the log. Then it computes the marks by its own calls, and chooses a pair from A's list. -/
def choosing (A : ManyAdversary F T N) : StrongAdversary F T N := fun x => do
  let (a, w) ← (A x).serve (fun z w => (fun y => (y, record F T N w z y)) <$> call z) ⟨x.1, C.toList.map .corrupt⟩
  (pairOf · a) <$> ((marks F T N w a.1 a.2.1).via (primitives F fun _ => 0)).via fun z => call (Move.oracle z)
/-- This reduction to the hash plays the real game, with the PRF under all keys. It keeps the inputs that honest parties
hashed in their steps, and searches all pairs of them for a collision. -/
def toCollisionReal : Layer (Given E) (Moves F T N) Many Unit Nothing (Option (HashInput E × HashInput E)) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Oracle) (Two Nothing Oracle.Ans) z.Ans := call (Sum.inr z)
  { σ := Config (scheme F T N) × List (HashInput E), Z := Oracle, V := Oracle.Ans, ν := Oracle.dist
    first _ := (fun y => (y.1, y.2, [])) <$> opening F T N C ora
    host := hosting F T N ora fun p x l =>
      (·, match x with | .hash y => y :: l | _ => l) <$> (primitives F p.keys x).via ora
    last _ g := pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) }
/-- Each win of the one-more game is a win of the strong game or a collision of the hash. The adversary for the strong
game sends the same messages, and it adds two oracle calls and at most 8,960 for each message. -/
def MoreFromStrong : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : ManyAdversary F T N),
  forgeMore F T N C A ≤ forgeStrong F T N C (choosing F T N C A) + collision F ((toCollisionReal F T N C).run A ()) ∧
  ∀ qH M x, Law.Calls Move.isOracle (A x) qH → Law.Calls (!Move.isOracle ·) (A x) M →
    Law.Calls Move.isOracle (choosing F T N C A x) (qH + 2 + 8960 * M) ∧ Law.Calls (!Move.isOracle ·) (choosing F T N C A x) M
end Graupel.Control
