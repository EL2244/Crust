import Graupel.Proof.WeightsSpec
import Graupel.Statement.Game
import Graupel.Statement.Problems
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
/-! # Graupel: the reductions to the PRF and to the hash

Both reductions run the whole game with the adversary. They differ from it in how the calls of the parties' code are
answered, and the reduction to the hash also in its output. So each runs the dealer and the honest parties' steps, with
one run of the evaluator for each party and block. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Nothing Closed)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (moment : Moment) (C : Finset Party) {Z σ : Type} {V : Z → Type}

variable (E) in
/-- What the adversary gets at the start. -/
abbrev Given := Table × (Party → Option (State E))
/-- The replies to the adversary's moves in the game. -/
abbrev Moves := Move.Reply (S := scheme F T N)
/-- The first step of the game. -/
def opening (ora : (z : Oracle) → Prog Z V z.Ans) : Prog Z V (Given E × Config (scheme F T N)) :=
  (fun d => ((d.1, fun i => if i ∈ C then some (d.2 i) else none), ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩)) <$>
    (deal F T N).via ora
/-- The game's answers, where answer p serves the calls of the code of the party with the secrets p. It keeps one state
for all parties. -/
def hosting (ora : (z : Oracle) → Prog Z V z.Ans) (answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)) :
    (x : Move (scheme F T N)) → Config (scheme F T N) × σ → Prog Z V (x.Reply × Config (scheme F T N) × σ)
  | .oracle z, g => (·, g) <$> ora z
  | .step i run x, (g, u) =>
    if ¬ g.log.Corrupt i ∧ (model F T N).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then
      let s : State E := g.state i
      (fun y => (some (y.1.1, notes y.1.1),
        ⟨g.log.add (.step i run x y.1.1 (notes y.1.1)), update g.state i y.1.2, ()⟩, y.2)) <$>
        (input s.secrets x).elim (pure ((.refused, s), u)) fun x => (step s run x).serve (answer s.secrets) u
    else pure (none, g, u)
  | .corrupt _, g => pure (none, g)
  | .ideal _ x, _ => x.elim
/-- The game's verdict. -/
def verdict (ora : (z : Oracle) → Prog Z V z.Ans) (f : Forgery types) (g : Config (scheme F T N)) : Prog Z V Bool :=
  (fun b => decide b) <$> (goal F T N moment f g).via ora
/-- A PRF value of an honest party under its key with j. It comes from the key if j is corrupt. Under the key of two
honest parties, or under the party's own key, it is read through hidden. -/
def keyed (hidden : (c : PrfCall) → Prog Z V c.Ans) (p : Secrets) (j : Party) (x : PrfInput) : Prog Z V x.Ans :=
  if j ∈ C then pure (F.prf (p.keys j) x) else hidden ((min p.id j, max p.id j), x)

/-- The reduction to the PRF keeps the random oracles as its own. It asks the problem for each value under a key that no
corrupt party holds, and it returns the game's verdict. -/
def toPrf : Layer (Given E) (Moves F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  let ora (z : Oracle) : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) z.Ans := call (Sum.inr z)
  { σ := Config (scheme F T N) × Unit, Z := Oracle, V := Oracle.Ans, ν := Oracle.dist
    first _ := (fun y => (y.1, y.2, ())) <$> opening F T N C ora
    host := hosting F T N ora fun p x u => (·, u) <$> match x with
      | .oracle z => ora z
      | .hash x => pure (F.hash x)
      | .prf j x => keyed F C (fun c => call (Sum.inl c)) p j x
    last f g := verdict F T N moment ora f g.1 }
/-- The random oracles and the random functions in place of the PRF. -/
abbrev Cell := Oracle ⊕ PrfCall
/-- The answers of these oracles and functions. -/
abbrev Cell.Ans : Cell → Type := Two Oracle.Ans PrfCall.Ans
/-- Each answer is uniform. -/
def Cell.dist : (c : Cell) → PMF c.Ans | .inl z => z.dist | .inr c => c.2.dist
/-- The answers to a party's calls, with PRF values as in keyed. The state lists the inputs of the hash. -/
def listing (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (p : Secrets) :
    (x : Call E) → List (HashInput E) → Prog Z V (x.Ans × List (HashInput E))
  | .oracle z, l => (·, l) <$> ora z
  | .hash x, l => pure (F.hash x, x :: l)
  | .prf j x, l => (·, l) <$> keyed F C hidden p j x
/-- The reduction to the hash plays the game with random functions in place of the PRF under keys that no corrupt party
holds. It keeps all inputs that honest parties hashed in their steps, whole blocks among them. At the end it searches
all pairs of them for a collision. Sorting them by their hashes finds such a pair as well. -/
def toCollision : Layer (Given E) (Moves F T N) (Forgery types) Unit Nothing (Option (HashInput E × HashInput E)) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  { σ := Config (scheme F T N) × List (HashInput E), Z := Cell, V := Cell.Ans, ν := Cell.dist
    first _ := (fun y => (y.1, y.2, [])) <$> opening F T N C ora
    host := hosting F T N ora (listing F C ora fun c => call (Sum.inr (Sum.inr c)))
    last _ g := pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) }
end Graupel
