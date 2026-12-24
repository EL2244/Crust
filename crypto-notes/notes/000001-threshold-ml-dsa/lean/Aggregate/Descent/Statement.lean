import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
/-! # The descent through a tree of proofs

In a tree aggregate a middle proof shows that its children's proofs verify and that their extractable digests add up.
The game at depth `J` asks a player for one node of such a tree, a parent statement with a whole witness, in which a
child of level at most `J` has a digest that the trapdoor does not decode. At depth 0 the node wraps one inner proof.
That game is the inner game of two-layer Moraine with four more ways to win: a false count, a digest without the
planted index that does not decode to zero, noise out of range, and a signature that the standard's verifier accepts
and the circuit's verifier refuses.

`Bound` bounds the game at depth `J` by the game at depth 0, given three laws of the relations (`Lawful`), sound folds
of deferred claims, and an extractor of bounded size for each level. The trapdoor picks the one child to follow, so each
level costs one extraction, and `descend` is the player that results.

**What the premise is worth.** The extractors are assumed and not built. `Steps` shows that `Knowledge` is the same as
one inequality between the values of two games: any player that wins one level lower serves as the extractor.
So `Bound` unrolls an assumed inequality (`Unroll`), and knowledge soundness of the middle proof is one way to meet it.
`Hardness` and `Direct` show that a bound on the game of each level meets it too, and gives the result with no extractor.

**The class of programs is a parameter,** seen through sizes and the distributions of classical outputs. The claims have
content only for a class whose distributions build in a challenger that draws each salt after its list, since a program
can print a win for a salt of its choice. `Statement.Players` gives this class for classical programs,
`Statement.Tuples` gives relations that meet the laws, and `Statement.Whole` joins the two. The claims hold for a class of quantum programs as well, only
because the class is free. For salts that are hashed from the list, `Knowledge` beside a hash that answers in
superposition is then a further premise. Lean counts no gates. -/
noncomputable section
namespace Aggregate.Descent
open Finset
universe u

/-- The probability of an event. -/
def pr {α : Type} (p : PMF α) (E : α → Prop) : ℝ := (p.toOuterMeasure {a | E a}).toReal

/-- The objects of a tree. A `Run` holds what the game fixes: the registered list, the salt that the challenger drew,
the message and the trapdoor. A `Node` is a statement with a witness. An `Obj` is a statement with a proof, and names
one digest of the statement if it has two. An object of level 0 also holds the number of its block, as the parent's path
names it. Its signers are read there, so a path that collides is a win at depth 0 and the laws need no error term. -/
structure Shape where
  Run : Type
  Obj : Type
  Node : Type
  /-- Inner proofs have level 0. -/
  level : Obj → ℕ
  /-- The statements and proofs that a witness holds. -/
  kids : Node → List Obj
  /-- The witness meets the relation of its statement. -/
  rel : Node → Prop
  /-- The trapdoor is valid, and the statement carries the run's key, commitment, salt and message and a set of signers
  that the trapdoor covers. -/
  tied : Run → Node → Prop
  /-- The statement's accumulated claim is true. -/
  accTrue : Node → Prop
  /-- The object's accumulated claim and the claim that its verifier defers are true. -/
  claimsTrue : Obj → Prop
  /-- The digest does not decode. The trapdoor decides this. -/
  bad : Run → Obj → Bool
  /-- The node's statement is the object's statement. -/
  opens : Node → Obj → Prop

/-- What the relations of the tree enforce. -/
structure Shape.Lawful (S : Shape) : Prop where
  /-- A parent passes its key, commitment, salt and message down, and a child's signers lie among the parent's. -/
  tie : ∀ {r p y w}, S.rel p → S.tied r p → y ∈ S.kids p → S.opens w y → S.tied r w
  /-- An object's claims include its statement's accumulated claim. -/
  acc : ∀ {w y}, S.opens w y → S.claimsTrue y → S.accTrue w
  /-- A middle statement that does not decode has a child of lower level that does not decode. -/
  down : ∀ {r w y}, S.rel w → S.tied r w → S.opens w y → S.bad r y = true → 1 ≤ S.level y →
    ∃ c ∈ S.kids w, S.bad r c = true ∧ S.level c < S.level y

variable (S : Shape)

/-- What a player hands over: a node and one of its children. -/
structure Out where
  run : S.Run
  node : S.Node
  kid : S.Obj

/-- A win of the game at depth `J`. -/
def Win (J : ℕ) (o : Out S) : Prop :=
  S.rel o.node ∧ S.tied o.run o.node ∧ S.accTrue o.node ∧ o.kid ∈ S.kids o.node ∧ S.level o.kid ≤ J ∧
    S.bad o.run o.kid = true

/-- A win at depth `j + 1` by a child of that level with a false claim, which the node's fold took in. -/
def FalseFold (j : ℕ) (o : Out S) : Prop := Win S (j + 1) o ∧ S.level o.kid = j + 1 ∧ ¬ S.claimsTrue o.kid

/-- A win at depth `j + 1` whose child, if it has that level, has true claims. -/
def Accepted (j : ℕ) (o : Out S) : Prop := Win S (j + 1) o ∧ (S.level o.kid = j + 1 → S.claimsTrue o.kid)

/-- The same, together with a witness for that child. -/
def Opened (j : ℕ) (x : Out S × S.Node) : Prop :=
  Accepted S j x.1 ∧ (S.level x.1.kid = j + 1 → S.opens x.2 x.1.kid ∧ S.rel x.2)

/-- One step down: if the child has level `j + 1`, move to its witness and to the first child there of level at most `j` that does not
decode. -/
def step (j : ℕ) (x : Out S × S.Node) : Out S :=
  if S.level x.1.kid = j + 1 then
    ⟨x.1.run, x.2, ((S.kids x.2).find? fun c => S.bad x.1.run c && decide (S.level c ≤ j)).getD x.1.kid⟩
  else x.1

/-- A class of programs with a measure of size. Extractors return a player's output together with a node, and the class
holds each extractor followed by `step`. -/
structure Programs (Size : Type) where
  Player : Type u
  Extractor : Type u
  size : Player → Size
  law : Player → PMF (Out S)
  lawExt : Extractor → PMF (Out S × S.Node)
  down : ℕ → Extractor → Player
  law_down : ∀ j E, law (down j E) = (lawExt E).map (step S j)

variable {S} {Size : Type} (C : Programs.{u} S Size)

/-- The player at depth 0 that a player at depth `J` gives, if `next j` leads from depth `j + 1` to depth `j`. -/
def descend (next : ℕ → C.Player → C.Player) : ℕ → C.Player → C.Player
  | 0, P => P
  | j + 1, P => descend next j (next j P)
/-- Extract, and step down. -/
def extract (ext : ℕ → C.Player → C.Extractor) (j : ℕ) (P : C.Player) : C.Player := C.down j (ext j P)
/-- The extractor that runs the player and extracts nothing. -/
def Idle (idle : C.Player → C.Extractor) : Prop := ∀ P, C.lawExt (idle P) = (C.law P).map fun o => (o, o.node)

variable [Preorder Size]
/-- Soundness of folds at level `j + 1`, with error `εF`. It is a part of the game at that depth. -/
def FoldSound (εF : Size → ℝ) (j : ℕ) : Prop := ∀ g P, C.size P ≤ g → pr (C.law P) (FalseFold S j) ≤ εF g
/-- The next player has size at most `grow g`. After an extraction this must pay for one test of each child. -/
def Grows (next : C.Player → C.Player) (grow : Size → Size) : Prop := ∀ g P, C.size P ≤ g → C.size (next P) ≤ grow g
/-- Knowledge soundness at level `j + 1`, for statements that do not decode. The error `εK` adds to the probability, and
the error `a`, which prices advice for some salts, adds to its square root. -/
def Knowledge (ext : C.Player → C.Extractor) (εK a : Size → ℝ) (j : ℕ) : Prop :=
  ∀ g P, C.size P ≤ g → √(pr (C.law P) (Accepted S j)) ≤ √(εK g + pr (C.lawExt (ext P)) (Opened S j)) + a g
/-- The same inequality between two games, with no extractor. -/
def OneStep (next : C.Player → C.Player) (εK a : Size → ℝ) (j : ℕ) : Prop :=
  ∀ g P, C.size P ≤ g → √(pr (C.law P) (Accepted S j)) ≤ √(εK g + pr (C.law (next P)) (Win S j)) + a g
/-- The step between the games at depths `j + 1` and `j`, false folds included. -/
def GameStep (next : C.Player → C.Player) (ε a : Size → ℝ) (j : ℕ) : Prop :=
  ∀ g P, C.size P ≤ g → √(pr (C.law P) (Win S (j + 1))) ≤ √(ε g + pr (C.law (next P)) (Win S j)) + a g
/-- The game of level `j + 1` is hard: an accepted child of that level with true claims decodes. -/
def Hard (εK a : Size → ℝ) (j : ℕ) : Prop :=
  ∀ g P, C.size P ≤ g → √(pr (C.law P) fun o => Accepted S j o ∧ S.level o.kid = j + 1) ≤ √(εK g) + a g

/-- **One step for each level gives the descent.** The errors are read at the growing sizes, and the game at depth 0 at
the last size. -/
def Unroll : Prop := ∀ next (grow : Size → Size) (ε a : Size → ℝ) (J : ℕ), (∀ g, 0 ≤ ε g ∧ 0 ≤ a g) →
  (∀ j < J, Grows C (next j) grow ∧ GameStep C (next j) ε a j) →
  ∀ g P, C.size P ≤ g → C.size (descend C next J P) ≤ grow^[J] g ∧ √(pr (C.law P) (Win S J)) ≤
    √(∑ k ∈ range J, ε (grow^[k] g) + pr (C.law (descend C next J P)) (Win S 0)) + ∑ k ∈ range J, a (grow^[k] g)

/-- **Knowledge is the step on accepted wins.** An extractor gives that step. The step gives an extractor, which runs the
other player and extracts nothing. With sound folds it gives the step between the games. -/
def Steps : Prop := ∀ (εF εK a : Size → ℝ) (j : ℕ),
  (∀ ext, S.Lawful → Knowledge C ext εK a j → OneStep C (fun P => C.down j (ext P)) εK a j) ∧
  (∀ next idle, Idle C idle → OneStep C next εK a j → Knowledge C (fun P => idle (next P)) εK a j) ∧
  ∀ next, (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g ∧ 0 ≤ a g) → FoldSound C εF j → OneStep C next εK a j → GameStep C next (εF + εK) a j

/-- **The descent,** from the laws, sound folds and extractors. -/
def Bound : Prop :=
  ∀ ext (grow : Size → Size) (εF εK a : Size → ℝ) (J : ℕ), S.Lawful → (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g ∧ 0 ≤ a g) →
    (∀ j < J, FoldSound C εF j ∧ Grows C (extract C ext j) grow ∧ Knowledge C (ext j) εK a j) →
    ∀ g P, C.size P ≤ g → C.size (descend C (extract C ext) J P) ≤ grow^[J] g ∧
      √(pr (C.law P) (Win S J)) ≤ √(∑ k ∈ range J, (εF (grow^[k] g) + εK (grow^[k] g)) +
        pr (C.law (descend C (extract C ext) J P)) (Win S 0)) + ∑ k ∈ range J, a (grow^[k] g)

/-- The same when all errors add to probabilities. -/
def BoundAdditive : Prop :=
  ∀ ext (grow : Size → Size) (εF εK : Size → ℝ) (J : ℕ), S.Lawful → (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g) →
    (∀ j < J, FoldSound C εF j ∧ Grows C (extract C ext j) grow ∧ Knowledge C (ext j) εK 0 j) →
    ∀ g P, C.size P ≤ g → pr (C.law P) (Win S J) ≤
      ∑ k ∈ range J, (εF (grow^[k] g) + εK (grow^[k] g)) + pr (C.law (descend C (extract C ext) J P)) (Win S 0)

/-- If the game of a level is hard, the extractor that extracts nothing meets `Knowledge`. So a counterexample to it is a
player that beats `(√εK + a)^2`. -/
def Hardness : Prop := ∀ idle (εK a : Size → ℝ) (j : ℕ), Idle C idle → (∀ g, 0 ≤ εK g ∧ 0 ≤ a g) → Hard C εK a j →
  Knowledge C idle εK a j

/-- If the game of each level is hard, the bound holds for the same player, with no law, no extractor and no growth. -/
def Direct : Prop := ∀ (εF εK a : Size → ℝ) (J : ℕ), (∀ j < J, FoldSound C εF j ∧ Hard C εK a j) →
  ∀ g P, C.size P ≤ g → pr (C.law P) (Win S J) ≤ J * (εF g + (√(εK g) + a g) ^ 2) + pr (C.law P) (Win S 0)

/-- The last size, for steps of cost `χ g + g₀`. A size may be a number, or a list of counts with a factor for each. -/
def Linear [CommSemiring Size] : Prop := ∀ next (χ g₀ : Size) (J : ℕ), (∀ j < J, Grows C (next j) (χ * · + g₀)) →
  ∀ g P, C.size P ≤ g → C.size (descend C next J P) ≤ χ ^ J * g + g₀ * ∑ k ∈ range J, χ ^ k

/-! ## Digests add -/
/-- What a trapdoor fixes. At each coefficient, `lo` and `hi` bound a signer's noise, and `loF` and `hiF` bound the
rounding of one inner proof. `star` is the planted index, `good` holds of digits that unpack to a valid signature there,
and `Λ` is the step. `capS` caps the signers of a digest and `capI` its inner proofs. -/
structure Trapdoor (ι κ : Type) where
  lo : ι → κ → ℤ
  hi : ι → κ → ℤ
  loF : κ → ℤ
  hiF : κ → ℤ
  star : Option ι
  good : (κ → ℤ) → Prop
  Λ : ℤ
  capS : ℕ
  capI : ℕ

/-- A set of signers, its claimed size `cs`, a count `ci` of inner proofs and the phase of a digest. -/
structure Tuple (ι κ : Type) (P : ℕ) where
  set : Finset ι
  cs : ℕ
  ci : ℕ
  phase : κ → ZMod P

/-- The counts are true and capped, and the phase is `Λ` times digits plus noise in range. The digits are good if the set
holds the planted index, and zero if not. -/
def Decodable {ι κ : Type} {P : ℕ} (T : Trapdoor ι κ) (t : Tuple ι κ P) : Prop :=
  t.cs = t.set.card ∧ t.cs ≤ T.capS ∧ t.ci ≤ T.capI ∧ ∃ X ν : κ → ℤ,
    ((∃ i ∈ t.set, T.star = some i) → T.good X) ∧ ((∀ i ∈ t.set, T.star ≠ some i) → X = 0) ∧
    ∀ k, ∑ i ∈ t.set, T.lo i k + t.ci * T.loF k ≤ ν k ∧ ν k ≤ ∑ i ∈ t.set, T.hi i k + t.ci * T.hiF k ∧
      t.phase k = ((T.Λ * X k + ν k : ℤ) : ZMod P)

/-- The tuple `t` is the sum of two tuples on disjoint sets. -/
def Adds {ι κ : Type} [DecidableEq ι] {P : ℕ} (t₁ t₂ t : Tuple ι κ P) : Prop := Disjoint t₁.set t₂.set ∧
  t.set = t₁.set ∪ t₂.set ∧ t.cs = t₁.cs + t₂.cs ∧ t.ci = t₁.ci + t₂.ci ∧ t.phase = t₁.phase + t₂.phase
/-- The empty tuple, which fills the second place of a wrap. -/
def Tuple.empty {ι κ : Type} {P : ℕ} : Tuple ι κ P := ⟨∅, 0, 0, 0⟩

/-- The empty tuple is decodable, and so is a sum of two decodable tuples within the caps. -/
def Join : Prop := ∀ (ι κ : Type) [DecidableEq ι] (P : ℕ) (T : Trapdoor ι κ), Decodable T (.empty : Tuple ι κ P) ∧
  ∀ t₁ t₂ t : Tuple ι κ P, Adds t₁ t₂ t → t.cs ≤ T.capS → t.ci ≤ T.capI → Decodable T t₁ → Decodable T t₂ → Decodable T t

end Aggregate.Descent
