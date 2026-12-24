import Graupel.Statement.Problems
import Graupel.Turns.Whole.Statement.Game
/-! # Graupel with tokens: the problems on the PRF and the hash, and their reductions

Each reduction runs the whole game with the adversary, and differs from it only in how the calls of the parties' code are
answered. So each runs the dealer and the honest parties' steps, with one run of the evaluator for each party and block. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
open Crew (Direction Approval)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {Q σ α : Type} {R : Q → Type}

/-! ## The problems -/
/-- A call names a key by a pair of parties, and an input. -/
abbrev PairCall := (Party × Party) × (PrfInput ⊕ Keyed)
abbrev PairCall.Ans (c : PairCall) : Type := Two PrfInput.Ans Keyed.Ans c.2
/-- Each answer is uniform. -/
def PairCall.dist : (c : PairCall) → PMF c.Ans
  | (_, .inl x) => x.dist | (_, .inr (.token ..)) | (_, .inr (.pad ..)) | (_, .inr (.approvalKey _)) => unif _
/-- The PRF under independent uniform keys, one for each pair i ≤ j, or independent random functions. These answer each
size T of a token and each guard g afresh, so two calls win against a PRF that reads all sizes from one stream. OneSize in Costs says what follows. -/
def pairPrf : Bool → Game Unit PairCall.Ans Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (Party × Party → Key)))
      (fun c K => pure (F.prf (K c.1) c.2, K)) fun b _ => pure b
  | false => .on (V := PairCall.Ans) PairCall.dist (pure ((), ())) (fun c u => (·, u) <$> call c) fun b _ => pure b
/-- The PRF for approvals under one independent uniform key for each direction, or a random function. -/
def approvalPrf : Bool → Game Unit (fun _ : Approval => Key) Bool
  | true => .on (V := fun _ : Direction => Key) (fun _ => unif Key) (pure ((), ()))
      (fun x u => (fun k => (F.approve k x, u)) <$> call x.toDirection) fun b _ => pure b
  | false => .on (V := fun _ : Approval => Key) (fun _ => unif Key) (pure ((), ())) (fun x u => (·, u) <$> call x) fun b _ => pure b
/-- All inputs of the hash. -/
abbrev Hashed (E : Evaluator) := HashInput E ⊕ Named
/-- The chance that B finds two inputs with one hash. -/
def collision (B : Closed (Option (Hashed E × Hashed E))) : ℝ :=
  odds ((fun o => decide (∃ x ∈ o, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) <$> B)

/-! ## The game's rules, around any code for oracles and steps -/
variable (E) in
/-- What the adversary gets at the start. -/
abbrev Given := Table × (Party → Option (State E))
abbrev Moves := Move.Reply (S := scheme F Z)
/-- The first step of the game. -/
def opening (ora : (z : Graupel.Oracle) → Prog Q R z.Ans) : Prog Q R (Given E × Config (scheme F Z)) :=
  (fun d => ((d.1, fun i => if i ∈ C then some (d.2 i) else none), ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩)) <$>
    (deal F Z).via ora
/-- The game's answers. ora answers the adversary's calls of oracles, and act runs a step of an honest party. Both keep
one state beside the log and the parties' states. -/
def hosting (ora : (z : Oracle) → (Party → State E) → σ → Prog Q R (z.Ans × σ))
    (act : ℕ → Input → State E → (Party → State E) → σ → Prog Q R ((Output × State E) × σ)) :
    (x : Move (scheme F Z)) → Config (scheme F Z) × σ → Prog Q R (x.Reply × Config (scheme F Z) × σ)
  | .oracle z, (g, u) => (fun y => (y.1, g, y.2)) <$> ora z g.state u
  | .step i run x, (g, u) =>
    if ¬ g.log.Corrupt i ∧ (model F Z).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then
      let s : State E := g.state i
      (fun y => (some (y.1.1, []), ⟨g.log.add (.step i run x y.1.1 []), update g.state i y.1.2, ()⟩, y.2)) <$>
        (input Z s.secrets x).elim (pure ((.refused, s), u)) fun x => act run x s g.state u
    else pure (none, g, u)
  | .corrupt _, g => pure (none, g)
  | .ideal _ x, _ => x.elim
/-- A PRF value of an honest party under its key with j. It comes from the key if j is corrupt. Under the key of two
honest parties, or under the party's own key, it is read through hidden. -/
def keyed (hidden : (c : PairCall) → Prog Q R c.Ans) (p : Secrets) (j : Party) (x : PrfInput ⊕ Keyed) :
    Prog Q R (Two PrfInput.Ans Keyed.Ans x) :=
  if j ∈ C then pure (F.prf (p.keys j) x) else hidden ((min p.id j, max p.id j), x)
/-- The answers to a party's calls. An approval value of two honest parties is read through approval. -/
def routed (ora : (z : Oracle) → Prog Q R z.Ans) (hidden : (c : PairCall) → Prog Q R c.Ans)
    (approval : Secrets → Party → Approval → Prog Q R Key) (p : Secrets) :
    (x : Call E ⊕ Extra) → Prog Q R (Two Call.Ans Extra.Ans x)
  | .inl (.oracle z) => ora (.inl z)
  | .inl (.hash x) => pure (F.hash (.inl x))
  | .inl (.prf j x) => keyed F C hidden p j (.inl x)
  | .inr (.mask q) => ora (.inr q)
  | .inr (.hash x) => pure (F.hash (.inr x))
  | .inr (.prf j x) => keyed F C hidden p j (.inr x)
  | .inr (.approval j x) =>
      if j ∈ C then pure (F.approve (F.prf (p.keys j) (.inr (.approvalKey x.toDirection))) x) else approval p j x
/-- An approval value under the approval key that hidden gives. -/
def approving (hidden : (c : PairCall) → Prog Q R c.Ans) (p : Secrets) (j : Party) (x : Approval) : Prog Q R Key :=
  (F.approve · x) <$> hidden ((min p.id j, max p.id j), .inr (.approvalKey x.toDirection))
variable (win : Goal (scheme F Z) α)
/-- A layer that plays the game with private oracles P and these answers, and returns the verdict. -/
def playing {P : Type} {V : P → Type} (ν : (z : P) → PMF (V z)) (ora : (z : Oracle) → Prog (Q ⊕ P) (Two R V) z.Ans)
    (hidden : (c : PairCall) → Prog (Q ⊕ P) (Two R V) c.Ans)
    (approval : Secrets → Party → Approval → Prog (Q ⊕ P) (Two R V) Key) : Layer (Given E) (Moves F Z) α Unit R Bool where
  σ := Config (scheme F Z) × Unit
  Z := P
  V := V
  ν := ν
  first _ := (fun y => (y.1, y.2, ())) <$> opening F Z C fun z => ora (.inl z)
  host := hosting F Z (fun z _ u => (·, u) <$> ora z) fun r x s _ u =>
    (·, u) <$> (step Z s r x).via (routed F C ora hidden approval s.secrets)
  last a g := (fun b => decide b) <$> (win a g.1).via ora
/-- The reduction to the PRF under the pairs' keys asks the problem for each value under a key that no corrupt party holds,
approval keys among them. -/
def toPairPrf := playing F Z C win (R := PairCall.Ans) Oracle.dist (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c))
  (approving F fun c => call (Sum.inl c))
/-- The random oracles, and the random functions in place of the PRF. -/
abbrev Cell := Oracle ⊕ PairCall
abbrev Cell.Ans : Cell → Type := Two Oracle.Ans PairCall.Ans
def Cell.dist : (c : Cell) → PMF c.Ans | .inl z => z.dist | .inr c => c.dist
/-- The reduction to the PRF for approvals keeps random functions for the first PRF, and asks the problem for each
approval value of an honest pair. -/
def toApprovalPrf := playing F Z C win (R := fun _ : Approval => Key) Cell.dist (fun z => call (Sum.inr (Sum.inl z)))
  (fun c => call (Sum.inr (Sum.inr c))) fun _ _ x => call (Sum.inl x)
/-- The answers to a party's calls, with a list of the inputs of the hash. -/
def listing (ora : (z : Oracle) → Prog Q R z.Ans) (hidden : (c : PairCall) → Prog Q R c.Ans) (p : Secrets)
    (x : Call E ⊕ Extra) (l : List (Hashed E)) : Prog Q R (Two Call.Ans Extra.Ans x × List (Hashed E)) :=
  (·, match x with | .inl (.hash y) => .inl y :: l | .inr (.hash y) => .inr y :: l | _ => l) <$>
    routed F C ora hidden (approving F hidden) p x
/-- The reduction to the hash plays the game with random functions in place of the PRF under keys that no corrupt party
holds. It keeps all inputs that honest parties hashed in their steps, and searches them for a collision at the end. -/
def toCollision : Layer (Given E) (Moves F Z) α Unit Nothing (Option (Hashed E × Hashed E)) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  { σ := Config (scheme F Z) × List (Hashed E), Z := Cell, V := Cell.Ans, ν := Cell.dist
    first _ := (fun y => (y.1, y.2, [])) <$> opening F Z C fun z => ora (.inl z)
    host := hosting F Z (fun z _ u => (·, u) <$> ora z) fun r x s _ u =>
      (step Z s r x).serve (listing F C ora (fun c => call (Sum.inr (Sum.inr c))) s.secrets) u
    last _ g := pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) }
variable (A : Adversary F Z α)
/-- The advantages against the two PRFs and the hash. -/
def advPairPrf : ℝ := advantage (pairPrf F) ((toPairPrf F Z C win).run A ())
def advApprovalPrf : ℝ := advantage (approvalPrf F) ((toApprovalPrf F Z C win).run A ())
def advCollision : ℝ := collision F ((toCollision F Z C).run A ())
end Graupel.Turns.Whole
