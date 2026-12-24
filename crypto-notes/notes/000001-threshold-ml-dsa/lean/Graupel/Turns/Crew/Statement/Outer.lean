import Graupel.Statement.Reductions.Outer
import Graupel.Turns.Crew.Statement.Game
/-! # Graupel by turns: the two problems on the PRF, and their reductions

Both reductions run the whole game with the adversary, and differ from it only in how the calls of the parties' code are
answered. So each runs the dealer and the honest parties' steps, with one run of the evaluator for each party and block. -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {Q σ α : Type} {R : Q → Type}

/-! ## The problems -/
/-- A call names a key by a pair of parties, and an input of Graupel's PRF or a direction. -/
abbrev PairCall := (Party × Party) × (PrfInput ⊕ Direction)
abbrev PairCall.Ans (c : PairCall) : Type := Two PrfInput.Ans (fun _ => Key) c.2
def PairCall.dist : (c : PairCall) → PMF c.Ans | (_, .inl x) => x.dist | (_, .inr _) => unif Key
/-- The PRF on both kinds of input under independent uniform keys, or independent random functions. -/
def pairPrf : Bool → Game Unit PairCall.Ans Bool
  | true => .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif (Party × Party → Key))) (fun
      | (k, .inl x), K => pure (F.prf (K k) x, K)
      | (k, .inr d), K => pure (F.approvalKey (K k) d, K)) fun b _ => pure b
  | false => .on (V := PairCall.Ans) PairCall.dist (pure ((), ())) (fun c u => (·, u) <$> call c) fun b _ => pure b
/-- The PRF for approvals under one independent uniform key for each direction, or a random function. The problem has no
cap on directions. The claim Directions (Costs) bounds those that the reduction names by 16,256. -/
def approvalPrf : Bool → Game Unit (fun _ : Approval => Key) Bool
  | true => .on (V := fun _ : Direction => Key) (fun _ => unif Key) (pure ((), ()))
      (fun x u => (fun k => (F.approve k x, u)) <$> call x.toDirection) fun b _ => pure b
  | false => .on (V := fun _ : Approval => Key) (fun _ => unif Key) (pure ((), ())) (fun x u => (·, u) <$> call x) fun b _ => pure b

/-! ## The game's rules, around any code for oracles and steps -/
abbrev Moves := Move.Reply (S := scheme F Z)
/-- The first step of the game. -/
def opening (ora : (z : Graupel.Oracle) → Prog Q R z.Ans) : Prog Q R (Given E × Config (scheme F Z)) :=
  (fun d => ((d.1, fun i => if i ∈ C then some (d.2 i) else none), ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩)) <$>
    (deal F.toPrimitives (Z.f + 1) Z.N).via ora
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
        (input Z s.secrets x).elim (pure ((.other .refused, s), u)) fun x => act run x s g.state u
    else pure (none, g, u)
  | .corrupt _, g => pure (none, g)
  | .ideal _ x, _ => x.elim
/-- The answers to a party's calls. A value under a key that a corrupt party holds comes from the key. Other values of
Graupel's PRF are read through hidden, and other approval values through approval. -/
def routed (ora : (z : Oracle) → Prog Q R z.Ans) (hidden : (c : PrfCall) → Prog Q R c.Ans) (approval : Approval → Prog Q R Key)
    (p : Secrets) : (x : Call E ⊕ Extra) → Prog Q R (Two Call.Ans Extra.Ans x)
  | .inl (.oracle z) => ora (.inl z)
  | .inl (.hash x) => pure (F.hash x)
  | .inl (.prf j x) => keyed F.toPrimitives C hidden p j x
  | .inr (.mask q) => ora (.inr q)
  | .inr (.approval j x) => if j ∈ C then pure (F.approve (F.approvalKey (p.keys j) x.toDirection) x) else approval x
variable (win : Goal (scheme F Z) α)
/-- A layer that plays the game with private oracles P and these answers, and returns the verdict. -/
def playing {P : Type} {V : P → Type} (ν : (z : P) → PMF (V z)) (ora : (z : Oracle) → Prog (Q ⊕ P) (Two R V) z.Ans)
    (hidden : (c : PrfCall) → Prog (Q ⊕ P) (Two R V) c.Ans) (approval : Approval → Prog (Q ⊕ P) (Two R V) Key) :
    Layer (Given E) (Moves F Z) α Unit R Bool where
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
def toPairPrf := playing F Z C win (R := PairCall.Ans) Oracle.dist (fun z => call (Sum.inr z))
  (fun c => call (Sum.inl ((c.1, .inl c.2) : PairCall))) fun x =>
    (F.approve · x) <$> call (R := Two PairCall.Ans Oracle.Ans) (Sum.inl (((x.lo, x.hi), .inr x.toDirection) : PairCall))
/-- The reduction to the PRF for approvals keeps random functions for Graupel's PRF, and asks the problem for each
approval value of an honest pair. -/
def toApprovalPrf := playing F Z C win (R := fun _ : Approval => Key) (P := Oracle ⊕ PrfCall) (V := Two Oracle.Ans PrfCall.Ans)
  (fun | .inl z => z.dist | .inr c => c.2.dist) (fun z => call (Sum.inr (Sum.inl z))) (fun c => call (Sum.inr (Sum.inr c)))
  fun x => call (Sum.inl x)
/-- The two advantages against the PRF. -/
def advPrfs (A : Adversary F Z α) : ℝ :=
  advantage (pairPrf F) ((toPairPrf F Z C win).run A ()) + advantage (approvalPrf F) ((toApprovalPrf F Z C win).run A ())
end Graupel.Turns.Crew
