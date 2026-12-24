import Graupel.Flat.Statement.Game
import Graupel.Flat.Statement.Problems
/-! # Flat Graupel: the reductions to the PRF and to the hash

Both run the whole game with the adversary, and differ from it in how the calls of the parties' code are answered. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {Z σ : Type} {V : Z → Type}

variable (E) in
/-- What the adversary gets at the start. -/
abbrev Given := Table × (Party → Option (State E))
/-- The replies to the adversary's moves in the game. -/
abbrev Moves := Move.Reply (S := scheme F T N)
/-- The log and the parties' states. -/
abbrev Board := Log (scheme F T N) × (Party → State E)
/-- The adversary's input and the first board, for the table and the states. -/
def begin (table : Table) (s : Party → State E) : Given E × Board F T N :=
  ((table, fun i => if i ∈ C then some (s i) else none), ⟨table, C.toList.map .corrupt⟩, s)
/-- The game's answers, where go runs one step of an honest party. It reads the log before the step, the run, the party's
state and the input, and it keeps a state of its own for all parties. -/
def hosting (ora : (z : Oracle) → Prog Z V z.Ans)
    (go : Log (scheme F T N) → ℕ → State E → Input → σ → Prog Z V ((Output × State E) × σ)) :
    (x : Move (scheme F T N)) → Board F T N × σ → Prog Z V (x.Reply × Board F T N × σ)
  | .oracle z, g => (·, g) <$> ora z
  | .step i run x, ((w, s), u) =>
    if ¬ w.Corrupt i ∧ (model F T N).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      (fun y => (some (y.1.1, notes y.1.1), (w.add (.step i run x y.1.1 (notes y.1.1)), update s i y.1.2), y.2)) <$>
        (input (s i).secrets x).elim (pure ((.refused, s i), u)) fun x => go w run (s i) x u
    else pure (none, (w, s), u)
  | .corrupt _, g => pure (none, g)
  | .ideal _ x, _ => x.elim
/-- A layer that plays the game with the dealer's keys. answer p serves the calls of the party with the secrets p, from
the state start, and last reads the forgery, the game's last state and the state of answer. -/
def playing {Q' α : Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z)) (ora : (z : Oracle) → Prog (Q' ⊕ Z) (Two R' V) z.Ans)
    (answer : Secrets → (x : Call E) → σ → Prog (Q' ⊕ Z) (Two R' V) (x.Ans × σ)) (start : σ)
    (last : Forgery types → Config (scheme F T N) → σ → Prog (Q' ⊕ Z) (Two R' V) α) :
    Layer (Given E) (Moves F T N) (Forgery types) Unit R' α where
  σ := Board F T N × Keys × σ
  Z := Z
  V := V
  ν := ν
  first _ := (fun d => let y := begin F T N C d.1 d.2.1; (y.1, y.2, d.2.2, start)) <$> (deal F T N).via ora
  host := hosting F T N ora fun _ run s x u =>
    (fun y => (y.1, u.1, y.2)) <$> (step (.own s.secrets) s run x).serve (answer s.secrets) u.2
  last f g := last f ⟨g.1.1, g.1.2, g.2.1⟩ g.2.2
/-- The game's verdict. -/
def verdict (ora : (z : Oracle) → Prog Z V z.Ans) (f : Forgery types) (g : Config (scheme F T N)) : Prog Z V Bool :=
  (fun b => decide b) <$> (goal F T N f g).via ora
/-- A PRF value of an honest party under its key with j. It comes from the key if j is corrupt. Under the key of two
honest parties, or under the party's own key, it is read through hidden. -/
def keyed (hidden : (c : PrfCall) → Prog Z V c.Ans) (p : Secrets) (j : Party) (x : PrfInput) : Prog Z V x.Ans :=
  if j ∈ C then pure (F.prf (p.keys j) x) else hidden ((min p.id j, max p.id j), x)
/-- The reduction to the PRF keeps the random oracles as its own. It asks the problem for each value under a key that no
corrupt party holds, and it returns the game's verdict. -/
def toPrf : Layer (Given E) (Moves F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  let ora (z : Oracle) : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) z.Ans := call (Sum.inr z)
  playing F T N C Oracle.dist ora (fun p x u => (·, u) <$> match x with
    | .oracle z => ora z
    | .hash x => pure (F.hash x)
    | .prf j x => keyed F C (fun c => call (Sum.inl c)) p j x) () fun f g _ => verdict F T N ora f g
/-- The random oracles and the random functions in place of the PRF. -/
abbrev Cell := Oracle ⊕ PrfCall
abbrev Cell.Ans : Cell → Type := Two Oracle.Ans PrfCall.Ans
def Cell.dist : (c : Cell) → PMF c.Ans := laws Oracle.dist fun c => c.2.dist
/-- The answers to a party's calls, with PRF values as in keyed. The state lists the inputs of the hash. -/
def listing (ora : (z : Oracle) → Prog Z V z.Ans) (hidden : (c : PrfCall) → Prog Z V c.Ans) (p : Secrets) :
    (x : Call E) → List (HashInput E) → Prog Z V (x.Ans × List (HashInput E))
  | .oracle z, l => (·, l) <$> ora z
  | .hash x, l => pure (F.hash x, x :: l)
  | .prf j x, l => (·, l) <$> keyed F C hidden p j x
/-- The reduction to the hash plays the game with random functions in place of the PRF under keys that no corrupt party
holds. It keeps all inputs that honest parties hashed in their steps, and searches them for a collision at the end. -/
def toCollision : Layer (Given E) (Moves F T N) (Forgery types) Unit Nothing (Option (HashInput E × HashInput E)) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  playing F T N C Cell.dist ora (listing F C ora fun c => call (Sum.inr (Sum.inr c))) [] fun _ _ l =>
    pure ((l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)
end Graupel.Flat
