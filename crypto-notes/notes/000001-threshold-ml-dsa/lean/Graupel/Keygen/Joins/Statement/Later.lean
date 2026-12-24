import Graupel.Keygen.Whole.Statement.Game
/-! # The game that follows key generation

A later game is any program with a state. It answers the adversary's moves, it takes what each honest party stores, and it judges the
adversary's output. It may call the random oracles of signing. It cannot call G, and it does not see the streams or the draws of key
generation. A store has no reply, draw or call. The claims on one committee hold for each later game, with no premise on it, and those on
many committees and on the calls of solvers ask for a count of its calls. Later, Ideal, Engine and Carries in Own are the part to read
first, since the other files on key generation copy the layers of Graupel.Keygen.Links.

A store hands on three values. The first is the record that the party stores, without the tags that it expects, so marks and key files are
no later games. Its field handle is the name of the group key on real messages. The second is a record of the shares that honest parties
have formed so far. No party holds it, and it is meant for the goal, though the game's answers could read it too. The third is an origin.
On real messages it is the party's history, whose digest is the handle of the specification. After the ideal key generation the adversary
names the field and the origin apart.

The bounds have content for goals of search with small chances: the price of 1 / 2 is 0.594, and it passes 1 from 0.843 on (computed). They
have none for a game that shows the share of an honest party, by a later corruption or a leak, since one such share gives the opening key
after the ideal key generation. The claims of Graupel.Keygen.Whole and Links stand apart and are not derived from these. -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Whole

/-- The share of each party that has formed one. -/
abbrev Formed := Party → Option RQ
structure Stored (D : Type) where (secrets : Secrets) (formed : Formed) (origin : D)
/-- A later game on the oracles O, for origins in D and outputs in α. isOracle marks the moves that count as calls of an oracle. -/
structure Later (O : Type) (RO : O → Type) (D α : Type) where
  (S Q : Type) (R : Q → Type) (isOracle : Q → Bool) (init : S) (answer : (x : Q) → S → Prog O RO (R x × S))
  (store : Stored D → S → S) (last : α → S → Prog O RO Prop)
/-- A later game on the oracles of signing. -/
abbrev After := Later Oracle Oracle.Ans
/-! The next four definitions serve the forms of Staged, Flat and Resharing. -/
/-- The oracles O of a form: route reads each of them from the oracles of signing or from further random oracles Z with the law ν, and up
and down name these among O. -/
structure Routing (O : Type) (RO : O → Type) where
  (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (route : (z : O) → Prog (Oracle ⊕ Z) (Two Oracle.Ans V) (RO z))
  (up : (z : Oracle) → Prog O RO z.Ans) (down : (z : Z) → Prog O RO (V z))
def Routing.alone : Routing Oracle Oracle.Ans := ⟨Empty, Empty.elim, nofun, fun z => call (Sum.inl z), call, nofun⟩
def Routing.beside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Routing (Oracle ⊕ Z) (Two Oracle.Ans V) :=
  ⟨Z, V, ν, call, fun z => call (Sum.inl z), fun z => call (Sum.inr z)⟩
/-- The later game keeps the table of its further oracles in its state. -/
def Later.over {O D α : Type} {RO : O → Type} (F : Later O RO D α) (ρ : Routing O RO) : After D α where
  S := F.S × ((z : ρ.Z) → Option (ρ.V z))
  Q := F.Q
  R := F.R
  isOracle := F.isOracle
  init := (F.init, fun _ => none)
  answer x s := (fun r => (r.1.1, r.1.2, r.2)) <$> ((F.answer x s.1).via ρ.route).serve (keeps ρ.ν) s.2
  store y s := (F.store y s.1, s.2)
  last a s := Prod.fst <$> ((F.last a s.1).via ρ.route).serve (keeps ρ.ν) s.2
/-- The later game draws its first state from μ at its first move, and takes earlier stores then. -/
def Later.drawn {O D α : Type} {RO : O → Type} (F : Later O RO D α) (μ : PMF F.S) : Later O RO D α :=
  let ready : List (Stored D) ⊕ F.S → PMF F.S := Sum.elim (fun l => μ.map (l.foldr F.store)) .pure
  { F with
    S := List (Stored D) ⊕ F.S
    init := .inl []
    answer x s := do let r ← F.answer x (← sample (ready s)); pure (r.1, .inr r.2)
    store y := Sum.map (y :: ·) (F.store y)
    last a s := do F.last a (← sample (ready s)) }
/-- A move costs one call of an oracle if it is marked as one, and else k calls at most. -/
def Later.Calls {O D α : Type} {RO : O → Type} (F : Later O RO D α) (k : ℕ) : Prop :=
  ∀ x s, Law.Calls (fun _ => true) (F.answer x s) (if F.isOracle x then 1 else k)

variable (T N : ℕ) (C : Finset Party)
/-- A party holds no key for a place outside the committee. -/
def inside (p : Secrets) : Secrets := { p with keys := fun j => if j.val < N then p.keys j else 0 }
/-- The T least honest parties. -/
def least : Finset Party := {j ∈ honest N C | #{k ∈ honest N C | k < j} < T}
/-- The value at 0 of the polynomial through their shares, if there are T honest parties and no share is missing. -/
def Formed.key (f : Formed) : Option RQ := let S := least T N C
  if T ≤ #(honest N C) ∧ ∀ j ∈ S, (f j).isSome then some (∑ j ∈ S, lagrange S j • (f j).getD 0) else none
end Graupel.Keygen.Joins
