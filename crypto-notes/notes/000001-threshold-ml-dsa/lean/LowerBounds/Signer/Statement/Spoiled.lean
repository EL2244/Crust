import Mathlib
/-! # Spoiled batches

A committee of `N = 3f + 1` parties prepares its nonces in *batches*. A batch opens products of shared values. Each
product is the value at zero of a polynomial of degree `2f`, however many parties have been named as cheaters, and each
party owes the point of that polynomial at its own place. The batches that are open at one time form a *wave*.

**The model.** The network picks the `N - f` parties whose answers come first, chosen from those not yet named, and
corrupt parties may change theirs. No rule waits for more parties, so a design decides on these answers. It has two
rules. The first opens the products of a batch or refuses to. The second names cheaters, and never an honest party. A
batch is *spoiled* if its products do not open to their values. We grant the design a check that catches each false
value. The check runs once, on the values opened from the first answers, and a batch that fails is opened before a late
answer counts. The committee starts with no evidence.

The only evidence against a cheater comes from opening failed batches. So the rule that names reads the opened batches
alone, each with what the parties sent and what they owed. The rule that opens reads these and the answers, which are
bare field elements, and it must be right on all polynomials of the degree (`Design.OpensAt`).

**The attack** is written out as `attack`. Of the run it reads only which earlier waves were empty. The polynomials are
arbitrary, so they may depend on all that came before. -/
noncomputable section
namespace LowerBounds.Signer.Spoiled
open Classical Finset Function Polynomial

/-- For each party and each product of a batch, the answer if one has come. `J` numbers the products. -/
abbrev Answers (P J F : Type) := P → J → Option F

/-- A failed batch once it is opened: the answers, and the points that the parties owed. -/
structure Opened (P J F : Type) where
  sent : Answers P J F
  owed : P → J → F

/-- The places of the parties `P`, which are distinct and not zero, and the two rules. -/
structure Design (P J F : Type) [Field F] where
  place : P ↪ Fˣ
  opens : List (Opened P J F) → Answers P J F → Option (J → F)
  names : List (Opened P J F) → Finset P

/-- In each wave, the parties whose answers come first, and what each party adds to its point of each product. One choice
serves all batches of a wave. -/
structure Strategy (P J F : Type) where
  first : ℕ → Finset P
  change : ℕ → P → J → F

variable {P J F : Type} [Field F] (D : Design P J F)

/-- The answers `a` of the parties `R` have come, and no others. -/
def come (R : Finset P) (a : P → J → F) : Answers P J F := fun p i => if p ∈ R then some (a p i) else none
/-- The points of the polynomials `Q` at the places of the parties. -/
def Design.points (Q : J → F[X]) : P → J → F := fun p i => (Q i).eval (D.place p : F)
/-- The products. -/
def values (Q : J → F[X]) : J → F := fun i => (Q i).eval 0

/-- Products open at degree `d` from `n` answers, however many are named. If the answers of `n` parties that have not been
named fit polynomials of degree `d`, the rule opens the values of these polynomials or refuses. It may refuse values
that cannot be right, as when a square is expected and the value is not one. A refusal counts as a spoiled batch. -/
def Design.OpensAt (d n : ℕ) : Prop :=
  ∀ E R (Q : J → F[X]), #R = n → Disjoint R (D.names E) → (∀ i, (Q i).natDegree ≤ d) →
    ∀ v, D.opens E (come R (D.points Q)) = some v → v = values Q

/-- No honest party is ever named, whichever `f` parties are corrupt. An honest party answers truly or late. This leaves
out designs that drop a pair of parties of which one is honest. -/
def Design.NamesNoHonest (f : ℕ) : Prop :=
  ∀ (K : Finset P) E, #K ≤ f → (∀ o ∈ E, ∀ p ∉ K, ∀ i v, o.sent p i = some v → v = o.owed p i) → D.names E ⊆ K

/-- Each party with a false answer in an opened batch is named. -/
def Design.NamesEachCheater : Prop :=
  ∀ E, ∀ o ∈ E, ∀ p i v, o.sent p i = some v → v ≠ o.owed p i → p ∈ D.names E

/-- `n` parties answer in each wave, and only parties of `C` change their points. -/
def Strategy.Legal (A : Strategy P J F) (C : Finset P) (n : ℕ) : Prop :=
  ∀ k, #(A.first k) = n ∧ ∀ p ∉ C, A.change k p = 0

variable (A : Strategy P J F)

/-- The batch with the polynomials `Q` in wave `k`. -/
def batch (k : ℕ) (Q : J → F[X]) : Opened P J F := ⟨come (A.first k) (D.points Q + A.change k), D.points Q⟩

/-- After the evidence `E`, the products of this batch do not open to their values. -/
def Spoils (E : List (Opened P J F)) (k : ℕ) (Q : J → F[X]) : Prop := D.opens E (batch D A k Q).sent ≠ some (values Q)

/-- The batches opened before wave `k`, when `W k` lists the batches of wave `k`. -/
def evidence (W : ℕ → List (J → F[X])) : ℕ → List (Opened P J F)
  | 0 => []
  | k + 1 => evidence W k ++ ((W k).filter fun Q => Spoils D A (evidence W k) k Q).map (batch D A k)

/-- Named parties are ignored: the first answers are those of parties that have not been named. -/
def Ignores (W : ℕ → List (J → F[X])) : Prop := ∀ k, Disjoint (A.first k) (D.names (evidence D A W k))

/-- The number of waves before wave `k` that hold a batch. -/
def spent {α : Type} (W : ℕ → List α) (k : ℕ) : ℕ := #((range k).filter fun n => W n ≠ [])

/-- The corrupt parties are `c 0, .., c (f - 1)`, and `h` is honest. In wave `k` it is the turn of `c (u k)`, which adds 1
to its point of product `j` in each batch. The other corrupt parties are silent, and `h` is delayed. Once each corrupt
party has had its turn, the honest parties alone answer. -/
def attack [Fintype P] {f : ℕ} (c : Fin f → P) (h : P) (j : J) (u : ℕ → ℕ) : Strategy P J F where
  first k := (univ.image fun i : Fin f => if i.val = u k then h else c i)ᶜ
  change k p i := if (∃ n : Fin f, n.val = u k ∧ c n = p) ∧ i = j then 1 else 0

/-- The first `u` corrupt parties. -/
def cheated {f : ℕ} (c : Fin f → P) (u : ℕ) : Finset P := (univ.filter fun i : Fin f => i.val < u).image c

/-- Let the turn pass after each wave that holds a batch. The attack is legal, `h` is the only honest party that it
delays, and no named party answers. It spoils every batch of the first `f` waves that hold one. After `u` such waves the
named parties are among the first `u` corrupt ones, and they are exactly these if the design names each cheater. -/
def Claim : Prop :=
  ∀ (P J F : Type) [Fintype P] [Field F] (D : Design P J F) (f : ℕ) (c : Fin f → P) (h : P) (j : J)
    (W : ℕ → List (J → F[X])), Fintype.card P = 3 * f + 1 → Injective c → h ∉ univ.image c →
    D.OpensAt (2 * f) (Fintype.card P - f) → D.NamesNoHonest f → (∀ k, ∀ Q ∈ W k, ∀ i, (Q i).natDegree ≤ 2 * f) →
    let A : Strategy P J F := attack c h j (spent W)
    A.Legal (univ.image c) (Fintype.card P - f) ∧ (∀ k, (A.first k)ᶜ ⊆ insert h (univ.image c)) ∧ Ignores D A W ∧
    (∀ k, spent W k < f → ∀ Q ∈ W k, Spoils D A (evidence D A W k) k Q) ∧
    (∀ k, D.names (evidence D A W k) ⊆ cheated c (spent W k)) ∧
    (D.NamesEachCheater → ∀ k, D.names (evidence D A W k) = cheated c (spent W k))

/-- The late answer of `h` makes `2f + 2` points. One more point shows that an answer is false, and not which. Let a rule
read `d + 2` answers and nothing else, with no check and no test of values, and let it never give a false value when the
answers of one party alone are false. Then it gives no value once `c` adds 1 to its point of product `j`. A check that can
test candidates does better: it leaves out one party at a time. -/
def Late : Prop :=
  ∀ (P J F : Type) [Field F] (D : Design P J F) (d : ℕ) (R : Finset P) (repair : Answers P J F → Option (J → F)),
    #R = d + 2 → (∀ p (Q : J → F[X]) a, (∀ i, (Q i).natDegree ≤ d) → (∀ q ≠ p, a q = D.points Q q) →
      ∀ v, repair (come R a) = some v → v = values Q) →
    ∀ c ∈ R, ∀ j (Q : J → F[X]), (∀ i, (Q i).natDegree ≤ d) →
      repair (come R (D.points Q + fun p i => if c = p ∧ i = j then 1 else 0)) = none

end LowerBounds.Signer.Spoiled
