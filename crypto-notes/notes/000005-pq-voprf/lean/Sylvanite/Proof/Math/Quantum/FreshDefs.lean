import Sylvanite.Proof.Math.Quantum.Defs
/-! Definitions for resampling and one-way to hiding. -/
open ENNReal
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β X : Type} {RX : X → Type}

/-- The result and the calls of `p`, newest first, when every call gets a fresh answer. -/
noncomputable def fresh : Comp Q R α → PMF (α × Log Q R)
  | .pure a => PMF.pure (a, [])
  | .query q k => (unif R q).bind fun r => (fresh (k r)).map fun o => (o.1, o.2 ++ [⟨q, r⟩])
  | .sample p k => p.bind fun b => fresh (k b)

/-- The expected sum of `a` over the calls of `p` in that run. -/
noncomputable def wt (a : Q → ℝ≥0∞) : Comp Q R α → ℝ≥0∞
  | .pure _ => 0
  | .query q k => a q + Ex (unif R q) fun r => wt a (k r)
  | .sample p k => Ex p fun b => wt a (k b)

/-- The expected number of calls at `x`. -/
noncomputable def hits (p : Comp Q R α) (x : Q) : ℝ≥0∞ := wt (fun q => if q = x then 1 else 0) p

open Classical in
/-- The expected number of calls at an input in `A` or asked before. -/
noncomputable def reps : Comp Q R α → Set Q → ℝ≥0∞
  | .pure _, _ => 0
  | .query q k, A => (if q ∈ A then 1 else 0) + Ex (unif R q) fun r => reps (k r) (insert q A)
  | .sample p k, A => Ex p fun b => reps (k b) A

/-- On every path the calls are distinct and lie in `S`. -/
inductive Within : Comp Q R α → Set Q → Prop
  | pure (a S) : Within (.pure a) S
  | query (q k S) : q ∈ S → (∀ r, Within (k r) (S \ {q})) → Within (.query q k) S
  | sample {γ : Type} (p : PMF γ) (k S) : (∀ b ∈ p.support, Within (k b) S) → Within (.sample p k) S

/-- The weight of the basis states that know some input in `S`. -/
noncomputable def known (S : Set Q) (L : Log Q R) (ψ : Vec (Bas R M)) : ℝ≥0∞ :=
  nsq (proj (fun b => ∃ q ∈ S, view L b.2 q ≠ none) ψ)

/-- The calls of a game with measurements of the view. -/
abbrev SigX (R : Q → Type) (M : Reg Q) (β : Type) := (Op R M ⊕ AP R) ⊕ (Part R → β)
abbrev SigXR (R : Q → Type) (M : Reg Q) (β : Type) : SigX R M β → Type :=
  SumR (SumR OpR APR) fun _ => β

/-- Games with further calls `X`. -/
abbrev GameY (R : Q → Type) (M : Reg Q) (β X : Type) (RX : X → Type) :=
  Comp (SigX R M β ⊕ X) (SumR (SigXR R M β) RX)

/-- `coX`, with `k` for the further calls. -/
noncomputable def coY (k : ∀ x, Log Q R → KProg (Bas R M) (RX x × Log Q R)) :
    ∀ x : SigX R M β ⊕ X, Log Q R → KProg (Bas R M) (SumR (SigXR R M β) RX x × Log Q R)
  | .inl x, L => coX x L
  | .inr x, L => k x L

/-- A classical program that reads the compressed oracle. -/
noncomputable def readK (p : Comp Q R α) (L : Log Q R) : KProg (Bas R M) (α × Log Q R) :=
  p.sim cread L

/-- Draws an answer and a table, and programs the table. -/
noncomputable def progK (μ : PMF (α × Log Q R)) (L : Log Q R) : KProg (Bas R M) (α × Log Q R) :=
  (fun o => (o.1, o.2 ++ L)) <$> Comp.coin μ

/-- Draws the same and drops the table. -/
noncomputable def dropK (μ : PMF (α × Log Q R)) (L : Log Q R) : KProg (Bas R M) (α × Log Q R) :=
  (fun o => (o.1, L)) <$> Comp.coin μ

/-- `g` does not look at the entries in `rel`. -/
def Ignores (rel : Q → Prop) (g : Part R → β) : Prop :=
  ∀ p p' : Part R, (∀ q, ¬ rel q → p q = p' q) → g p = g p'

open Classical in
/-- Counts the measurements that look at `rel`. -/
noncomputable def wLook (rel : Q → Prop) : SigX R M β ⊕ X → ℕ
  | .inl (.inr g) => if Ignores rel g then 0 else 1
  | _ => 0

open Classical in
/-- Counts superposition queries and classical reads in `rel`. -/
noncomputable def wRead (rel : Q → Prop) : SigX R M β ⊕ X → ℕ
  | .inl (.inl (.inl (.query _))) => 1
  | .inl (.inl (.inr (.ask q))) => if rel q then 1 else 0
  | _ => 0

/-- Counts the further calls only. -/
def wX (w : X → ℕ) : SigX R M β ⊕ X → ℕ := Sum.elim (fun _ => 0) w

/-- The run in which drawn tables are dropped. It keeps the hidden table: the entries drawn and
not programmed since. -/
noncomputable def hidK (μ : ∀ x, PMF (RX x × Log Q R)) : ∀ x : SigX R M β ⊕ X,
    Log Q R × Log Q R → KProg (Bas R M) (SumR (SigXR R M β) RX x × (Log Q R × Log Q R))
  | .inl (.inl (.inr (.prog q r))), s => .pure ((), s.1.filter (·.1 ≠ q), ⟨q, r⟩ :: s.2)
  | .inl x, s => (fun o => (o.1, s.1, o.2)) <$> coX x s.2
  | .inr x, s => (fun o => (o.1, o.2 ++ s.1, s.2)) <$> Comp.coin (μ x)

/-- The inputs of a table. -/
def keys (L : Log Q R) : Set Q := {q | L.get q ≠ none}

open Classical in
/-- The weight that a call puts on the set `S`. -/
noncomputable def onSet (S : Set Q) : SigX R M β ⊕ X → Vec (Bas R M) → ℝ≥0∞
  | .inl (.inl (.inl (.query q))), ψ => nsq (proj (fun b => ∃ c ∈ S, q.at' b.1 = some c) ψ)
  | .inl (.inl (.inr (.ask q))), ψ => if q ∈ S then nsq ψ else 0
  | _, _ => 0

/-- Given the answer, the table holds each input with probability at most `p`. -/
def Hidden (μ : PMF (α × Log Q R)) (p : ℝ≥0∞) : Prop :=
  ∀ x a, Pr μ (fun o => o.1 = a ∧ o.2.get x ≠ none) ≤ p * Pr μ fun o => o.1 = a

end Sylvanite.Quantum
