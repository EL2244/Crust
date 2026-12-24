import Sylvanite.Spec.Math.Quantum.Defs
/-!
Definitions for the compressed oracle: Kraus programs and their expectation `wp`, closed games on the programmable
oracle and their law, and the compressed-oracle queries, reads and measurements.
-/
open ENNReal
namespace Sylvanite.Quantum

section Core
variable {B : Type} [Fintype B] {α β : Type}

/-- A family of Kraus operators; the answer is the index of the one that acts. -/
abbrev Ins (B : Type) := Σ n : ℕ, Fin n → Lin B
abbrev InsR (i : Ins B) : Type := Fin i.1
/-- Programs of Kraus operators and coins. -/
abbrev KProg (B : Type) := Comp (Ins B) InsR

/-- The expectation of `f` on the result and the final vector. -/
noncomputable def wp : KProg B α → (α → Vec B → ℝ≥0∞) → Vec B → ℝ≥0∞
  | .pure a, f, ψ => f a ψ
  | .query i k, f, ψ => ∑ j, wp (k j) f (i.2 j ψ)
  | .sample p k, f, ψ => ∑' b, p b * wp (k b) f ψ

/-- No step of the program increases the total weight. -/
inductive Sub : KProg B α → Prop
  | pure (a) : Sub (.pure a)
  | query (i k) : (∀ ψ, ∑ j, nsq (i.2 j ψ) ≤ nsq ψ) → (∀ j, Sub (k j)) → Sub (.query i k)
  | sample {γ : Type} (p : PMF γ) (k) : (∀ b, Sub (k b)) → Sub (.sample p k)

/-- `f` is a quadratic form between `0` and the squared length. -/
structure Eff (f : Vec B → ℝ≥0∞) : Prop where
  le : ∀ ψ, f ψ ≤ nsq ψ
  smul : ∀ (c : ℂ) ψ, f (c • ψ) = ‖c‖ₑ ^ 2 * f ψ
  tri : ∀ ψ φ, rt (f (ψ + φ)) ≤ rt (f ψ) + rt (f φ)
  par : ∀ ψ φ, f (ψ + φ) + f (ψ - φ) = 2 * f ψ + 2 * f φ

/-- The weight of the final vector times `g` of the result; `g` is often an indicator. -/
noncomputable def out (g : α → ℝ≥0∞) (a : α) (ψ : Vec B) : ℝ≥0∞ := g a * nsq ψ

/-- One operator. -/
def apply (K : Lin B) : KProg B Unit := .query ⟨1, fun _ => K⟩ fun _ => .pure ()

/-- A family indexed by a finite type. -/
noncomputable def measure [Fintype β] (K : β → Lin B) : KProg B β :=
  .query ⟨_, fun j => K ((Fintype.equivFin β).symm j)⟩ fun j => .pure ((Fintype.equivFin β).symm j)

/-- From `ψ`, running `m` in place of `m'` gains at most `d` in amplitude, whatever follows. -/
def Dev (m m' : KProg B α) (ψ : Vec B) (d : ℝ≥0∞) : Prop :=
  ∀ f : α → Vec B → ℝ≥0∞, (∀ a, Eff (f a)) → rt (wp m f ψ) ≤ rt (wp m' f ψ) + d

/-- From `ψ`, every branch of the program ends in `P`. -/
def Always : KProg B α → (α → Vec B → Prop) → Vec B → Prop
  | .pure a, P, ψ => P a ψ
  | .query i k, P, ψ => ∀ j, Always (k j) P (i.2 j ψ)
  | .sample p k, P, ψ => ∀ b ∈ p.support, Always (k b) P ψ

end Core

variable {Q : Type} {R : Q → Type}

/-- A closed game: a quantum program whose classical calls read or program the oracle. -/
abbrev Game (R : Q → Type) (M : Reg Q) := Prog R M (AP R) APR

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The lazily sampled oracle; programming shadows older entries. -/
noncomputable def roP : ∀ x : AP R, Log Q R → PMF (APR x × Log Q R)
  | .ask q, L => ro (unif R) q L
  | .prog q r, L => PMF.pure ((), ⟨q, r⟩ :: L)

/-- The law of the result of a closed game, from the table `L`. -/
noncomputable def law {M : Reg Q} {α : Type} (c : Game R M α) (L : Log Q R := []) : PMF α :=
  ((den askP c).run roP L).map Prod.fst

variable {M : Reg Q}

/-- A superposition query to the compressed oracle. -/
noncomputable def cquery (L : Log Q R) (q : Query R M) : Lin (Bas R M) :=
  swapAt L q ∘ₗ ctrl L q ∘ₗ swapAt L q

/-- A classical read. A new input in `M.D` is decompressed, measured and moved to the table,
which from then on shadows its register. The branch that finds `⊥` is dropped. -/
noncomputable def cread (q : Q) (L : Log Q R) : KProg (Bas R M) (R q × Log Q R) :=
  match L.get q with
  | some r => .pure (r, L)
  | none => (fun r => (r, ⟨q, r⟩ :: L)) <$>
    if h : q ∈ M.D then measure fun r => take ⟨q, h⟩ r ∘ₗ swap ⟨q, h⟩
    else Comp.coin (unif R q)

/-- The calls of a closed game on the compressed oracle. -/
noncomputable def co : ∀ x : Op R M ⊕ AP R, Log Q R →
    KProg (Bas R M) (SumR OpR APR x × Log Q R)
  | .inl (.act I), L => .query ⟨I.n, fun j => onW (I.K j)⟩ fun j => .pure (j, L)
  | .inl (.query q), L => (·, L) <$> apply (cquery L q)
  | .inr (.ask q), L => cread q L
  | .inr (.prog q r), L => .pure ((), ⟨q, r⟩ :: L)

open Classical in
/-- Measures a function of the view. -/
noncomputable def cmeas {β : Type} (g : Part R → β) (L : Log Q R) : KProg (Bas R M) β :=
  Subtype.val <$> measure fun i : (Finset.univ.image fun db : Db R M => g (view L db)) =>
    proj fun b => g (view L b.2) = i.1

noncomputable def coX {β : Type} : ∀ x : (Op R M ⊕ AP R) ⊕ (Part R → β), Log Q R →
    KProg (Bas R M) (SumR (SumR OpR APR) (fun _ => β) x × Log Q R)
  | .inl x, L => co x L
  | .inr g, L => (·, L) <$> cmeas g L

/-- The expectation of `g` on the result of `c`, on the compressed oracle. -/
noncomputable def cval {α : Type} (c : Game R M α) (g : α → ℝ≥0∞) (L : Log Q R)
    (ψ : Vec (Bas R M)) : ℝ≥0∞ := wp (c.sim co L) (out fun o => g o.1) ψ

open Classical in
/-- An upper bound on the number of known inputs in `rel`. -/
noncomputable def size (rel : Q → Prop) (L : Log Q R) (db : Db R M) : ℕ :=
  (L.filter fun e => rel e.1).length +
    (Finset.univ.filter fun x : M.D => rel x ∧ L.get x = none ∧ db x ≠ none).card

/-- Every basis state of `ψ` has at most `s` known inputs in `rel`. -/
def Supp (rel : Q → Prop) (s : ℕ) (L : Log Q R) (ψ : Vec (Bas R M)) : Prop :=
  ∀ b, ψ b ≠ 0 → size rel L b.2 ≤ s

open Classical in
/-- Counts superposition queries, and the classical reads and writes at inputs in `rel`. -/
noncomputable def wq (rel : Q → Prop) : Op R M ⊕ AP R → ℕ :=
  weight 1 fun | .ask q => if rel q then 1 else 0 | .prog q _ => if rel q then 1 else 0

/-- No register outside the table has weight on `⊥` once decompressed. -/
def Valid (L : Log Q R) (ψ : Vec (Bas R M)) : Prop :=
  ∀ x : M.D, L.get x = none → ∀ b, b.2 x = none → swap x ψ b = 0

/-- A classical program on the programmable oracle, inside a game. -/
def inGame {α : Type} (p : Comp (AP R) APR α) : Game R M α :=
  p.subst fun x => Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) (.inr x)

end Sylvanite.Quantum
