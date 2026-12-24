import Sylvanite.Spec.Quantum
/-!
The proof model for quantum adversaries: vectors, squared length and projections, games with a programmable oracle,
and the operators of the compressed oracle.
-/
open ENNReal
namespace Sylvanite.Quantum

/-- Square root. -/
noncomputable def rt (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (1 / 2 : ℝ)

abbrev Vec (B : Type) := B → ℂ
abbrev Lin (B : Type) := Vec B →ₗ[ℂ] Vec B

section Core
variable {B : Type} [Fintype B]
/-- Squared length. -/
noncomputable def nsq (ψ : Vec B) : ℝ≥0∞ := ∑ b, ‖ψ b‖ₑ ^ 2

/-- The projection on the basis states in `p`. -/
noncomputable def proj (p : B → Prop) : Lin B where
  toFun ψ b := open Classical in if p b then ψ b else 0
  map_add' ψ φ := by funext b; by_cases h : p b <;> simp [h]
  map_smul' c ψ := by funext b; by_cases h : p b <;> simp [h]

end Core

/-! ### Games with a programmable oracle -/

variable {Q : Type} {R : Q → Type}

/-- Classical calls to a programmable oracle. -/
inductive AP (R : Q → Type)
  | ask (q : Q)
  | prog (q : Q) (r : R q)

abbrev APR : AP R → Type
  | .ask q => R q
  | .prog .. => Unit

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

def askP (q : Q) : Comp (AP R) APR (R q) := Comp.ask (Q := AP R) (R := APR) (.ask q)
def progP (q : Q) (r : R q) : Comp (AP R) APR Unit := Comp.ask (Q := AP R) (R := APR) (.prog q r)

/-! ### The compressed oracle -/

/-- Partial functions. -/
abbrev Part (R : Q → Type) := ∀ q, Option (R q)

variable (R) in
/-- The database: one register for each input in `M.D`. -/
abbrev Db (M : Reg Q) := ∀ x : M.D, Option (R x)

variable (R) in
/-- The joint basis of the adversary's register and the database. -/
abbrev Bas (M : Reg Q) := M.W × Db R M

variable {M : Reg Q}

/-- What is known of the oracle: the classical table first, then the database. -/
def view (L : Log Q R) (db : Db R M) : Part R := fun q =>
  (L.get q).or (if h : q ∈ M.D then db ⟨q, h⟩ else none)

/-- A total function that extends `p`. -/
noncomputable def Part.total (p : Part R) : ∀ q, R q := fun q => (p q).getD (Classical.arbitrary _)

/-- `|⊥⟩ - |+⟩`. -/
noncomputable def vec (q : Q) : Option (R q) → ℂ
  | none => 1
  | some _ => -((√(Fintype.card (R q)) : ℝ) : ℂ)⁻¹

/-- The reflection `1 - v v*` on the register of `x`. It swaps `|⊥⟩` and `|+⟩`. -/
noncomputable def swap (x : M.D) : Lin (Bas R M) where
  toFun ψ b := ψ b - vec x.1 (b.2 x) *
    ∑ o : Option (R x.1), vec x.1 o * ψ (b.1, Function.update b.2 x o)
  map_add' ψ φ := by funext b; simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c ψ := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_sub, mul_left_comm]

/-- The register that basis state `w` reads, unless the table already holds the input. -/
def target (L : Log Q R) (q : Query R M) (w : M.W) : Option M.D :=
  match h : q.at' w with
  | some c => if L.get c = none then some ⟨c, q.dom w c h⟩ else none
  | none => none

/-- `swap` on the register that each basis state reads. -/
noncomputable def swapAt (L : Log Q R) (q : Query R M) : Lin (Bas R M) where
  toFun ψ b := (target L q b.1).elim (ψ b) fun x => swap x ψ b
  map_add' ψ φ := by funext b; cases h : target L q b.1 <;> simp [h]
  map_smul' c ψ := by funext b; cases h : target L q b.1 <;> simp [h]

/-- The query, controlled by the view; a fixed value stands in where the view has no entry. -/
noncomputable def ctrl (L : Log Q R) (q : Query R M) : Lin (Bas R M) :=
  LinearMap.funLeft ℂ ℂ fun b => ((q.σ (view L b.2).total).symm b.1, b.2)

/-- An operator on the adversary's register. -/
noncomputable def onW (K : Matrix M.W M.W ℂ) : Lin (Bas R M) where
  toFun ψ b := ∑ w, K b.1 w * ψ (w, b.2)
  map_add' ψ φ := by funext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by funext b; simp [Finset.mul_sum, mul_left_comm]

/-- `|⊥⟩⟨r|` on the register of `x`. -/
noncomputable def take (x : M.D) (r : R x) : Lin (Bas R M) where
  toFun ψ b := if (b.2 x).isNone then ψ (b.1, Function.update b.2 x (some r)) else 0
  map_add' ψ φ := by funext b; cases h : b.2 x <;> simp [h]
  map_smul' c ψ := by funext b; cases h : b.2 x <;> simp [h]

/-- Games that may also measure functions of the view. -/
abbrev GameX (R : Q → Type) (M : Reg Q) (β : Type) :=
  Comp ((Op R M ⊕ AP R) ⊕ (Part R → β)) (SumR (SumR OpR APR) fun _ => β)

variable (R M) in
/-- The initial vector: the adversary's state and the empty database. -/
noncomputable def start : Vec (Bas R M) := fun b =>
  open Classical in if b.2 = fun _ => none then M.init.1 b.1 else 0

/-- A classical program that reads the oracle. -/
def reads {α : Type} (p : Comp Q R α) : Comp (AP R) APR α := p.subst askP

end Sylvanite.Quantum
