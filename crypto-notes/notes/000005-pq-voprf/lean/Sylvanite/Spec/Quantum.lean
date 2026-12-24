import Sylvanite.Spec.Oracle
/-!
Quantum adversaries in the random-oracle model.

A quantum adversary is an oracle program with two more kinds of call, which act on a register of
finite dimension: an instrument (any unitary or measurement) and a superposition query to the
hash function. Calls to the game stay classical. `step` gives the calls their meaning: an
instrument is a coin toss by the Born rule, and a query reads the hash function on all of `M.D`,
which is bookkeeping and not a cost. Theorems hold for every register, with bounds that depend on
neither its dimension nor `M.D`.
-/
open ENNReal Matrix
namespace Sylvanite.Quantum

/-- Unit vectors over the basis `W`. -/
def Ket (W : Type) [Fintype W] := {ψ : W → ℂ // ∑ w, ‖ψ w‖ ^ 2 = 1}

/-- The adversary's register: a finite basis, the finite set of inputs at which it can query in
superposition (for example all strings up to some length), and the initial state. -/
structure Reg (Q : Type) where
  W : Type
  [fin : Fintype W] [dec : DecidableEq W]
  D : Finset Q
  init : Ket W
attribute [instance] Reg.fin Reg.dec

/-- An instrument given by Kraus operators. One operator is a unitary; orthogonal projections are
a measurement. -/
structure Instr (W : Type) [Fintype W] [DecidableEq W] where
  n : ℕ
  K : Fin n → Matrix W W ℂ
  sum : ∑ i, (K i)ᴴ * K i = 1

/-- A superposition query. In basis state `w` it reads the hash function at `at' w`, if anywhere,
and permutes the basis states that read the same input. The standard oracle is `Query.std`. Any
such query is two standard ones (compute the answer, uncompute it) around a circuit for `σ`;
`qrom_viaStd` proves this when all answers lie in one commutative group and are added. -/
structure Query {Q : Type} (R : Q → Type) (M : Reg Q) where
  at' : M.W → Option Q
  σ : (∀ q, R q) → Equiv.Perm M.W
  dom : ∀ w q, at' w = some q → q ∈ M.D
  reads : ∀ H H' w, (∀ q, at' w = some q → H q = H' q) → σ H w = σ H' w
  keeps : ∀ H w, at' (σ H w) = at' w

variable {Q Y : Type} {R : Q → Type} {RY : Y → Type} {W : Type} [Fintype W] [DecidableEq W]

theorem Instr.sum_sq (I : Instr W) (ψ : W → ℂ) :
    ∑ i, ∑ w, ‖(I.K i *ᵥ ψ) w‖ ^ 2 = ∑ w, ‖ψ w‖ ^ 2 := by
  have h : ∀ φ : W → ℂ, ((∑ w, ‖φ w‖ ^ 2 : ℝ) : ℂ) = star φ ⬝ᵥ φ := fun φ => by
    simp [dotProduct, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [h, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  simp only [← dotProduct_mulVec, ← dotProduct_sum, ← sum_mulVec, I.sum, one_mulVec]

/-- `φ` scaled to length one; `ψ` if `φ = 0`. -/
noncomputable def normalize (φ : W → ℂ) (ψ : Ket W) : Ket W :=
  if h : ∑ w, ‖φ w‖ ^ 2 = 0 then ψ else
    ⟨fun w => φ w / (√(∑ w, ‖φ w‖ ^ 2) : ℝ), by
      have : 0 ≤ ∑ w, ‖φ w‖ ^ 2 := by positivity
      simp [div_pow, ← Finset.sum_div, Real.sq_sqrt this, h]⟩

/-- The Born rule: outcome `i` has probability `‖K i ψ‖²` and leaves `K i ψ`, normalised. -/
noncomputable def Instr.born (I : Instr W) (ψ : Ket W) : PMF (Fin I.n × Ket W) :=
  (PMF.ofFintype (fun i => ENNReal.ofReal (∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, I.sum_sq, ψ.2, ofReal_one])).map
    fun i => (i, normalize (I.K i *ᵥ ψ.1) ψ)

/-- The unitary that sends basis state `w` to `e w`. -/
def Ket.perm (e : Equiv.Perm W) (ψ : Ket W) : Ket W :=
  ⟨fun w => ψ.1 (e.symm w), (Equiv.sum_comp e.symm fun w => ‖ψ.1 w‖ ^ 2).trans ψ.2⟩

/-- The calls on the register. -/
inductive Op (R : Q → Type) (M : Reg Q)
  | act (I : Instr M.W)
  | query (q : Query R M)

abbrev OpR {M : Reg Q} : Op R M → Type
  | .act I => Fin I.n
  | .query _ => Unit

/-- A quantum program with register `M` and classical calls `Y`. -/
abbrev Prog (R : Q → Type) (M : Reg Q) (Y : Type) (RY : Y → Type) :=
  Comp (Op R M ⊕ Y) (SumR OpR RY)

/-- The weight that counts a superposition query `a` times and a classical call by `w`. -/
def weight {M : Reg Q} (a : ℕ) (w : Y → ℕ) : Op R M ⊕ Y → ℕ
  | .inl (.act _) => 0
  | .inl (.query _) => a
  | .inr y => w y

variable [DecidableEq Q] [∀ q, Nonempty (R q)] (hash : ∀ q, Comp Y RY (R q))

/-- Reads the hash function at the listed inputs. -/
noncomputable def readAll : List Q → Comp Y RY (∀ q, R q)
  | [] => pure fun _ => Classical.arbitrary _
  | q :: qs => do
    let r ← hash q
    let H ← readAll qs
    pure (Function.update H q r)

/-- One call of a quantum program in state `ψ`. `hash q` is how the calls `Y` read the hash
function at `q`. -/
noncomputable def step {M : Reg Q} :
    ∀ x : Op R M ⊕ Y, Ket M.W → Comp Y RY (SumR OpR RY x × Ket M.W)
  | .inl (.act I), ψ => Comp.coin (I.born ψ)
  | .inl (.query q), ψ => (fun H => ((), ψ.perm (q.σ H))) <$> readAll hash M.D.toList
  | .inr y, ψ => (·, ψ) <$> Comp.ask y

/-- The meaning of a quantum program, as a program over `Y` with no bound on its hash calls. -/
noncomputable def den {M : Reg Q} {α : Type} (c : Prog R M Y RY α) : Comp Y RY α :=
  Prod.fst <$> c.sim (step hash) M.init

/-- The standard query on a register `|x, y⟩`: `x` names an input `q`, or none, and `π q (H q)`
acts on `y`. With XOR for `π` this is `|x, y⟩ ↦ |x, y ⊕ H x⟩`. -/
def Query.std {X A : Type} (M : Reg Q) (e : M.W ≃ X × A) (a : X → Option M.D)
    (π : ∀ q, R q → Equiv.Perm A) : Query R M where
  at' w := (a (e w).1).map (·.1)
  σ H := (e.trans (Equiv.prodShear (Equiv.refl _) fun x =>
    (a x).elim (Equiv.refl A) fun q => π q (H q))).trans e.symm
  dom w q h := by
    cases h' : a (e w).1 <;> simp [h'] at h
    exact h ▸ Subtype.prop _
  reads H H' w h := by
    cases h' : a (e w).1 with
    | none => simp [Equiv.prodShear, h']
    | some q => simp [Equiv.prodShear, h', h q (by simp [h'])]
  keeps H w := by simp [Equiv.prodShear]

end Sylvanite.Quantum
