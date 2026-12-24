import LatticeFold.Setting
/-! The view game, Module-LWE in normal form and the reductions of the theorem on views. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X Lb O : Type}

/-- An adversary with at most k moments left.  It either ends with the effect T of its output 1, or applies a
measurement with the Kraus operators K and, on the outcome h, sends the label U h (none: nothing is sent) and the
register whose basis states have the projectors B h. -/
inductive Adv (E X Lb : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : ℕ → Type 1
  | done {k : ℕ} (T : E →ₗ[ℂ] E) : Adv E X Lb k
  | move {k : ℕ} (H : Type) (fin : Fintype H) (K : H → E →ₗ[ℂ] E) (U : H → Option Lb) (B : H → X → E →ₗ[ℂ] E)
      (next : H → Adv E X Lb k) : Adv E X Lb (k + 1)

/-- The adversary is a quantum process. -/
def Adv.Ok : {k : ℕ} → Adv E X Lb k → Prop
  | _, .done T => Pos T ∧ T ≼ 1
  | _, .move _ _ K _ B nx => (∀ v, ∑ h, ‖K h v‖ ^ 2 ≤ ‖v‖ ^ 2) ∧ ∀ h, Orth (B h) ∧ (nx h).Ok

variable [Fintype X] [Fintype O]
/-- The projector on the basis states with the property Z. -/
def proj (B : X → E →ₗ[ℂ] E) (Z : X → Prop) : E →ₗ[ℂ] E := ∑ x ∈ univ.filter Z, B x

/-- The probability of the output 1.  At the moment after which j moments are left, the challenger checks that the
register is valid for the label (V), ends the game with 0 if not, measures g j of the register and hides the result. -/
def Adv.val (V : Lb → X → Prop) (g : ℕ → X → O) : {k : ℕ} → Adv E X Lb k → E → ℝ
  | _, .done T, v => ev T v
  | k + 1, .move _ _ K U B nx, v => ∑ h, match U h with
    | none => (nx h).val V g (K h v)
    | some u => ∑ o, (nx h).val V g (proj (B h) (fun x => V u x ∧ g k x = o) (K h v))

/-- The adversary that stops at moment j, measures the returned register and outputs whether it has the property Z. -/
def Adv.cut (j : ℕ) (Z : X → Prop) : {k : ℕ} → Adv E X Lb k → Adv E X Lb k
  | _, .done _ => .done 0
  | k + 1, .move H fin K U B nx => .move H fin K U B fun h =>
    if k = j then .done (if (U h).isSome then proj (B h) Z else 0) else (nx h).cut j Z

namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t k : ℕ} {γ : ℝ}

/-- The advantage against Module-LWE in normal form, of rank n with m samples, of the test that outputs 1 with
probability D A b on the challenge (A, b). -/
def advM (χ : Noise γ) (D : Matrix (Fin n) (Fin m) Rp → (Fin m → Rp) → ℝ) : ℝ :=
  |unif (fun A => mean (prodw χ.w) fun ρ : Row χ h m n => D A (c.smp χ A ρ)) - unif fun A => unif (D A)|

/-- An attack on views: the centre 2μ° and the bounds, the pair that each basis state of the register names, an
adversary for each key, and the initial state. -/
structure Attack (R Rp E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (m n t k : ℕ) where
  μ2 : Idx m n t → R
  τ : ℝ
  β : ℝ
  op : X → (Idx m n t → R) × R
  a : Matrix (Fin n ⊕ Fin t) (Fin m) Rp → Adv E X (Fin n ⊕ Fin t → Rp) k
  ψ : E

variable (χ : Noise γ) (𝒜 : Attack R Rp E X m n t k)
/-- The challenger's check under the key A. -/
def valid (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) (U : Fin n ⊕ Fin t → Rp) (x : X) : Prop :=
  c.Opens 𝒜.μ2 𝒜.τ 𝒜.β A U (𝒜.op x)
/-- One run of the game under the key A, where the challenger measures g. -/
def run (g : ℕ → X → O) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) : ℝ := (𝒜.a A).val (c.valid 𝒜 A) g 𝒜.ψ
/-- F: world 0, under the uniform key. -/
def world0 : ℝ := unif fun A => unif fun B => c.run 𝒜 (fun _ _ => ()) (key A B)
/-- F′: world 1, where the view is measured at every moment. -/
def world1 : ℝ := unif fun A => unif fun B => c.run 𝒜 (fun _ x => c.view (𝒜.op x)) (key A B)

/-- The slots of the view that hybrid i measures at moment j. -/
def slots (i j : ℕ) (x : X) : ∀ s, Idx m n t → c.F s :=
  fun s y => if j * f + s < i then c.e (c.view (𝒜.op x) y) s else 0
/-- What hybrid i measures. -/
def hyb (i j : ℕ) (x : X) : (∀ s, Idx m n t → c.F s) × ∀ s, c.F s := (c.slots 𝒜 i j x, 0)
/-- The hybrid before the pair (j, s), with the measurement of slot s of ℓ·W⁽¹⁾ added at moment j. -/
def ext (j : ℕ) (s : Fin f) (l : Fin m → Rp) : ℕ → X → (∀ s, Idx m n t → c.F s) × ∀ s, c.F s :=
  Function.update (c.hyb 𝒜 (j * f + s)) j fun x =>
    (c.slots 𝒜 (j * f + s) j x, Pi.single s (c.dot s l (c.view (𝒜.op x))))

/-- The three experiments for the pair (j, s), under the key A and with the reduction's own half σ and vector ℓ. -/
def expt (ϱ1 : ℝ) (j : ℕ) (s : Fin f) : Fin 3 → Matrix (Fin n ⊕ Fin t) (Fin m) Rp → (Fin t → Row χ h m n) →
    (Fin m → Rp) → ℝ
  | 0, A, _, _ => c.run 𝒜 (c.hyb 𝒜 (j * f + s)) A
  | 1, A, _, l => c.run 𝒜 (c.ext 𝒜 j s l) A
  | 2, A, σ, _ => ((𝒜.a A).cut j fun x => c.Loud χ 𝒜.μ2 ϱ1 σ (𝒜.op x)).val (c.valid 𝒜 A) (c.hyb 𝒜 (j * f + s)) 𝒜.ψ
/-- Given the top rows A and t rows B: draw σ, Δ and ℓ, add S₁A + E₁ + Δℓᵀ to B, and run the experiment once. -/
def planted (s : Fin f) (φ : Matrix (Fin n ⊕ Fin t) (Fin m) Rp → (Fin t → Row χ h m n) → (Fin m → Rp) → ℝ)
    (A : Matrix (Fin n) (Fin m) Rp) (B : Fin t → Fin m → Rp) : ℝ :=
  mean (roww χ) fun σ => unif fun Δ => unif fun l => φ (key A (B + c.plant χ A σ s Δ l)) σ l
/-- Given the challenge (A, b): put b in row r, uniform rows above it and fresh samples below it. -/
def rowTest (G : Matrix (Fin n) (Fin m) Rp → (Fin t → Fin m → Rp) → ℝ) (r : Fin t)
    (A : Matrix (Fin n) (Fin m) Rp) (b : Fin m → Rp) : ℝ :=
  mean (roww χ) fun σ : Fin t → Row χ h m n => unif fun B : Fin t → Fin m → Rp =>
    G A fun r' => if r' < r then B r' else if r' = r then b else c.smp χ A (σ r')
/-- The reductions: experiment e for the pair (j, s), with the challenge in row r. -/
def reduction (ϱ1 : ℝ) (j : ℕ) (s : Fin f) (e : Fin 3) (r : Fin t) :
    Matrix (Fin n) (Fin m) Rp → (Fin m → Rp) → ℝ :=
  c.rowTest χ (c.planted χ s (c.expt χ 𝒜 ϱ1 j s e)) r
end Cyc
/-- Every adversary is a quantum process and the initial state has weight 1. -/
def Cyc.Attack.Ok {R Rp : Type} {m n t k : ℕ} (𝒜 : Cyc.Attack R Rp E X m n t k) : Prop :=
  (∀ A, (𝒜.a A).Ok) ∧ ‖𝒜.ψ‖ = 1

end LatticeFold
