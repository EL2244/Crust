import Common.Tools.Law
import Common.Tools.Mean

/-! Programs that peek at a hidden value: comparison of two worlds log by log, and a union bound at marked peeks. -/
noncomputable section
namespace LargeTables.Peeks
open Common Classical
open scoped ENNReal
variable {Q : Type} {R : Q → Type} {α : Type}

abbrev Log (R : Q → Type) := List ((q : Q) × R q)
/-- A hidden value and the answers that it gives. -/
structure World (R : Q → Type) (Ω : Type) where (μ : PMF Ω) (f : Ω → (q : Q) → PMF (R q))
namespace World
variable {Ω Ω' : Type} (W : World R Ω)
def host (ω : Ω) (q : Q) (τ : Log R) : PMF (R q × Log R) := (W.f ω q).map fun r => (r, τ ++ [⟨q, r⟩])
/-- The hidden value, the result and the log. -/
def run (D : Prog Q R α) : PMF (Ω × α × Log R) := W.μ.bind fun ω => (lawWith (W.host ω) D []).map (ω, ·)
/-- The chance that the hidden value gives these answers. -/
def weight (ω : Ω) (τ : Log R) : ℝ≥0∞ := (τ.map fun e => W.f ω e.1 e.2).prod
def mass (φ : Ω → ℝ≥0∞) (τ : Log R) : ℝ≥0∞ := mean W.μ fun ω => W.weight ω τ * φ ω
end World
/-- On each path from the log τ, with any answers, the result and the last log meet I. -/
def Ends (I : α → Log R → Prop) : Prog Q R α → Log R → Prop
  | .ret a, τ => I a τ
  | .draw p k, τ => ∀ b ∈ p.support, Ends I (k b) τ
  | .ask q k, τ => ∀ r, Ends I (k r) (τ ++ [⟨q, r⟩])
/-- On each path each peek meets J, with the log before it. -/
def Asks (J : Log R → Q → Prop) : Prog Q R α → Log R → Prop
  | .ret _, _ => True
  | .draw p k, τ => ∀ b ∈ p.support, Asks J (k b) τ
  | .ask q k, τ => J τ q ∧ ∀ r, Asks J (k r) (τ ++ [⟨q, r⟩])
/-- Some peek of the log meets B, with the log before it and its answer. -/
def Hit (B : Log R → (q : Q) → R q → Prop) (τ : Log R) : Prop := ∃ τ₁ e τ₂, τ = τ₁ ++ e :: τ₂ ∧ B τ₁ e.1 e.2
/-- The sum of c over the peeks of the log. -/
def total (c : Log R → Q → ℝ≥0∞) (τ : Log R) : ℝ≥0∞ := ∑ i : Fin τ.length, c (τ.take i) τ[i].1

/-- Two worlds compare in the mean if they compare on each log on which the program can end. -/
def Compare : Prop := ∀ (Q : Type) (R : Q → Type) (α Ω Ω' : Type) (W : World R Ω) (W' : World R Ω') (D : Prog Q R α) (I : α → Log R → Prop)
  (φ : Ω → α → Log R → ℝ≥0∞) (φ' : Ω' → α → Log R → ℝ≥0∞), Ends I D [] → (∀ a τ, I a τ → W.mass (φ · a τ) τ ≤ W'.mass (φ' · a τ) τ) →
  mean (W.run D) (fun r => φ r.1 r.2.1 r.2.2) ≤ mean (W'.run D) fun r => φ' r.1 r.2.1 r.2.2
/-- A union bound over the peeks. The event may read the hidden value and the answer. -/
def Union : Prop := ∀ (Q : Type) (R : Q → Type) (α Ω : Type) (W : World R Ω) (D : Prog Q R α) (J : Log R → Q → Prop)
  (B : Ω → Log R → (q : Q) → R q → Prop) (c : Log R → Q → ℝ≥0∞), Asks J D [] →
  (∀ τ q, J τ q → W.mass (fun ω => mean (W.f ω q) fun r => ind (B ω τ q r)) τ ≤ c τ q * W.mass 1 τ) →
  mean (W.run D) (fun r => ind (Hit (B r.1) r.2.2)) ≤ mean (W.run D) fun r => total c r.2.2

end LargeTables.Peeks
