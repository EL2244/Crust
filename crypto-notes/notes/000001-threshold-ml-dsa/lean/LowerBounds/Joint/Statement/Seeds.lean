import LowerBounds.Joint.Statement.Nonce

/-!
# Helpers with free shared seeds

Statements only; `LowerBounds.Joint.Main` proves each claim.

Let any set of parties share truly random strings for free, as after the hybrid step that replaces a PRF on shared keys. Two coalitions hold shares of a value that lies in a small set `J` of a
finite group, such as a box modulo `q`. If each share hides the value, each is nearly uniform on the group, and yet the two
add up to a point of `J`. So they have much in common, and only messages of parties outside both coalitions can supply it.
-/

noncomputable section
open Finset

namespace LowerBounds.Joint

/-- One public message. All randomness falls in four independent classes: `R₀` is known to both coalitions (the key
included), `R₁` to the first only, `R₂` to the second only, and `R₃` to neither. A helper may read all of it. -/
inductive Cast (R₀ R₁ R₂ R₃ M : Type)
  | first (m : R₀ → R₁ → List M → M)
  | second (m : R₀ → R₂ → List M → M)
  | helper (m : R₀ × R₁ × R₂ × R₃ → List M → M)

namespace Cast
variable {R₀ R₁ R₂ R₃ M : Type}
/-- The public transcript, newest first. The list of steps is also written newest first. -/
def transcript : List (Cast R₀ R₁ R₂ R₃ M) → R₀ × R₁ × R₂ × R₃ → List M
  | [], _ => []
  | .first m :: P, ω => m ω.1 ω.2.1 (transcript P ω) :: transcript P ω
  | .second m :: P, ω => m ω.1 ω.2.2.1 (transcript P ω) :: transcript P ω
  | .helper m :: P, ω => m ω (transcript P ω) :: transcript P ω
/-- The number of messages that helpers send. -/
def helped : List (Cast R₀ R₁ R₂ R₃ M) → ℕ
  | [] => 0
  | .helper _ :: P => helped P + 1
  | _ :: P => helped P
end Cast

/-- **Helpers must speak.** Let the shares `y₁`, `y₂` in a finite abelian group `G` add up to a point of `J` in every run, let
`H₁`, `H₂` be the entropies of the sum in the eyes of the two coalitions, and let helpers send at most `l` letters of `M`. Then
for every real `a ≥ 1`, `l log₂|M| ≥ (a - 1)/2 (H₁ + H₂) - log₂(∑_χ |∑_{j ∈ J} χ(j)|^a / |G|)`, with `χ` over the characters of
`G`. For a box of side `w` in `ℤ_q^n` the sum over `χ` is a product over coordinates, and the bound approaches
`n log₂(q/w)` as `a` grows, if the deficits of `H₁`, `H₂` from `n log₂ w` fall faster than `1/a`. At `q = 8380417`, `w = 2^20`,
`n = 1280` the best `a` gives 3,838 bits at no deficit, 2,632 at 10 bits and 662 at 100 (computed). -/
def ClaimSeededHelpers : Prop :=
  ∀ {R₀ R₁ R₂ R₃ M G : Type} [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃] [Fintype M] [Nonempty M]
    [AddCommGroup G] [Fintype G] (p₀ : R₀ → ℝ) (p₁ : R₁ → ℝ) (p₂ : R₂ → ℝ) (p₃ : R₃ → ℝ)
    (steps : R₀ → List (Cast R₀ R₁ R₂ R₃ M)) (y₁ : R₀ → R₁ → List M → G) (y₂ : R₀ → R₂ → List M → G) (J : Finset G)
    (l : ℕ) (a : ℝ), (∀ x, 0 < p₀ x) → (∀ x, 0 < p₁ x) → (∀ x, 0 < p₂ x) → (∀ x, 0 < p₃ x) →
    ∑ x, p₀ x = 1 → ∑ x, p₁ x = 1 → ∑ x, p₂ x = 1 → ∑ x, p₃ x = 1 → (∀ r, Cast.helped (steps r) ≤ l) → 1 ≤ a →
    let w (ω : R₀ × R₁ × R₂ × R₃) : ℝ := p₀ ω.1 * (p₁ ω.2.1 * (p₂ ω.2.2.1 * p₃ ω.2.2.2))
    let τ (ω : R₀ × R₁ × R₂ × R₃) : List M := Cast.transcript (steps ω.1) ω
    let Y (ω : R₀ × R₁ × R₂ × R₃) : G := y₁ ω.1 ω.2.1 (τ ω) + y₂ ω.1 ω.2.2.1 (τ ω)
    (∀ ω, Y ω ∈ J) →
    (a - 1) / 2 * (condEnt w (fun ω => (ω.1, ω.2.1, τ ω)) Y + condEnt w (fun ω => (ω.1, ω.2.2.1, τ ω)) Y) -
      Real.logb 2 ((∑ χ : AddChar G ℂ, ‖∑ j ∈ J, χ j‖ ^ a) / Fintype.card G) ≤ l * Real.logb 2 (Fintype.card M)

/-- **The sum over characters for a box.** For `J = J₀ⁿ` in `Hⁿ` the term in `ClaimSeededHelpers` is the `n`-th power of that of
one coordinate. -/
def ClaimBoxCharacters : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H] (n : ℕ) (J₀ : Finset H) (a : ℝ),
    (∑ χ : AddChar (Fin n → H) ℂ, ‖∑ j ∈ Fintype.piFinset fun _ => J₀, χ j‖ ^ a) / Fintype.card (Fin n → H) =
      ((∑ ψ : AddChar H ℂ, ‖∑ j ∈ J₀, ψ j‖ ^ a) / Fintype.card H) ^ n

end LowerBounds.Joint
