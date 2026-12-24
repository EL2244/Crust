import Gyre.Late.Proof.Steps
/-! # Facts of a sane record -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- What the steps read of a sane record. It follows from `Sane`. -/
structure Facts (ν : Fin p.procs → κ.Digest) (ρ : Record κ) : Prop where
  listOf_eq : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ ρ.log → ∃ n, listOf ρ sid = some (job, M, n)
  members_eq : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ ρ.log → ∀ i, ((members ρ sid i).isSome ↔ (M i).isSome) ∧
    (i ∉ p.C → ∀ m ∈ M i, ∃ n, members ρ sid i = some n ∧ ∃ y, ρ.procs[n]? = some y ∧ y.hello = m ∧ y.party = i)
  view_eq : ∀ sid D h u head rest, .datum (.first sid D h u) head ∈ ρ.log →
    view ρ head rest = .dealt D (fun i => (h i).map (header' ρ sid i)) :: rest
  viewAt_eq : ∀ head rest V, Heads ρ head → Chain ρ.log head rest V → viewAt ρ V = view ρ head rest
  name_eq : ∀ sid V rho t a, .datum (.name sid V rho t) a ∈ ρ.log → name' ρ a = ⟨members ρ sid, viewAt ρ V, rho, t⟩
  body_eq : ∀ v d, .datum (.body v) d ∈ ρ.log → body ρ d = v
  gamma_eq : ∀ sid i d a γ, .datum (.dealt sid i d) a ∈ ρ.log → .read (.challenge a) γ ∈ ρ.log → gamma ρ sid i d = γ
  sid_inj : ∀ sid₁ sid₂ j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂, .datum (.list j₁ M₁ o₁ k₁) sid₁ ∈ ρ.log → .datum (.list j₂ M₂ o₂ k₂) sid₂ ∈ ρ.log →
    sid' ρ sid₁ = sid' ρ sid₂ → sid₁ = sid₂
  view_inj : ∀ sid D₁ D₂ g₁ g₂ u₁ u₂ h₁ h₂ r₁ r₂, .datum (.first sid D₁ g₁ u₁) h₁ ∈ ρ.log →
    .datum (.first sid D₂ g₂ u₂) h₂ ∈ ρ.log → view ρ h₁ r₁ = view ρ h₂ r₂ → h₁ = h₂ ∧ r₁ = r₂
  name_inj : ∀ a₁ a₂, (∃ sid V rho t, .datum (.name sid V rho t) a₁ ∈ ρ.log) → (∃ sid V rho t, .datum (.name sid V rho t) a₂ ∈ ρ.log) →
    name' ρ a₁ = name' ρ a₂ → a₁ = a₂
  hello_inj : ∀ (n n' : ℕ) y y', ρ.procs[n]? = some y → ρ.procs[n']? = some y' → y.hello = y'.hello → n = n'
  member_eq : ∀ sid i (n : ℕ) y, ρ.procs[n]? = some y → y.party = i → y.batch.map (·.1) = some sid → ρ.member sid i = some (y, n)
  accepted : ∀ sid i d j v, i ∈ p.C → j ∉ p.C → ρ.Accepted sid i d j v → pointsFor ρ sid i d j = v
  routeG_eq : ∀ a y, Leads ρ a y → routeG ρ a = some y
  routeP_eq : ∀ k sid d u i l y, Pads ρ F Γ H E k sid d u i l y → routeP ρ F Γ H E k sid d u i l = some y
end Gyre.Late
