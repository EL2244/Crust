import Twins.LedgerDefinitions
/-! # The unfolding theorem as the ledger theorems use it. Definitions only. -/
namespace LazyTwins.Sys
variable {T : Ty} (S : Sys T) {α Ξ : Type}
/-- Q bounds the entries in classes (counted by sz) up to the first event of ev -/
def UptoX (sz : L T → ℕ) (ev : L T → T.C → T.V → Prop) (P : P T α) (D₀ : L T) (Q : ℕ) : Prop :=
  ∀ r E, Ends P D₀ r E → ∀ D, D <:+ E → Free ev D.tail → sz D ≤ Q
/-- acceptance acc, events ev, error κ at Q; X reads further tables (history proofs), of which G holds -/
structure TwinX [Fintype T.V] (acc : L T → Node T → Prop) (ev : L T → T.C → T.V → Prop) (sz : L T → ℕ) (X : L T → Ξ)
    (G : (T.C → Option T.V) → List (Row T) → Ξ → Prop) (Q : ℕ) (κ : ℝ) : Prop where
  covers : ∀ D c v, S.Clash D c v → ev D c v
  graph : ∀ D us n, S.Keys D → Free ev D → (∀ u ∈ us, acc D u) → S.size D ≤ n →
    S.Graph (get D) us (S.gr D n us) ∧ (S.gr D n us).length ≤ S.size D ∧ G (get D) (S.gr D n us) (X D)
  mono : ∀ D E u, (∀ c v, get D c = some v → get E c = some v) → acc D u → acc E u
  rare : ∀ (α : Type) (P : P T α) D₀, Free ev D₀ → UptoX sz ev P D₀ Q → pr P D₀ (fun E => ¬ (Free ev E ∧ S.size E ≤ Q)) ≤ κ
end LazyTwins.Sys
