import Adaptive.Statement.Views

/-!
# A virtual party in place of the honest parties

The parties of a session hold uniform shares of a total, and coins of their own. Under a label a
party posts a value that is a function of its share and coins. It is one function for all parties,
and it need not be additive. A weight of one party, such as a Lagrange weight, must already lie in
its share. A read shows the sum of these values over the parties that are honest now, once all of them have
posted. A corruption shows the share and coins of the party. The simulator does not know the
total, nor who will be corrupted. It draws a pool with one element fewer than there are parties,
and asks one *virtual* party, whose share completes the total, for its value at closed labels.
-/

namespace Adaptive.Virtual

open Finset

variable {m : ℕ} {L U X Γ : Type} [DecidableEq L] [AddCommGroup U] [AddCommMonoid Γ]

/-- A party posts under a label, the adversary reads a label, or it corrupts a party. -/
inductive Act (m : ℕ) (L : Type)
  | post (i : Fin (m + 1)) (ℓ : L)
  | read (ℓ : L)
  | corrupt (i : Fin (m + 1))
  deriving DecidableEq

/-- A sum, the share and coins of a party, or nothing. -/
inductive Out (U X Γ : Type)
  | sum (y : Γ)
  | state (e : U × X)
  | nothing

/-- The corrupted parties in the order of their first corruption, oldest first. -/
def order : List (Act m L) → List (Fin (m + 1))
  | [] => []
  | .corrupt i :: as => if i ∈ order as then order as else order as ++ [i]
  | _ :: as => order as

/-- Each party that is honest now has posted under the label. -/
def Closed (as : List (Act m L)) (ℓ : L) : Prop := ∀ i, i ∉ order as → Act.post i ℓ ∈ as

instance (as : List (Act m L)) (ℓ : L) : Decidable (Closed as ℓ) := by unfold Closed; infer_instance

/-- Shares of the total, and coins. -/
abbrev RealTape (m : ℕ) (X : Type) (total : U) :=
  {u : Fin (m + 1) → U // ∑ i, u i = total} × (Fin (m + 1) → X)

/-- The real system: each party owns its share and coins from the start. -/
def real (f : L → U × X → Γ) (total : U) : System (Act m L) (Out U X Γ) (RealTape m X total)
  | _, .post _ _, _ => .nothing
  | as, .read ℓ, t =>
    if Closed as ℓ then .sum (∑ i with i ∉ order as, f ℓ (t.1.1 i, t.2 i)) else .nothing
  | _, .corrupt i, t => .state (t.1.1 i, t.2 i)

/-- The simulator. It holds the pool and calls the virtual party through `box`. The party that is
corrupted in place `j` gets element `j` of the pool. -/
def simulator (f : L → U × X → Γ) (box : L → Γ) : System (Act m L) (Out U X Γ) (Fin m → U × X)
  | _, .post _ _, _ => .nothing
  | as, .read ℓ, p =>
    if Closed as ℓ then .sum (box ℓ + ∑ j : Fin m with (order as).length ≤ j.val, f ℓ (p j))
    else .nothing
  | as, .corrupt i, p =>
    if e : (order (.corrupt i :: as)).idxOf i < m then .state (p ⟨_, e⟩) else .nothing

/-- The virtual party: its share is the total less the shares in the pool, and it has coins `ξ`. -/
def virtual (f : L → U × X → Γ) (total : U) (p : Fin m → U × X) (ξ : X) (ℓ : L) : Γ :=
  f ℓ (total - ∑ j, (p j).1, ξ)

/-- The ideal system: the simulator beside the virtual party. -/
def ideal (f : L → U × X → Γ) (total : U) : System (Act m L) (Out U X Γ) ((Fin m → U × X) × X) :=
  fun as a t => simulator f (virtual f total t.1 t.2) as a t.1

/-- The labels at which the simulator calls the virtual party: those read while closed. -/
def Called : List (Act m L) → L → Prop
  | [], _ => False
  | a :: as, ℓ => (a = .read ℓ ∧ Closed as ℓ) ∨ Called as ℓ

/-- **Virtual party.** For each total, an event that leaves one party honest has the same chance
in both systems, for each environment. -/
def Claim : Prop :=
  ∀ (m : ℕ) (L U X Γ : Type) [DecidableEq L] [AddCommGroup U] [Fintype U] [DecidableEq U]
    [Fintype X] [AddCommMonoid Γ] (f : L → U × X → Γ) (total : U)
    (env : Env (Act m L) (Out U X Γ)) (n : ℕ) (W : List (Act m L × Out U X Γ) → Prop),
    (∀ v, W v → ∃ h, h ∉ order (v.map Prod.fst)) →
    chance (real f total) env n W = chance (ideal f total) env n W

/-- **What the virtual party is asked.** The simulator reads the virtual party at called labels
alone, and each party that is never corrupted has posted under each called label. -/
def CallsClaim : Prop :=
  ∀ (m : ℕ) (L U X Γ : Type) [DecidableEq L] [AddCommMonoid Γ] (f : L → U × X → Γ)
    (as : List (Act m L)),
    (∀ (box box' : L → Γ) (p : Fin m → U × X), (∀ ℓ, Called as ℓ → box ℓ = box' ℓ) →
      replay (simulator f box) p as = replay (simulator f box') p as) ∧
    ∀ ℓ, Called as ℓ → ∀ h, h ∉ order as → Act.post h ℓ ∈ as

end Adaptive.Virtual
