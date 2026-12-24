import Gyre.Records.Statement.Real
/-! # The number of a record is one to one -/
noncomputable section
namespace Gyre.Records
open Common Classical
open Gyre.Engine (Setup Party)
open Gyre.Reshare (Committee)
variable {p : Setup} {π : Primitives}

instance : Countable (Committee p) :=
  Function.Injective.countable (f := fun c : Committee p => (c.members, c.point, c.T, c.f)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
theorem Record.countable (h : Countable π.kem.EK) : Countable (Record p π) :=
  Function.Injective.countable (f := fun R : Record p π => (R.label, R.com, R.keys)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e; rfl
theorem Record.number_injective (h : Countable π.kem.EK) : Function.Injective (Record.number : Record p π → ℕ) :=
  epsilon_spec (p := fun f : Record p π → ℕ => f.Injective) (@exists_injective_nat _ (Record.countable h))
/-- The setting and the record follow from their pair. -/
theorem Record.pair_inj (h : Countable π.kem.EK) {R R' : Record p π} {r r' : ℕ} (e : Nat.pair r R.number = Nat.pair r' R'.number) :
    r = r' ∧ R = R' :=
  (Nat.pair_eq_pair.1 e).imp id fun e => Record.number_injective h e
end Gyre.Records
