import Graupel.Adaptive.Keygen.Statement.Houses
import Graupel.Keygen.Joins.Statement.Committees
import Graupel.Keygen.Joins.Statement.Stores
import Graupel.Keygen.Links.Statement.Committees
import Graupel.Witness.CorrectSpec
/-! # Committees and caps of the claims on key generation can be met

The claims on many committees speak of each list of committees that fit and of each adversary within caps on its calls. Such
committees exist at all sizes. Their tools are made up: the hashes and PRFs are constant, the KEM is a toy and no capsule
is laid out. The adversaries make no call, so the claims on caps show no run. -/
noncomputable section
namespace Graupel.Keygen.Links.Built
open Common

/-- A committee of each size fits, with an evaluator that runs the circuit, and so does one before a later game that lists its stores. -/
def Fitting : Prop := ∀ T N C R, Program.Sized T N C →
  (∃ c : Committee, (c.T, c.N, c.C) = (T, N, C) ∧ c.E.RunsCircuit ∧ c.Ok (2 ^ (-131 : ℝ)) R) ∧
  ∃ c : Joins.Committee Unit, (c.T, c.N, c.C) = (T, N, C) ∧ c.Ok 3 R
/-- An adversary that returns at once meets the caps at 0, in the static games and under adaptive corruption. -/
def Capped : Prop := (∀ l f, Committee.Capped l (fun _ => .ret f) 0 0 0 0 0) ∧
  (∀ (α : Type) (l : List (Joins.Committee α)) a, Joins.Committee.Capped l (fun _ => .ret a) 0 0 0 0 0) ∧
  (∀ T N J (E : Evaluator) (F : Primitives E) n (K₀ : Type) (κ : Channels.Capsule K₀) f,
    Adaptive.Keygen.Made.Counted (N := N) T J F n κ (fun _ => .ret f) 0 0 0 0 0 0) ∧
  ∀ K (T N : Fin K → ℕ) J (E : Evaluator) (F : Primitives E) n (K₀ : Type) (κ : Channels.Capsule K₀) f,
    Adaptive.Keygen.Houses.Counted T N J F n κ (fun _ => .ret f) 0 0 0 0 0 0
def Claims : Prop := Fitting ∧ Capped
end Graupel.Keygen.Links.Built
