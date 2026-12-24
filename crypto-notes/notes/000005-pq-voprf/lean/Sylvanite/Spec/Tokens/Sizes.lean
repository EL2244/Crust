import Sylvanite.Spec.Tokens.Ind
import Sylvanite.Spec.Tokens.Shipped
/-! The MAC keys of the game of Spec/Tokens/Desk.lean, the counts that bound its adversary, and the bound. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind

variable (l : Limits)

/-- Uniform MAC keys, one for each store. -/
def own (n : ℕ) : Fin (l.stores + 1) := .ofNat _ n
@[reducible] def secrets (keys : Whole.Keys (Fin (l.stores + 1))) : Secrets :=
  ⟨fun n => .make _ (List.ofFn fun i : Fin 32 => ⟨keys (own l n) i⟩)⟩
noncomputable def keying {α} (f : Secrets → PMF α) : PMF α := (PMF.uniformOfFintype _).bind fun keys => f (secrets l keys)

end Sylvanite.Tok.Ind

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Final.Model

/-- With `y = (n, m, T)`: `A` makes `n` hash calls, each worth `κ`, and `m` calls of engine.rs, counted by `v`; `T` bounds
the work of all, with `w` for each call. -/
def Sized {Q R G RG} {M : Model Q R} (v : G → ℕ) (l : Gate.Limits) (κ w : ℕ) (A : M.Adv G RG Bool) (y : ℕ × ℕ × ℕ) : Prop :=
  Model.Hashes A y.1 ∧ Calls A v y.2.1 ∧ y.2.1 < 2 ^ 63 ∧
    (stepCount (κ * y.1 + 2 ^ 30 * y.2.1 + y.2.1) y.2.1 y.2.1).work + w * y.2.1 + l.stores * l.failures * l.windows ≤ y.2.2

/-- The terms of `ClientsShip`, with a MAC key for each store, and one more `ε` and `κ` for simulated requests under one key per reference. A hash
call is worth `z`. -/
noncomputable def loss (ε κ : Count → ℕ → ℝ≥0∞) (δ μ : ℕ → ℕ → ℝ≥0∞) (l : Gate.Limits) (z : ℕ) (y : ℕ × ℕ × ℕ) : ℝ≥0∞ :=
  let n := z * y.1 + 2 ^ 30 * y.2.1 + y.2.1
  let s := stepCount n y.2.1 y.2.1
  δ (l.stores * l.failures * l.windows) y.2.2 + 4 * ε s y.2.2 + κ s y.2.2 + (l.stores + 1) * μ n y.2.1

end Sylvanite.Impl.Tok
