import Pingo.Robust.Statement.Design
import Pingo.Robust.Statement.Late

/-! # Robust Pingo: the end on a ramp, with exponents that are drawn at the turn -/
noncomputable section
namespace Pingo.Robust
open Finset Common JointTest

/-- In the design a name is a signer set. -/
def sets (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (k n : ℕ) : Naming (T := test Γ C h some k n) exponents :=
  ⟨Team Γ, Prod.mk, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ => rfl⟩

/-- **The end on a ramp, with exponents at the turn**, for each fixed distribution `μ`, the uniform one among them. Dealer, handed values and problems are those of `OnRamp`, and the limits of `OnRamp` and `Late` hold.
The solvers draw from `μ` once for each attempt, which is not priced, so the claim has content for a `μ` that is cheap to sample. The price `Q_h 2⁻²⁵⁴` of the protocol's turn (`2⁻⁷⁴` at the cap, above the
term `2^(-94.8)` from `Q_h = 2¹⁶⁰` on) is left out of the bound. -/
def LateOnRamp : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Coin.Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) (some : 0 < ρ.active)
  (N : Test.Counts) (q m k n : ℕ), ρ ∈ rows → C ⊆ U → #U = ρ.f → Capped ρ N q m k n →
  let K := rampOf ρ; let shape := Rate.rampRule ρ; let deal := given (K.deal ρ shape) (AllPass ρ)
  let P := sets (design ρ h Scores.printed Pair (deal.map Prod.swap)) C (K.handed shape U C) some k n
  ∀ A : P.Player, A.Calls q m → ∀ μ : PMF (Fin ρ.N → ZMod 512),
  let B := forger exponents N (P.early μ N A); let x := P.forgery μ N deal A
  let st := World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)
  x ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (0.4 : ℝ) * max (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) + st) (1 / 2 ^ 192) ∧
  ∀ a : ℝ × ℝ, 0 < a.1 → a.1 ≤ 7.2 → 0 < a.2 → a.2 ≤ 1.475 →
    x ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (0.4 : ℝ) * max (mlweC a (normalForm (K.rounded U a (accepting B))) + st) (1 / 2 ^ 192)

end Pingo.Robust
