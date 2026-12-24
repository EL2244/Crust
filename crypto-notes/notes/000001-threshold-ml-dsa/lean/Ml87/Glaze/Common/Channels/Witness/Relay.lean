import Ml87.Glaze.Common.Channels.Statement
import Common.Laws
-- A copy of `Common.Channels.Witness.Relay`, cut to what is used here, with no constant changed.
/-! # Two lemmas on programs under a fixed table of answers, for proofs alone -/
noncomputable section
namespace Common.Channels.Witness
open Classical Finset Function Suite
variable {Id : Type} [LinearOrder Id] {ρ : Rounds Id} {Γ : Suite ρ} (f : Γ.Input → Γ.Stream)
  (G : ρ.Cx → Id → Γ.Rnd → Γ.Fp × Γ.W)
variable {M β : Type} [AddCommGroup M]
theorem fixed_bind {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw d h ih => show d.bind _ = (d.bind _).bind _; rw [PMF.bind_bind]; exact congrArg _ (funext ih)
  | ask x h ih => exact ih _
theorem fixed_map {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {p : Prog Z V α} {a} (h : fixed g p = .pure a) (k : α → β) :
    fixed g (k <$> p) = .pure (k a) := by
  rw [← bind_pure_comp, fixed_bind, h, PMF.pure_bind]; rfl
variable (a : ρ.At) (n : ℕ)
variable (δ : Id → ρ.D) (r : Id → Γ.Rnd)
end Common.Channels.Witness
