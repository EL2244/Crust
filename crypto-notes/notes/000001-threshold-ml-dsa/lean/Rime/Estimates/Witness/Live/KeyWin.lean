import Rime.Estimates.Model.Signing
import Rime.Estimates.Witness.Live.World
open Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
attribute [local irreducible] keyCheck gaussianSample
theorem wins_by {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l} (a : α)
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s)
    (h₁ : true ∈ (fixed (onGame g) (Γ.last a s)).support) : 0 < Γ.chance fun _ => (fun _ => a) <$> script l := by
  rw [script_eq]
  have key : ∀ (p : Prog Q R (Play R)) s, ((fun _ => a) <$> p).serve Γ.host s = (fun r => (a, r.2)) <$> p.serve Γ.host s := by
    intro p s
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih =>
      show (Γ.host x s >>= fun r => ((fun _ => a) <$> k r.1).serve Γ.host r.2) = _ <$> (Γ.host x s >>= fun r => (k r.1).serve Γ.host r.2)
      simp only [ih]
      generalize Γ.host x s = q
      induction q with
      | ret a => rfl
      | draw q k ih => exact congrArg _ (funext ih)
      | ask x k ih => exact congrArg _ (funext ih)
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine mem_aside Γ.ν g hg _ _ (mem_bind h₀ (mem_bind (a := (a, s)) ?_ h₁))
  rw [key]; exact Live.mem_map (fun r : Play R × Γ.σ => (a, r.2)) h.mem

variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {coin : ℕ → B 8}
abbrev rowW (ρ : Row) (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (coin : ℕ → B 8) : World ρ.n := toyWorld ρ.n C h (rowF ρ coin)
def sess0 {W : World ρ.n} : (x : Masked.Point ρ W) → x.Ans
  | .commit .. | .handle _ | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. | .estimate _ => 0
theorem sess_support {W : World ρ.n} (sess : (x : Masked.Point ρ W) → x.Ans) (x) : sess x ∈ x.law.support := by
  cases x <;> exact PMF.mem_support_uniformOfFintype _
end Rime.Estimates.Live
