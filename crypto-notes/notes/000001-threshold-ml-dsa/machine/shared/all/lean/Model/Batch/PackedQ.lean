import Model.Batch.PackedCommit
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys

variable {F K E : Type} [Field F] [Field K] [Field E] {ι : Type} [DecidableEq ι]

theorem comb_sound_moves [FinT E] {Ω : Type} [FinT Ω] {pt : ι → E} {H : List ι} (hH : Distinct pt H) {d : Nat}
    (hl : d + 1 ≤ H.length) (n : Nat) (act : E → Ω → Ω) (inj : ∀ δ ω ω', act δ ω = act δ ω' → ω = ω') (a : Ω → Nat → E → E)
    (bl : Ω → E → E) (γ : Ω → E) (e : ∀ δ ω, a (act δ ω) = a ω ∧ bl (act δ ω) = bl ω ∧ γ (act δ ω) = γ ω + δ)
    (Av : Ω → Prop) (hA : ∀ δ ω, Av (act δ ω) ↔ Av ω) :
    PrOn Av (fun ω => (∃ k, k < n ∧ ¬ Cons pt d H fun j => a ω k (pt j)) ∧ Cons pt d H fun j => comb (bl ω) n (a ω) (γ ω) (pt j))
      n (card E) := by
  refine averaging_on _ Av act inj hA n fun ω _ => ?_
  by_cases hf : ∃ k, k < n ∧ ¬ Cons pt d H fun j => a ω k (pt j)
  · have := comb_count hH hl (bl ω) n (a ω) hf
    rw [← cnt_comp_inj _ (γ ω + ·) fun x y h => by grind] at this
    exact Nat.le_trans (cnt_mono fun δ h => by have := h.2; rwa [(e δ ω).1, (e δ ω).2.1, (e δ ω).2.2] at this) this
  · rw [cnt_eq_zero fun δ h => hf (by have := h.1; rwa [(e δ ω).1] at this)]; omega

end MM.Packed
