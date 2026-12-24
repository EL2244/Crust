import Rime.Proof.Game.Cut
import Rime.Reasons.Statement.Claims
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Shared.Games.Roster.Core (val_cut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {D : Type}

theorem hosts : Host := by
  refine fun ρ W => ⟨fun D τ x k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole D τ x k least weak o => ?_,
    fun D τ x k least weak o => ?_, fun D τ x k least weak o => ⟨o, id, fun _ => rfl⟩⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
theorem fin_eq (τ : Tell ρ W D) (x) (Φ : Face (signer ρ W)) (k : Model.Counts) (least weak) (a : Output ρ W) (n : ℕ) (s : Model.State ρ W × Tab Φ.V) :
    (game τ x Φ k least weak).fin (a, n) s =
      avg (lazy Φ.ν ((final k least weak (a, 0) s.1).via Φ.text) s.2) fun b => indB (b && decide (n ≤ k.qH)) :=
  Model.fin_eq x Φ k least weak a n s
theorem printed_le (τ : Tell ρ W D) (x) (Φ : Face (signer ρ W)) (k : Model.Counts) (least weak) (d) (A : Player Φ D (Output ρ W)) :
    printed τ x Φ k least weak A ≤ chance τ x Φ k least weak (capped k d A) := by
  have pos : 0 ≤ chance τ x Φ k least weak (capped k d A) := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff pos, printed, chance, valued, valued]
  refine avg_le_avg fun y _ => val_cut (p := Sum.isLeft) (N := k.qH) d ?_ ?_ (A y.1.1) 0 _ (Nat.zero_le _)
  · intro a n (s : Model.State ρ W × Tab Φ.V) e
    refine (fin_eq τ x Φ k least weak a n s).trans (le_antisymm ((avg_le_avg fun b _ => ?_).trans (avg_const _ 0).le) bot_le)
    simp [indB, e.not_ge]
  · intro a n (s : Model.State ρ W × Tab Φ.V)
    refine (fin_eq τ x Φ k least weak a n s).le.trans ((avg_le_avg fun b _ => ?_).trans (fin_eq τ x Φ k least weak a 0 s).ge)
    cases b <;> cases decide (n ≤ k.qH) <;> simp [indB]
end Rime.Reasons
