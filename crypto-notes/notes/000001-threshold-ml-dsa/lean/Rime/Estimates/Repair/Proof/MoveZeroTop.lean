import Rime.Estimates.Repair.Proof.MoveLidTop
import Rime.Estimates.Repair.Proof.MoveZeroStep
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Moves.Lidded (countable_below first_state val_run on_slack serve_le KL unit unit_ne_top unit_real val_map)
open Rime.Estimates.Repair.Moves.Zeroed (Tied Step step_all refused_quiet follow_le follow_stays rest)
open scoped ENNReal
variable [M : Caps]
theorem zeros (_ : Tools) : Zeros := fun G T c _ _ _ A _ _ fit _ _ => by
  have := countable_below fit.count
  show (opened T c).chance ((moves 4 T).run A) ≤ (opened T c).chance ((moves 5 T).run A) + _
  have e : (M.messages : ℝ) / 2 ^ 256 = ((M.messages : ℝ≥0∞) * unit).toReal := by
    rw [ENNReal.toReal_mul, unit_real, ENNReal.toReal_natCast, mul_one_div]
  rw [opened_eq, e]
  refine on_slack _ (ENNReal.mul_ne_top (by simp) unit_ne_top) (first_state c) fun g y hy => ?_
  rw [val_run, val_run]
  have er : (M.messages : ℝ≥0∞) * unit = rest (⟨y.1, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩ : Over G) := by
    simp only [rest, List.length_nil, Nat.sub_zero]
  rw [er]
  refine serve_le (K := KL g) (K' := KL g) (fun s w s' w' => s' = s ∧ w'.1 = w.1 ∧ Tied s w.1 w.2 w'.2)
    (fun _ : Over G => False) rest (fun _ _ => PMF.coe_le_one ..) (fun _ _ d => d.elim) (fun _ _ d => d.elim) ?_ ?_ _ _ _ _ _
    ⟨rfl, rfl, ?_⟩
  · rintro a s ⟨t, U⟩ s' ⟨t', U'⟩ ⟨e1, e2, -⟩
    subst s'
    dsimp only at e2
    subst t'
    exact le_self_add
  · rintro x s ⟨t, U⟩ s' ⟨t', U'⟩ F F' ⟨e1, e2, h⟩ one dead next
    subst s'
    dsimp only at e2
    subst t'
    by_cases l : s.lost = true
    · rw [show (moves 4 T).host x s = _ from if_pos l, show (moves 5 T).host x s = _ from if_pos l, val_map, val_map]
      refine follow_le (refused_quiet x).1 (follow_stays g (refused_quiet x).2 t t ⟨rfl, rfl, rfl, rfl⟩) h.2.off
        fun a t' X X' ke cx => next a s (t', X) s (t', X') ⟨rfl, rfl, h.same cx ke ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩⟩
    · rw [show (moves 4 T).host x s = _ from if_neg l, show (moves 5 T).host x s = _ from if_neg l]
      exact step_all fit.wide x g s t U U' F F' ⟨one, fun r s₁ t₁ X X' h₁ => next r s₁ (t₁, X) s₁ (t₁, X') ⟨rfl, rfl, h₁⟩⟩ h
  · rw [hy]
    exact ⟨⟨rfl, rfl, nofun, rfl, nofun, nofun, List.nodup_nil, ⟨Nat.zero_le _, nofun⟩⟩,
      ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nofun⟩⟩
end Rime.Estimates.Repair.Moves
