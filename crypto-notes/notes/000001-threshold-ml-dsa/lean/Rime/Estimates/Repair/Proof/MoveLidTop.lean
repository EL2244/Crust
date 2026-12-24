import Rime.Estimates.Repair.Proof.MoveLidMove
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Below answer₁ seeded)
open scoped ENNReal
variable {G : Setting} {T : Signer G}
namespace Lidded
theorem countable_below (h : ∀ x, Countable (T.A x)) (z : Ora T ⊕ Cell G) : Countable (Below T z) := by
  rcases z with (x | x | x | x) | x
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  · infer_instance
  · exact h x
  · infer_instance
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance) | (rename_i x _; cases x <;> infer_instance)
theorem seeded_eq (c : Win) : seeded T c = Game.on (laws Ora.law Cell.law) (seedFirst T c) answer₁ (seedLast T c) := by
  unfold seedFirst seedLast
  simp only [seeded, Game.on, raise_lower]
theorem first_state (c : Win) : Leaves (fun y => y.2 = (⟨0, y.1, none, [], [], [], fun _ => T.empty, []⟩ : Still.State T))
    (seedFirst T c) := by
  simp only [seedFirst, seeded, Game.on, raise_lower]
  exact leaves_bind (leaves_true _) fun _ _ => rfl
theorem long_loses (c : Win) (f : Forgery G) (t : Still.State T) :
    Leaves (· = false) (seedLast T c { f with ctx := List.replicate 256 0 } t) := by
  simp only [seedLast, seeded, Game.on, raise_lower, Still.game]
  refine leaves_via ?_ _
  rcases t.description with _ | p
  · rfl
  refine leaves_bind (leaves_true _) fun o _ => ?_
  rcases o with _ | a
  · rfl
  exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => decide_eq_false fun h =>
    (List.length_replicate (n := 256) (a := 0)).not_lt h.1
variable [M : Caps]
theorem val_run (lv : ℕ) (H : (x : Still.Call T) → Still.State T → PMF (x.Reply × Still.State T)) (fin : Forgery G → Still.State T → ℝ≥0∞)
    (A : Attacker T) (vk t) : val H fin ((moves lv T).run A vk) t = val (mix H Spot.law)
      (fun r w => fin (if r.2.lost then { r.1 with ctx := List.replicate 256 0 } else r.1) w.1)
      ((A vk).serve (moves lv T).host ⟨vk, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩) (t, fun _ => none) :=
  (val_keeps ..).trans ((val_bind _ _ _ _ _).trans ((val_pure ..).trans ((val_bind _ _ _ _ _).trans
    (congrArg (val _ · _ _) (funext fun _ => funext fun _ => val_pure ..)))))
theorem rest_zero : (rest 0).toReal = (M.restores : ℝ) / 2 ^ 256 := by
  rw [rest, ENNReal.toReal_mul, unit_real, Nat.sub_zero, ENNReal.toReal_natCast, mul_one_div]
end Lidded
open Rime.Estimates.Repair.Moves.Lidded
variable [M : Caps]
theorem lids (_ : Tools) : Lids := fun G T c _ _ _ A _ _ fit _ _ => by
  have := countable_below fit.count
  show (opened T c).chance ((moves 6 T).run A) ≤ (seeded T c).chance ((moves 7 T).run A) + _
  rw [opened_eq, ← rest_zero, seeded_eq]
  refine on_slack _ (ENNReal.mul_ne_top (by simp) unit_ne_top) (first_state c) fun g y e => ?_
  rw [val_run, val_run]
  refine serve_le (K := KL g) (K' := KR g) (fun s w s' w' => ∃ m, s' = re s m ∧ w'.1 = w.1 ∧ Tied g s w.1 m w.2 w'.2)
    (fun s : Over G => s.lost = true) (fun s : Over G => rest s.takes) (fun _ _ => PMF.coe_le_one ..) (fun r w d => ?_)
    (fun x s d => ?_) ?_ ?_ _ _ _ _ _ ⟨[], rfl, rfl, ?_, boxes_nil⟩
  · rw [if_pos d]
    by_contra n
    cases leaves_fixed (long_loses c r.1 w.1) g true n
  · rw [show (moves 6 T).host x s = _ from if_pos d]; exact leaves_map _ fun _ => d
  · rintro a s ⟨t, U⟩ _ ⟨_, U'⟩ ⟨m, rfl, rfl, -⟩
    exact le_self_add
  · rintro x s ⟨t, U⟩ _ ⟨_, U'⟩ F F' ⟨m, rfl, rfl, h⟩ one dead next
    have l : ¬ s.lost = true := by simp [h.1.live]
    rw [show (moves 6 T).host x s = _ from if_neg l, show (moves 7 T).host x (re s m) = _ from if_neg l]
    exact step_all fit.le x g s _ m U U' F F' ⟨one, dead, fun r s t m X X' h => next r s (t, X) _ (t, X') ⟨m, rfl, rfl, h⟩⟩ h
  · rw [e]; exact ⟨rfl, rfl, rfl, nofun, rfl, nofun, nofun⟩
end Rime.Estimates.Repair.Moves
