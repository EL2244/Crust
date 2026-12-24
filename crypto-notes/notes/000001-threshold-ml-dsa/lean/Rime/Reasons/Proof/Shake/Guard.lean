import Rime.Proof.Shake.FullGuard
import Rime.Reasons.Proof.Base
import Rime.Reasons.Proof.Shake.Plan
open Common.Hop Rime.Model Rime.Reasons Rime.Shake.Guarding
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen
open Rime.Shake.Guarding
namespace Shown
open Rime.Shake.Guarding in
theorem quiet_spill {ρ : Row} {W : World ρ.n} {D hd} (y : Model.Move ρ W) (s) : Quiet D hd (Reasons.shownAt y s) := by
  have one (i) (a : _root_.Rime.Run (setting ρ W)) (r) : Quiet D hd (Run.spill (T := signer ρ W) i a r) := by
    cases a <;> cases r <;> simp only [Run.spill] <;>
    repeat' first
      | with_reducible first | exact Quiet.pure _ | exact quiet_H _ | exact quiet_view .. | apply Quiet.bind | apply Quiet.mapM | intro _
      | dsimp only
  cases y
  case deliver =>
    exact .bind (quiet_test _) fun _ => .bind (quiet_need _) fun _ => .bind (quiet_need _) fun _ =>
      .bind (Fine.bind (one ..) fun _ _ => trivial) fun _ => .pure _
  case recover =>
    exact .bind (quiet_need _) fun _ => .bind (quiet_test _) fun _ =>
      .bind (.bind (quiet_check ..) fun _ => quiet_unbox ..) fun _ => .pure _
  all_goals exact .fail
open Rime.Shake.Guarding in
theorem fine_told {ρ : Row} {W : World ρ.n} {D hd} (long : Long D hd) (x y) {s : Model.State ρ W} (h : Shake.Guarding.Inv s) :
    Good D hd (fun r => Shake.Guarding.Inv r.2) (_root_.Rime.Reasons.answer (secrets W) x y s) :=
  Fine.bind (fine_answer long x y h) fun _ u => Fine.bind (P := fun _ => True)
    (good_ite (Fine.bind (quiet_spill y s) fun _ _ => trivial) trivial) fun _ _ => u
theorem guardDown : Shake.Plan.Shown.GuardDown := by
  intro ρ hρ W₀ VK σ lab w S c hw ok x k least weak Y v M b n
  obtain ⟨a, -, a''⟩ := work_holds ρ hρ (marked W₀ lab σ)
  have long := long_described (code w) hw.1 (rows_pos ρ hρ)
  have := ans_countable (code w).L
  have e : setup.via (text (code w)) = setup.via (guarded (code w)) :=
    via_same (no_rare (hd := [])) (fun z u => by cases z <;> first | rfl | exact (u trivial).elim) fine_opening
  unfold Reasons.chance _root_.Rime.Reasons.game
  refine (Rarely.chance_map ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (Rarely.chance_map ..).symm))
  refine le_of_le_of_eq ?_ (congrArg (fun f => (Game.on _ f _ _).chance Y + _) e.symm)
  refine (till_le Sum.isRight (rareAt _) (o := Sum.isLeft) (Inv := Shake.Guarding.Inv) (fun y s h i => ?_) (fun y s h i => ?_)
    (fun f s _ => till_down _ (fine_final long ..)) _ (via_leaves (no_rare (hd := [])) _ fine_opening) Y).trans (add_le_add le_rfl
    (Rarely.seldom (by positivity) (rare_mass (long_stream w)) (fun y h => ?_) (few _ (guarded_one _) a (Nat.le_add_right ..))
      (fun y s h => ?_) (fun f s => few _ (guarded_one _) (a'' ..) (Nat.le_add_right ..)) b n))
  all_goals rcases y with z | y
  · exact ⟨rfl, fun _ => i⟩
  · exact nomatch h
  · exact (h rfl).elim
  · exact till_down _ (fine_told long x y i)
  · exact ⟨z, id, fun _ => rfl⟩
  · exact nomatch h
  · exact (h rfl).elim
  · exact few _ (guarded_one _) (cost_told _ cost_secrets x y s) (Nat.le_add_right ..)
theorem guardUp : Shake.Plan.Shown.GuardUp := by
  intro ρ hρ W₀ VK σ lab w S c hw ok x k least weak X v M b n
  obtain ⟨a, -, a''⟩ := work_holds ρ hρ (marked W₀ lab σ)
  have pos := rows_pos ρ hρ
  have long := long_described (code w) hw.1 pos
  have := ans_countable (code w).L
  have big : ρ.n ≤ work (setting ρ (marked W₀ lab σ)) (Share.work ρ) := by
    have : ρ.n ≤ (setting ρ (marked W₀ lab σ)).width := Nat.le_add_right ..
    unfold work; nlinarith
  unfold middle
  refine (till_le Sum.isRight (rareAt _) (o := Plan.onHash) (Inv := Shake.Guarding.Inv) (fun y s h i => ?_) (fun y s h i => ?_)
    (fun f s _ => till_up _ (fine_final long ..)) _ ?_ X).trans (add_le_add le_rfl
    (Rarely.seldom (by positivity) (rare_mass (long_stream w)) (fun y h => ?_) ?_
      (fun y s h => ?_) (fun f s => few _ (text_one _) (a'' ..) (Nat.le_add_right ..)) b n))
  · rcases y with (z | y) | y
    exacts [⟨rfl, fun _ => i⟩, (nomatch h), (nomatch h)]
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    exacts [(h rfl).elim, till_up _ (fine_told long x y i), .refl (leaves_map _ fun _ => i)]
  · have u : Leaves (fun r => Shake.Guarding.Inv r.2.base) (Shake.opening (code w) S) :=
      leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ _ _ _ e => nomatch e
    exact leaves_bind u fun _ u => u
  · rcases y with (z | y) | y
    exacts [⟨z, id, fun _ => rfl⟩, (nomatch h), (nomatch h)]
  · refine Law.calls_map.2 (calls_le (n := 0) (calls_sample _) (fun seed => calls_add (m := 0) (calls_each (n := 1 + c) fun j => calls_ite
      (Law.calls_map.2 (calls_add (text_one _ _) fun _ => Passing.calls_any (ok.costs.1 _))) trivial) fun _ => trivial) ?_)
    rw [Nat.mul_add]; omega
  · rcases y with (z | y) | ⟨j, y, rnd⟩
    · exact (h rfl).elim
    · exact few _ (text_one _) (cost_told _ cost_secrets x y s) (Nat.le_add_right ..)
    · refine Law.calls_map.2 (calls_ite trivial (calls_le (text_one _ _) (fun _ => Passing.calls_any (ok.costs.2.1 ..)) ?_))
      have := Nat.le_mul_of_pos_left c pos
      omega
end Shown
end Rime.Shake
