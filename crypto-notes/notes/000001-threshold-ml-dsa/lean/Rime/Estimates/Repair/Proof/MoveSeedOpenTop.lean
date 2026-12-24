import Rime.Estimates.Repair.Proof.MoveSeedOpenMove
import Rime.Estimates.Repair.Proof.MoveSeedOpenPlain
import Rime.Estimates.Repair.Proof.MoveSeedOpenReload
import Rime.Estimates.Repair.Proof.MoveSeedOpenTake
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Low priv answer₁ base)
open Rime.Estimates.Repair.Still.Keygen.Shell (eval_H eval_test eval_need bind_test eval_all eval_discard mapM_some eval_seedId seedIdOf eval_unbox)
open Rime.Estimates.Repair.Still.Keygen.Shell.Four (xor_twice flat_length keys_flat mapM_at loads)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α : Type} [M : Caps]
theorem steps_all (x : Call T) : Steps x := by
  cases x with
  | ora z => exact ora_steps z
  | name p => exact steps_of_evals trivial rfl (name_evals p)
  | start i => exact start_steps i
  | step m r => exact steps_of_evals trivial rfl (step_evals m r)
  | recover i r => exact steps_of_evals trivial rfl (recover_evals i r)
  | request n l x => exact request_steps n l x
  | away i x => exact steps_of_evals trivial rfl (away_evals i x)
  | publish k r q => exact steps_of_evals trivial rfl (publish_evals k r q)
  | give n q ek => exact steps_of_evals trivial rfl (give_evals n q ek)
  | take k r q l => exact steps_of_evals trivial rfl (take_evals k r q l)
  | reload k r q b => exact steps_of_evals trivial rfl (reload_evals k r q b)
  | other h w x => exact steps_of_evals trivial rfl (other_evals h w x)
  | bare k x => exact steps_of_evals trivial rfl (bare_evals k x)
section
variable {P : PMF (α × State T)} {P' : PMF (α × Over G × Still.State T)} (j : Joint P P') {F : α × State T → ℝ≥0∞}
  {F' : α × Over G × Still.State T → ℝ≥0∞}
include j
theorem avg_joint_le (h : ∀ r s o u, Tie s o u → F (r, s) ≤ F' (r, o, u)) : avg P F ≤ avg P' F' := by
  obtain ⟨β, μ, f, f', rfl, rfl, e⟩ := j
  rw [avg_map, avg_map]
  refine avg_le_avg fun b _ => ?_
  exact (h (f b).1 (f b).2 (f' b).2.1 (f' b).2.2 (e b).2).trans (by rw [(e b).1]; exact le_rfl)
theorem avg_joint_ge (h : ∀ r s o u, Tie s o u → F' (r, o, u) ≤ F (r, s)) : avg P' F' ≤ avg P F := by
  obtain ⟨β, μ, f, f', rfl, rfl, e⟩ := j
  rw [avg_map, avg_map]
  refine avg_le_avg fun b _ => ?_
  exact le_trans (by rw [(e b).1]; exact le_rfl) (h (f b).1 (f b).2 (f' b).2.1 (f' b).2.2 (e b).2)
end
omit M in
theorem countable3 (hc : ∀ x, Countable (T.A x)) (z : Z3 T) : Countable (V3 T z) := by
  rcases z with x | (x | x | x | x) | x
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  · infer_instance
  · exact hc x
  · infer_instance
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance) | (rename_i x _; cases x <;> infer_instance)
def hosts (T : Signer G) : Prog (Z3 T) (V3 T) (Party G → Option Key) :=
  each G.n fun i => if Honest i then some <$> (call (Sum.inr (Sum.inr (Cell.seed i .host))) : Prog (Z3 T) (V3 T) Key) else pure none
omit M in
def vkOf (xi : Party G → Option Key) : Party G → Option G.W.identity.VK := fun i => (xi i).map fun x => (G.W.identity.gen x).1
def over₀ (vk : Party G → Option G.W.identity.VK) : Over G := ⟨vk, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩
omit M in
def still₀ (vk : Party G → Option G.W.identity.VK) : Still.State T := ⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩
theorem tie_start (vk : Party G → Option G.W.identity.VK) : Tie (T := T) (start₀ vk) (over₀ vk) (still₀ vk) :=
  tie_of (fun _ h => h) ⟨rfl, rfl, fun _ _ e => (nomatch e), fun _ _ _ _ e => (nomatch e), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
omit M in
theorem second_seed (c : Win) : second (V₀ := Spot.Ans) (seedFirst T c) =
    (fun xi => (vkOf xi, still₀ (T := T) (vkOf xi))) <$> hosts T := by
  refine (congrArg second (raise_lower _)).trans ((Hop.via_bind ..).trans (congrArg₂ _ ?_ rfl))
  refine (Keygen.via_each ..).trans (congrArg _ (funext fun i => ?_))
  split_ifs <;> rfl
theorem first_joint (c : Win) (g : Tab3 T) : Joint (fixed g ((fun xi => (vkOf xi, start₀ (vkOf xi))) <$> hosts T))
    (fixed g (second (seedFirst T c) >>= fun y => pure (y.1, over₀ y.1, y.2))) := by
  rw [second_seed, bind_map_left]
  exact ⟨_, fixed g (hosts T), _, fun xi => (vkOf xi, over₀ (vkOf xi), still₀ (vkOf xi)), fixed_map .., fixed_map ..,
    fun xi => ⟨rfl, tie_start _⟩⟩
theorem last_eq (c : Win) (a : Forgery G) {s : State T} {o : Over G} {u : Still.State T} (t : Tie s o u) :
    (ending T c a s).via base3 = ((moves 0 T).last a o).serve down u >>= fun r => second (seedLast T c r.1 r.2) := by
  have e : seedLast T c a u = (ending T c a s).via base := by
    refine (raise_lower _).trans (congrArg (Prog.via base) ((raise_lower _).trans ?_))
    unfold ending; rw [← t.params', ← t.log]
  rw [last_serve, t.live, if_neg Bool.false_ne_true]
  show _ = second (seedLast T c a u)
  rw [e, second, Keygen.via_via]; rfl
theorem opens_eq (hc : ∀ x, Countable (T.A x)) (c : Win) (A : Attacker T) : (hidden T c).chance A = (flat 0 T c).chance A := by
  have := countable3 (T := T) hc
  refine le_antisymm
    (on_le law3 (fun _ s (t : Over G × Still.State T) => Tie s t.1 t.2) (fun g F F' h => ?_) (fun g x s t F F' e h => ?_) (fun g a s t e => ?_) A)
    (on_le law3 (fun _ (t : Over G × Still.State T) s => Tie s t.1 t.2) (fun g F F' h => ?_) (fun g x t s F F' e h => ?_) (fun g a t s e => ?_) A)
  · exact avg_joint_le (first_joint c g) fun r s o u t => h r s (o, u) t
  · exact avg_joint_le (steps_all x g s t.1 t.2 e) fun r s o u t => h r s (o, u) t
  · exact (congrArg (fixed g · true) (last_eq c a e)).le
  · exact avg_joint_ge (first_joint c g) fun r s o u t => h r (o, u) s t
  · exact avg_joint_ge (steps_all x g s t.1 t.2 e) fun r s o u t => h r (o, u) s t
  · exact (congrArg (fixed g · true) (last_eq c a e)).ge
end Rime.Estimates.Repair.Moves.Seed.Open
