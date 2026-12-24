import Rime.Hedge.Statement
import Rime.Proof.KeyGeneration.Seed
import Rime.Proof.KeyGeneration.EndShapeTac
/-! # The steps of the game read a seed at four heads alone -/
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Hedge
open Classical Function Common Common.Hop Rime.Keygen Rime.Keygen.Seed
open Model (Tests Move setting signer)
variable {ρ : Row} {W : World ρ.n} {k : Key} (x : Tests)

theorem par_sign (c : String) (m : Dig) (r : Key) : Par k (Model.identitySign (W := W) 0 c m r) (Model.identitySign k c m r) :=
  par_bind (p := H (.identity 0)) rfl fun _ => par_need _
theorem par_round1 (p : Description (setting ρ W)) (i) : Par k (Model.round1 p 0 i) (Model.round1 p k i) := by
  unfold Model.round1
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_keyId .. | exact par_sign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_pure _ | exact par_failure | exact par_test _
      | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
      | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_round (p : Description (setting ρ W)) (i a r) : Par k (Model.round x p 0 i a r) (Model.round x p k i a r) := by
  cases a <;> cases r <;> first | exact par_failure | skip
  all_goals
    simp only [Model.round]
    repeat' first
      | with_reducible first
        | exact par_piece .. | exact par_keyId .. | exact par_sign .. | exact par_payload .. | exact par_view ..
        | exact par_unbox .. | exact par_load .. | exact par_pure _ | exact par_failure | exact par_test _
        | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
        | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
      | ((with_reducible change Par _ (H _) (H _)); exact rfl)
      | intro _ | dsimp only | split | exact rfl
def seeded (g : Fin ρ.n → Key) (s : Model.State ρ W) : Model.State ρ W := { s with seed := g }
/-- The party whose seed a move reads. -/
def mover (s : Model.State ρ W) : Move ρ W → Fin ρ.n
  | .start i | .recover i _ | .ack i _ => i
  | .deliver m _ => (s.runs[m]?).elim W.h (·.1)
  | _ => W.h
theorem answer_put (g : Fin ρ.n → Key) (y : Move ρ W) (s : Model.State ρ W) (z : s.seed = 0) :
    Model.answer x y (seeded g s) = (fun r => (r.1, seeded g r.2)) <$> (Model.answer x y s).via (put (g (mover s y))) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  obtain rfl : seed = 0 := z
  cases y with
  | name p =>
    refine congrArg (fun s => (pure ((), s) : X (signer ρ W) (Unit × Model.State ρ W))) ?_
    show _ = seeded g (ite _ _ _)
    rw [apply_ite (seeded g)]; rfl
  | start i =>
    cases params
    · rfl
    · exact put_ite (put_map (par_round1 ..) fun _ => rfl) rfl
  | deliver m r =>
    cases params
    · rfl
    rcases e : runs[m]? with _ | ⟨i, _ | a⟩
    all_goals simp only [Model.answer, seeded, mover, e]
    exacts [rfl, rfl, put_map (par_round ..) fun _ => rfl]
  | recover i r =>
    cases params
    · rfl
    · exact put_ite (put_map (par_recover ..) fun _ => rfl) rfl
  | ack i gid => exact put_ite (congrArg (Prog.draw _) (funext fun _ => put_map (par_sign ..) fun _ => rfl)) rfl
  | request n y =>
    rcases e : procs[n]? with _ | ⟨g, a⟩
    all_goals simp only [Model.answer, seeded, e]
    · rfl
    · exact put_map' (by rw [Keygen.via_via]; exact congrArg (Prog.via · _) (funext fun x => put_held (T := signer ρ W) _ a x)) fun _ => rfl
def owners (s : Model.State ρ W) : List (Fin ρ.n) := s.processes.map (·.2.i)
theorem answer_keeps (y : Move ρ W) (s : Model.State ρ W) :
    Leaves (fun r => r.2.seed = s.seed ∧ ((∀ i d, y ≠ .recover i d) → owners r.2 = owners s)) (Model.answer x y s) := by
  cases y <;> simp only [Model.answer] <;> repeat' split
  all_goals first
    | exact ⟨rfl, fun _ => rfl⟩ | exact leaves_map _ fun _ => ⟨rfl, fun _ => rfl⟩
    | exact leaves_bind (leaves_true _) fun _ _ => ⟨rfl, fun _ => rfl⟩
    | exact leaves_bind (leaves_true _) fun _ _ => ⟨rfl, fun h => (h _ _ rfl).elim⟩
    | exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, fun _ => rfl⟩
open Shape in
theorem recover_party (p : Description (setting ρ W)) (seed i d) : Gives (fun a => a.2.i = i) (recover (T := signer ρ W) p seed i d) := by
  refine gives_any fun _ => gives_any fun _ => gives_bind (P := fun a => a.i = i) ?_ fun _ h => gives_pure h
  unfold load
  repeat' first | exact gives_pure rfl | with_reducible apply gives_any | intro _ | split | dsimp only
theorem answer_recover (i d) (s : Model.State ρ W) :
    Leaves (fun r => owners r.2 = if r.1 then owners s ++ [i] else owners s) (Model.answer x (.recover i d) s) := by
  simp only [Model.answer]; repeat' split
  · exact leaves_bind (recover_party ..) fun | none, _ => by simp [Leaves, owners, pure] | some a, h => by simp [Leaves, owners, pure, h a rfl]
  all_goals rfl
end Rime.Hedge
