import Refine.Nunatak.Proof.Game.Keeps
/-! # The calls up to the step that forgets -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

/-- The last notes of a call are N₁, or N₁ once p has forgotten. -/
def Forgot (p : Party) (N₁ N' : Notes) : Prop := N' = N₁ ∨ N' = N₁.upd p Note.forget
theorem forget_session (n : Note) : n.forget.session = n.session := by unfold Note.forget; split <;> rfl
theorem forget_of_session {n : Note} {z} (h : n.session = some z) : n.forget = n := if_pos (.inl (by simp [h]))
theorem Forgot.session {p N₁ N'} (h : Forgot p N₁ N') : (N'.party p).session = (N₁.party p).session := by
  rcases h with rfl | rfl
  exacts [rfl, by rw [upd_party, forget_session]]
theorem Forgot.eq {p N₁ N' z} (h : Forgot p N₁ N') (hz : (N₁.party p).session = some z) : N' = N₁ := by
  rcases h with rfl | rfl
  · rfl
  · unfold Notes.upd; rw [forget_of_session hz, update_eq_self]
theorem keeps_of {α : Type} {I : Notes → Prop} {prog : Run α} (k : Keeps false (fun N _ => I N) (fun N _ => I N) prog)
    {h N st e N' st'} (i : I N) (E : sem h prog N st = pure ((e, N'), st')) : I N' := by
  have := leaves_serve (k N 0 i).leaves h st
  unfold sem at E
  rw [E] at this
  exact this

variable (mac : Mac) (c : Corruption) (p : Party)
/-- The reply to a session of E₁, up to the step that forgets. -/
def signingFrame (s : Session) (reply : Bytes) : Run (Bool × Bytes) := orEnd p do
  let some items := readItems false reply | throw .Malformed
  if ¬ AnswersAll s.steps items then throw .Order
  let done ← items.mapM (signingItem mac c p)
  match (done.filterMap (·.2.2)).getLast? with
  | some σ => endSession p; pure (true, σ)
  | none =>
    let out := done.flatMap (·.1) ++ (← if done.any (·.2.1) then pure [] else startSet mac p)
    if out = [] then throw .Used
    pure (false, frame 0 out)
theorem signing_frame (reply : Bytes) : signing mac c p reply = me p >>= fun n => match n.session with
    | some s => thenForget p (signingFrame mac c p s reply)
    | _ => throw .Order := rfl
theorem Plain.signingFrame {w cnt I} (k : Plain w I) (pays : Pays cnt I) (s reply) :
    Keeps cnt I I (signingFrame mac c p s reply) := by
  refine k.orEnd p ?_
  split
  swap; exact .throw _
  dsimp only
  split_ifs
  swap; exact Keeps.throw_bind _ _
  refine (Keeps.mapM _ (k.signingItem mac c p)).bind fun done => ?_
  split
  · exact (k.endSession p).bind fun _ => .pure _
  have last (l : List Bytes) : Keeps cnt I I (do
      let out := done.flatMap (·.1) ++ l
      if out = [] then throw Abort.Used
      pure (false, frame 0 out) : Run (Bool × Bytes)) := by
    dsimp only
    split_ifs
    exacts [Keeps.throw_bind _ _, .pure _]
  split_ifs
  exacts [last _, (k.startSet mac p pays).bind last]
theorem mild_endBatch : Mild Note.endBatch := fun n => by
  unfold Note.endBatch
  dsimp only
  cases n.working.bind (·.drops)
  exacts [⟨rfl, rfl, rfl⟩, mild_dropPlan _ n]

end Refine.Nunatak.Code
