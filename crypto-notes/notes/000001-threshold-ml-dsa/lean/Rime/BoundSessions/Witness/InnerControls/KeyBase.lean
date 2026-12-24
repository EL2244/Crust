import Rime.BoundSessions.Witness.InnerControls.KeySpec
import Rime.BoundSessions.Witness.Live.KeyEval
namespace Rime.BoundSessions.Live
export Rime.Live (mapM_some)
end Rime.BoundSessions.Live
noncomputable section
namespace Rime.BoundSessions.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
variable {G : Setting} {T : Signer G}

attribute [local irreducible] Sure
theorem sure_tries (key sid) (C : PieceSet G) (l) : Sure (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => exact .failure
  | cons r l ih => rw [pieceTries]; exact (Sure.H _).bind fun _ => (Sure.need _).bind fun _ => .ite (.pure _) ih
theorem sure_piece (s sid) (C : PieceSet G) : Sure (piece (T := T) s sid C) := (Sure.H _).bind fun _ => sure_tries ..
theorem sure_keyId (K sid) (i j : Party G) : Sure (keyId (T := T) K sid i j) := (Sure.H _).bind fun _ => .pure _
theorem sure_payload (rs) (i j : Party G) : Sure (dealSeeds (T := T) rs i j) := .mapM _ fun _ => .H _
theorem sure_view (V k) (e : Party G → Entry G) : Sure (view (T := T) V k e) :=
  (Sure.mapM _ fun j => .H (.entry (e j))).bind fun l => .H (.view V k l [])
theorem sure_hostSign (s c m r) : Sure (identitySign (T := T) s c m r) :=
  (Sure.H _).bind fun _ => (Sure.need _).bind fun _ => (Sure.test _).bind fun _ => .pure _
theorem sure_unbox (s gid i b) : Sure (unbox (T := T) s gid i b) :=
  (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => (Sure.test _).bind fun _ => .pure _
theorem sure_load (P : Public G) (i x) : Sure (load (T := T) P i x) := by
  unfold load
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact sure_keyId .. | exact sure_piece ..
    | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | intro _
theorem sure_check (p : Description G) (r) : Sure (check (T := T) p r) := by
  unfold check
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | apply Sure.bind | apply Sure.all | intro _
theorem sure_recover (p : Description G) (s i r) : Sure (recover (T := T) p s i r) :=
  (sure_check ..).bind fun _ => (sure_unbox ..).bind fun _ => (sure_load ..).bind fun _ => .pure _
set_option maxHeartbeats 1000000 in
theorem sure_step (p : Description G) (s i a r) : Sure (Run.step (T := T) p s i a r) := by
  cases a <;> cases r <;> unfold Run.step <;>
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact Sure.failure | exact sure_keyId ..
    | exact sure_piece .. | exact sure_payload .. | exact sure_view .. | exact sure_hostSign .. | exact sure_unbox ..
    | exact sure_load .. | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim
    | apply Sure.discard | apply Sure.map | intro _ | split
theorem sure_spill (i : Party G) (a r) : Sure (Run.spill (T := T) i a r) := by
  cases a <;> cases r <;> unfold Run.spill <;>
  repeat' first
    | exact Sure.H _ | exact Sure.pure _ | exact sure_view .. | apply Sure.bind | apply Sure.mapM | intro _
theorem val_spill (g : Table T) (i : Party G) (a r) : ∃ k x p, Live.val g (Run.spill (T := T) i a r) = some (.failed k x p) := by
  have v : ∀ V k (e : Party G → Entry G), ∃ x, Live.val g (view (T := T) V k e) = some x := fun V k e =>
    ⟨_, by rw [view, val_bind, val_mapM _ _ _ (fun j => g (.h (.entry (e j)))) fun _ _ => rfl]; rfl⟩
  cases a <;> cases r <;> unfold Run.spill <;> try exact ⟨_, _, _, rfl⟩
  · rename_i V _ _ e; obtain ⟨x, h⟩ := v V 2 fun j => .two (e j).1
    simp only [val_bind, h, Option.bind_some, val_mapM', val_H, mapM_some, val_pure]; exact ⟨_, _, _, rfl⟩
  · simp only [val_bind, Option.bind_some, val_mapM', val_H, mapM_some, val_pure]; exact ⟨_, _, _, rfl⟩
end Rime.BoundSessions.Control
