import Common.Hops.Proof.Eval
import Common.Tools.Prog
import RimeCapped.Statement.Keygen.Game
import Shared.Games.Base.MeanRime
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace RimeCapped.Keygen.Hops.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι Q : Type} {R : Q → Type}

def Calm (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw .. => False | .ask x k => ok x ∧ ∀ r, Calm ok (k r)
variable {ok : Q → Prop}
theorem calm_pure (a : α) : Calm ok (pure a : Prog Q R α) := trivial
theorem calm_call {x : Q} (h : ok x) : Calm ok (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem calm_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Calm ok p) (h' : ∀ a, Calm ok (f a)) : Calm ok (p >>= f) := by
  show Calm ok (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calm_map {p : Prog Q R α} (f : α → β) (h : Calm ok p) : Calm ok (f <$> p) := calm_bind h fun _ => trivial
theorem calm_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Calm ok (f i)) : Calm ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact calm_bind (h 0) fun _ => calm_bind (ih fun i => h i.succ) fun _ => trivial
theorem calm_via {Q' : Type} {R' : Q' → Type} {p : Prog Q' R' α} {r : (x : Q') → Prog Q R (R' x)} (h : NoDraw p) (h' : ∀ x, Calm ok (r x)) :
    Calm ok (p.via r) := by
  induction p with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih => exact calm_bind (h' x) fun y => ih y (h y)
theorem Calm.noDraw {p : Prog Q R α} (h : Calm ok p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw => exact h.elim
  | ask x k ih => exact fun r => ih r (h.2 r)
theorem Calm.serve {σ Z : Type} {V : Z → Type} {p : Prog Q R α} {h : (x : Q) → σ → Prog Z V (R x × σ)} (c : Calm ok p)
    (n : ∀ x s, ok x → NoDraw (h x s)) (s : σ) : NoDraw (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw => exact c.elim
  | ask x k ih => exact Hop.noDraw_bind (n x s c.1) fun r => ih r.1 (c.2 _) _
def CalmO (ok : Q → Prop) (p : OptionT (Prog Q R) α) : Prop := Calm ok p.run
theorem calmO_pure (a : α) : CalmO ok (pure a : OptionT (Prog Q R) α) := trivial
theorem calmO_fail : CalmO ok (failure : OptionT (Prog Q R) α) := trivial
theorem calmO_mk {p : Prog Q R (Option α)} (h : Calm ok p) : CalmO ok (OptionT.mk p) := h
theorem calmO_lift {p : Prog Q R α} (h : Calm ok p) : CalmO ok (OptionT.lift p) := calm_bind h fun _ => trivial
theorem calmO_bind {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : CalmO ok p) (h' : ∀ a, CalmO ok (f a)) :
    CalmO ok (p >>= f) := calm_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem calmO_map {p : OptionT (Prog Q R) α} (f : α → β) (h : CalmO ok p) : CalmO ok (f <$> p) :=
  calm_bind (p := p.run) h fun | some _ => trivial | none => trivial
theorem calmO_discard {p : OptionT (Prog Q R) α} (h : CalmO ok p) : CalmO ok (discard p) := calmO_map _ h
theorem calmO_else {p p' : OptionT (Prog Q R) α} (h : CalmO ok p) (h' : CalmO ok p') : CalmO ok (p <|> p') :=
  calm_bind (p := p.run) h fun | some _ => trivial | none => h'
theorem calmO_mapM {l : List ι} {f : ι → OptionT (Prog Q R) α} (h : ∀ i, CalmO ok (f i)) : CalmO ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact calmO_bind (h a) fun _ => calmO_bind ih fun _ => trivial
theorem calmO_forM {l : List ι} {f : ι → OptionT (Prog Q R) Unit} (h : ∀ i, CalmO ok (f i)) : CalmO ok (l.forM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact calmO_bind (h a) fun _ => ih
theorem calmO_elim {o : Option β} {p : OptionT (Prog Q R) α} {f : β → OptionT (Prog Q R) α} (h : CalmO ok p) (h' : ∀ b, CalmO ok (f b)) :
    CalmO ok (o.elim p f) := by cases o; exacts [h, h' _]

abbrev Any : Q → Prop := fun _ => True
theorem calm_H (x : Point G) : CalmO Any (H (T := T) x) := calmO_lift (calm_call trivial)
theorem calm_expand (x : Key) : CalmO Any (expandA (T := T) x) := calmO_lift (calm_call trivial)
theorem calm_test (p : Prop) : CalmO Any (test (T := T) p) := by unfold test; split <;> trivial
theorem calm_need (o : Option α) : CalmO Any (need (T := T) o) := trivial
theorem calm_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, CalmO Any (f i)) : CalmO Any (all l f) := calmO_forM h
theorem calm_tries (k sid C l seen) : CalmO Any (pieceTries (T := T) k sid C l seen) := by
  induction l generalizing seen with
  | nil => trivial
  | cons r l ih =>
    unfold pieceTries
    refine calmO_bind (calm_H _) fun _ => calmO_bind (calm_need _) fun _ => calmO_bind (calm_H _) fun _ => ?_
    dsimp only
    split; exacts [trivial, ih _]
theorem calm_tries' (k sid C l) : CalmO Any (H (T := T) (.pieceKey k sid C) >>= fun x => pieceTries x sid C l []) :=
  calmO_bind (calm_H _) fun x => calm_tries x sid C l []
theorem calm_pieceAt (k sid C b) : CalmO Any (pieceAt (T := T) k sid C b) :=
  calmO_bind (calm_need _) fun _ => calmO_bind (calm_H _) fun _ => calmO_bind (calm_H _) fun _ => calm_need _
theorem calm_piece (k sid C) : CalmO Any (piece (T := T) k sid C) := by
  have := calm_tries' (T := T) k sid C (List.finRange 64)
  with_reducible (unfold piece; exact this)
theorem calm_keyId (k sid) (i j : Party G) : CalmO Any (keyId (T := T) k sid i j) := by
  unfold keyId
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_view (V k) (e : Party G → Entry G) : CalmO Any (view (T := T) V k e) := by
  unfold view
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_hostSign (s c m r) : CalmO Any (identitySign (T := T) s c m r) := by
  unfold identitySign
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_unbox (s c m r) : CalmO Any (unbox (T := T) s c m r) := by
  unfold unbox
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_payload (s) (i j : Party G) : CalmO Any (dealSeeds (T := T) s i j) := by
  unfold dealSeeds
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_load (P i x) : CalmO Any (load (T := T) P i x) := by
  unfold load
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_pieceAt .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_check (p r) : CalmO Any (check (T := T) p r) := by
  unfold check
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_recover (p s i r) : CalmO Any (Keygen.recover (T := T) p s i r) :=
  calmO_bind (calm_check ..) fun _ => calmO_bind (calm_unbox ..) fun _ => calmO_bind (calm_load ..) fun _ => trivial
theorem calm_inst (p s i) (a : Run G) (r) : CalmO Any (a.step (T := T) p s i r) := by
  cases a <;> cases r <;> simp only [Run.step]
  all_goals repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload .. | exact calm_load .. | apply calmO_elim
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_spill (i) (a : Run G) (r) : CalmO Any (a.spill (T := T) i r) := by
  cases a <;> cases r <;> simp only [Run.spill]
  all_goals repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload .. | exact calm_load .. | apply calmO_elim
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_opened (p s i r) : CalmO Any (unboxed (T := T) p s i r) := calmO_bind (calm_check ..) fun _ => calm_unbox ..
theorem calm_root (z : Root G) : CalmO Any (z.value (T := T)) := by cases z <;> exact calm_H _
theorem calm_away (s) (x : Away G) : CalmO Any (x.answer (T := T) s) := by
  rcases x with _ | ⟨_ | _ | _⟩ | _ | _ | _ <;> simp only [Away.answer, Trail.value]
  all_goals repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload .. | exact calm_root _
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
end RimeCapped.Keygen.Hops.Shell
