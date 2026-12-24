import Rime.Estimates.Repair.Proof.MoveWrapTwoStep
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks leaves_mono leaves_fmap serve_via serve_fst serve_still via_via via_call)
variable {G : Setting} {T : Signer G} [M : Caps] {β : Type}
omit M in
theorem serve_map' {Q Q' τ γ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → τ → Prog Q' R' (R x × τ)} (g : β → γ)
    (p : Prog Q R β) (s : τ) : (g <$> p).serve h s = (fun r => (g r.1, r.2)) <$> p.serve h s := Law.serve_bind p _ s
omit M in
theorem leaves_of_map {Z : Type} {V : Z → Type} {γ : Type} {P : γ → Prop} {p : Prog Z V β} {f : β → γ} (h : Leaves P (f <$> p)) :
    Leaves (fun a => P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
def rLayer (T : Signer G) (c : Win) := layerOf law3 ((fFirst 3 T c).via (rRoute []).route)
  (fun x st => (Law.nest (mhost 3) down x st).via (rRoute st.1.sent).route) fun a st => (fLast 3 T c a st).via (rRoute st.1.sent).route
omit M in
theorem box_serve (b : Bool) (l : List (Sent G)) (e : (z : Z3 T) → Prog (Z3 T ⊕ RZ G) (Two (V3 T) (RY G)) (V3 T z))
    (he : ∀ z u, Prod.fst <$> ((rRoute l).route z).serve (Hop.under (V3 T) (renHost b)) u = e z) (p : Prog (Z3 T) (V3 T) β)
    (u : List (RQ G)) : Prod.fst <$> (p.via (rRoute l).route).serve (Hop.under (V3 T) (renHost b)) u = p.via e := by
  rw [Keygen.serve_via]; exact serve_fst he p u
omit M in
theorem keep_second (b : Bool) (l : List (Sent G)) (p : Still.Keygen.Low T β) (u : List (RQ G)) :
    Leaves (fun r => r.2 = u) (((second p : Prog (Z3 T) (V3 T) β).via (rRoute l).route).serve (Hop.under (V3 T) (renHost b)) u) := by
  rw [show (second p : Prog (Z3 T) (V3 T) β).via (rRoute l).route = p.via fun w => (rRoute l).route (Sum.inr w) from by
    simp only [second, Keygen.via_via, Keygen.via_call], Keygen.serve_via, Keygen.serve_still (fun w => keep_inr l b w u)]
  exact leaves_map _ fun _ => rfl
theorem logged_host (b : Bool) (x : Call T) {s : Over G} (t : Still.State T) {u : List (RQ G)} (hu : Logged s.sent u) :
    Leaves (fun r => Logged r.1.2.1.sent r.2)
      (((Law.nest (mhost 3) down x (s, t)).via (rRoute s.sent).route).serve (Hop.under (V3 T) (renHost b)) u) := by
  have h := logged_step b x t hu
  unfold renDown at h
  rw [Law.serve_serve] at h
  have h' := leaves_of_map h
  unfold Law.nest
  rw [Hop.via_map, Hop.via_serve, serve_map']
  exact leaves_fmap h'
theorem first_logged (b : Bool) (c : Win) :
    Leaves (fun r => Logged r.1.2.1.sent r.2)
      (((fFirst 3 T c).via (rRoute []).route).serve (Hop.under (V3 T) (renHost b)) []) := by
  rw [fFirst_eq, Hop.via_bind, Keygen.serve_bind']
  exact leaves_bind (keep_second b [] _ []) fun r hr => ⟨fun a ha => by simp [over0] at ha, fun c hc => by rw [hr] at hc; simp at hc⟩
theorem last_matched (b : Bool) (c : Win) (a : Forgery G) (st : Over G × Still.State T) {u : List (RQ G)}
    (hu : Logged st.1.sent u) : Leaves (fun r => Rename.Matched r.2)
      (((fLast 3 T c a st).via (rRoute st.1.sent).route).serve (Hop.under (V3 T) (renHost b)) u) := by
  rw [fLast_eq]; exact leaves_mono (keep_second b _ _ u) fun r hr => hr ▸ logged_matched hu
theorem false_chance (tl : Tools) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Rename.game (T := ℕ) (L := Option (WX G)) (X := WX G) (Y := fun _ => Dig) (fun _ => unif Dig) false).chance
      ((rLayer T c).run A) = (flat 3 T c).chance A := by
  rw [rename_box, rLayer, box_layer (J := fun st u => Logged st.1.sent u) ((fFirst 3 T c).via rFalse.route)
    (fun x st => (Law.nest (mhost 3) down x st).via rFalse.route) (fun a st => (fLast 3 T c a st).via rFalse.route)
    ⟨box_serve false [] _ (false_route []) _ [], first_logged false c⟩
    (fun x st u hu => ⟨box_serve false _ _ (false_route _) _ u, logged_host false x st.2 hu⟩)
    (fun a st u hu => ⟨box_serve false _ _ (false_route _) _ u, last_matched false c a st hu⟩) A, flat_f]
  exact on_relabel tl rFalse rBack false_back false_law _ _ _ A
theorem true_chance (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Rename.game (T := ℕ) (L := Option (WX G)) (X := WX G) (Y := fun _ => Dig) (fun _ => unif Dig) true).chance
      ((rLayer T c).run A) = (Game.on (laws law3 rlaw) ((fFirst 3 T c).via (rTrue []).route)
        (fun x st => (Law.nest (mhost 3) down x st).via (rTrue st.1.sent).route)
        fun a st => (fLast 3 T c a st).via (rTrue st.1.sent).route).chance A := by
  rw [rename_box, rLayer, box_layer (J := fun st u => Logged st.1.sent u) ((fFirst 3 T c).via (rTrue []).route)
    (fun x st => (Law.nest (mhost 3) down x st).via (rTrue st.1.sent).route)
    (fun a st => (fLast 3 T c a st).via (rTrue st.1.sent).route)
    ⟨box_serve true [] _ (true_route []) _ [], first_logged true c⟩
    (fun x st u hu => ⟨box_serve true _ _ (true_route _) _ u, logged_host true x st.2 hu⟩)
    (fun a st u hu => ⟨box_serve true _ _ (true_route _) _ u, last_matched true c a st hu⟩) A]
end Rime.Estimates.Repair.Moves.Wrap
