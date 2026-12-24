import Refine.OgiveGame.Proof.Holds
/-! # The value of the reduction's code in front of the model -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Common.Hop
open _root_.Ogive (Ora Code H Listed picks)
section
variable {Z Q σ α β : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
@[simp] theorem ev_pure (a : α) (s : σ) : eval g ((pure a : Prog Q R α).serve h s) = (a, s) := rfl
theorem ev_bind (p : Prog Q R α) (k : α → Prog Q R β) (s : σ) :
    eval g ((p >>= k).serve h s) = eval g ((k (eval g (p.serve h s)).1).serve h (eval g (p.serve h s)).2) := by
  show eval g ((p.bind k).serve h s) = _
  induction p generalizing s with
  | ret a => rfl
  | draw p c ih => exact ih _ s
  | ask x c ih => exact (eval_bind g (h x s) _).trans ((ih _ _).trans (by rw [Prog.serve, show ∀ (p : Prog Z V (R x × σ)) (f : R x × σ → Prog Z V (α × σ)),
      eval g (p.bind f) = eval g (f (eval g p)) from fun p f => eval_bind g p f]))
theorem ev_map (k : α → β) (p : Prog Q R α) (s : σ) :
    eval g ((k <$> p).serve h s) = (k (eval g (p.serve h s)).1, (eval g (p.serve h s)).2) := ev_bind g h p _ s
theorem ev_call (x : Q) (s : σ) : eval g ((call x).serve h s) = eval g (h x s) := eval_bind g (h x s) _
end
variable {f : Shape} {Y : Setup f} {α β Q σ : Type} {R : Q → Type}

/-- Code that draws nothing and calls no keyed cell. -/
def Public : Code f Y.Γ α → Prop
  | .ret _ => True | .draw .. => False | .ask z k => (∀ x, z ≠ .inr (.inr x)) ∧ ∀ v, Public (k v)
theorem Public.pure (a : α) : Public (pure a : Code f Y.Γ α) := trivial
theorem Public.bind {p : Code f Y.Γ α} {k : α → Code f Y.Γ β} (h : Public p) (h' : ∀ a, Public (k a)) : Public (p >>= k) := by
  show Public (p.bind k)
  induction p with
  | ret a => exact h' a
  | draw p c ih => exact h
  | ask z c ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Public.map {p : Code f Y.Γ α} (k : α → β) (h : Public p) : Public (k <$> p) := h.bind fun _ => trivial
theorem Public.H (x) : Public (H (f := f) (Γ := Y.Γ) x) := ⟨nofun, fun _ => trivial⟩
theorem Public.fips (y) : Public (_root_.Ogive.fips (f := f) (Γ := Y.Γ) y) := ⟨nofun, fun _ => trivial⟩
theorem Public.each {n : ℕ} {k : Fin n → Code f Y.Γ α} (h : ∀ i, Public (k i)) : Public (each n k) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h _).bind fun _ => trivial
theorem Public.mapM {ι : Type} {l : List ι} {k : ι → Code f Y.Γ α} (h : ∀ i, Public (k i)) : Public (l.mapM k) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => trivial
theorem Public.digest (k : PK) (m : Bytes) : Public (digest (_root_.Ogive.fips (f := f) (Γ := Y.Γ)) k m) :=
  (Public.fips _).bind fun _ => (Public.fips _).bind fun _ => trivial
theorem Public.option {p : OptionT (Code f Y.Γ) α} {k : α → OptionT (Code f Y.Γ) β} (h : Public p.run) (h' : ∀ a, Public (k a).run) :
    Public (p >>= k).run := Public.bind (p := p.run) h fun | some a => h' a | none => trivial
theorem Public.picks {X : Type} (A t d) (l : Listed X) (coin a n) : Public (picks (f := f) (Γ := Y.Γ) A t d l coin a n) :=
  .map _ <| .mapM fun _ => .map _ <| .option trivial fun _ => .option (.H _) fun _ => .option
    ((Public.each fun _ => .fips _).bind fun _ => (Public.each fun _ => .map _ (.fips _)).bind fun _ => trivial) fun _ => trivial
theorem Public.noDraw {p : Code f Y.Γ α} (h : Public p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw p c ih => exact h
  | ask z c ih => exact fun v => ih v (h.2 v)

variable (g : Y.Tables) (h : (x : Ora f Y.Γ ⊕ Q) → σ → Code f Y.Γ (Two Ora.Reply R x × σ))
/-- The host answers calls of oracles as the model does. -/
def Answers : Prop := ∀ z s, h (.inl z) s = (·, s) <$> z.answer
variable {h}
theorem ev_openly (hh : Answers h) {p : Code f Y.Γ α} (hp : Public p) (s : σ) : eval g ((openly p).serve h s) = (eval g p, s) := by
  induction p with
  | ret a => rfl
  | draw p c ih => exact hp.elim
  | ask z c ih =>
    rcases z with y | x | x
    · refine (ev_bind g h (call (R := Two Ora.Reply R) (.inl (.inl y))) _ s).trans ?_
      rw [ev_call, hh, eval_map]; exact ih _ (hp.2 _)
    · refine (ev_bind g h (call (R := Two Ora.Reply R) (.inl (.inr (.inl x)))) _ s).trans ?_
      rw [ev_call, hh, eval_map]; exact ih _ (hp.2 _)
    · exact absurd rfl (hp.1 x)
theorem ev_found (hh : Answers h) (A t l coin n) (s : σ) : eval g ((found A t l coin n).serve h s) = ((eval g (picks A t (hashOf l.d1)
    (⟨0, l.mu, l.attempts.map (⟨0, 0, 0, ·.w, 0⟩), ()⟩ : Listed Unit) coin l.done n)).map (·.1), s) := by
  rw [found, ev_map, ev_openly g hh (.picks ..)]
@[simp] theorem onPass_ok (K : Keeper) (y : α) (next : Keeper → α → Below Y R (Option Bytes × Keeper)) : onPass (K, .ok y) next = next K y := rfl
@[simp] theorem onPass_error (K : Keeper) (w) (next : Keeper → α → Below Y R (Option Bytes × Keeper)) :
    onPass (K, .error w) next = pure (none, K) := rfl
variable (h)
theorem ev_onReply_none (K : Keeper) {x : Below Y R (Option α)} (next) {s s' : σ} (e : eval g (x.serve h s) = (none, s')) :
    eval g ((onReply K x next).serve h s) = ((none, K), s') := by rw [onReply, ev_bind, e]; rfl
theorem ev_onReply_some (K : Keeper) {x : Below Y R (Option α)} (next) {s s' : σ} {y} (e : eval g (x.serve h s) = (some y, s')) :
    eval g ((onReply K x next).serve h s) =
      ((some (eval g ((next y).serve h s')).1.1, (eval g ((next y).serve h s')).1.2), (eval g ((next y).serve h s')).2) := by
  rw [onReply, ev_bind, e]; exact ev_map ..

namespace Three
variable {Y : Setup} (g : Y.Tables) (a : Rho × Mat) (x : Option Pair)
theorem answers : Answers (handler (Y := Y) a x) := fun _ _ => rfl
theorem ev_move (m : Model Y) (σ) : eval g ((move m).serve (handler a x) σ) = eval g (Ogive.Three.answer a x m σ) := ev_call ..
theorem ev_at (σ : Ogive.Three.State Y.Γ) (i) (step : _ → Ogive.Three.Code Y.Γ (α × _)) : eval g (σ.at i step) =
    ((eval g (step (σ.keepers i))).1, { σ with keepers := update σ.keepers i (eval g (step (σ.keepers i))).2 }) := eval_map ..
end Three
namespace Pairs
variable {slots : Bool} {Y : Setup slots} (g : Y.Tables) (a : Rho × Mat) (x : Option Pair)
theorem answers : Answers (handler (Y := Y) a x) := fun _ _ => rfl
theorem ev_move (m : Model Y) (σ) : eval g ((move m).serve (handler a x) σ) = eval g (Ogive.Pairs.answer a x m σ) := ev_call ..
theorem ev_at (σ : Ogive.Pairs.State slots Y.Γ) (i) (step : _ → Ogive.Pairs.Code slots Y.Γ (α × _)) :
    eval g (σ.at i step) =
      ((eval g (step (σ.keepers i))).1, { σ with keepers := update σ.keepers i (eval g (step (σ.keepers i))).2 }) := eval_map ..
end Pairs
end Refine.Ogive.Play
