import Common.Hops.Proof.LawVal
import Rime.BoundSessions.Proof.Game.Sessions.Spec
import Rime.Proof.Core.Sim.Wp
open Common.Hop Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime.BoundSessions.Model.Sim
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret val_draw val_ask)
open Shared.Games.Roster.Core.Sim (avg_bind' avg_mono avg_zero lawWith_bind lawWith_map lawWith_call live)
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem fixed_via {a : (x : Q') → Prog Q R (R' x)} {g : (x : Q) → R x} {g' : (x : Q') → R' x}
    (e : ∀ x, fixed g (a x) = .pure (g' x)) (p : Prog Q' R' α) : fixed g (p.via a) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (a x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem Drawless.pure (g : (x : Q) → R x) {p : Prog Q R α} (h : Drawless p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw p k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem lazy_mono [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) {p p' : Prog Q R Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true :=
  (lazy_le ν p p' (.ret false) 1 0 fun g => by rw [one_mul, add_zero]; exact le_add_right (h g)).trans_eq (by simp [lazy])

variable (h : (x : Q) → τ → PMF (R x × τ))
def bare : (x : Q ⊕ _root_.Empty) → τ → PMF (Two R Nothing x × τ)
  | .inl x, t => h x t
  | .inr e, _ => e.elim
theorem lawWith_keeps (ν : (e : _root_.Empty) → PMF (Nothing e)) (p : Prog (Q ⊕ _root_.Empty) (Two R Nothing) α) (T) (t : τ) :
    lawWith h (Prod.fst <$> p.serve (keeps ν) T) t = lawWith (bare h) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b t)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (h x t).bind (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem val_aside (ν : (e : _root_.Empty) → PMF (Nothing e)) (fin : α → τ → ℝ≥0∞) (p : Prog (Q ⊕ _root_.Empty) (Two R Nothing) α) (t : τ) :
    val h fin (aside ν p) t = val (bare h) fin p t := by rw [val, aside, lawWith_keeps]; rfl
theorem val_bind (fin : α → τ → ℝ≥0∞) (p : Prog Q R β) (f : β → Prog Q R α) (t : τ) :
    val h fin (p >>= f) t = avg (lawWith h p t) fun r => val h fin (f r.1) r.2 := by
  rw [val, Roster.Core.Sim.lawWith_bind, avg_bind']; rfl
theorem val_map (fin : α → τ → ℝ≥0∞) (p : Prog Q R β) (f : β → α) (t : τ) :
    val h fin (f <$> p) t = val h (fun b => fin (f b)) p t := by
  rw [val, Roster.Core.Sim.lawWith_map, avg_map]; rfl
def nested (k : (x : Q') → σ → Prog Q R (R' x × σ)) (x : Q') (u : σ × τ) : PMF (R' x × σ × τ) :=
  (lawWith h (k x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem val_serve (k : (x : Q') → σ → Prog Q R (R' x × σ)) (l : β → σ → Prog Q R α) (fin : α → τ → ℝ≥0∞) (p : Prog Q' R' β)
    (s : σ) (t : τ) : val h fin (p.serve k s >>= fun r => l r.1 r.2) t =
      val (nested h k) (fun b u => val h fin (l b u.1) u.2) p (s, t) := by
  induction p generalizing s t with
  | ret a => rw [val_ret]; rfl
  | draw q f ih => rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun b => ih b s t))
  | ask x f ih =>
    rw [val_ask, nested, avg_map]
    refine (congrArg (val h fin · t) (Law.bind_assoc (k x s) _ _)).trans ((val_bind h fin (k x s) _ t).trans ?_)
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
theorem fixed_play {I : Type} {G : (x : Q') → R' x} {f : Prog Q' R' (I × σ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {l : α → σ → Prog Q' R' Bool} {A : I → Prog Q R α} {F H L} (ef : fixed G f = F) (eh : ∀ x s, fixed G (k x s) = H x s)
    (el : ∀ a s, fixed G (l a s) true = L a s) : fixed G (play f k l A) true = avg F fun y => val H L (A y.1) y.2 := by
  rw [play, fixed_bind, bind_true, ef]
  refine congrArg _ (funext fun y => (fixed_run ..).trans ?_)
  rw [funext₂ eh, funext₂ el]

variable {ρ : Row} {W : World ρ.n}
def start : Links := ()
def forgery (f : Output ρ W) : Forgery (setting ρ W) := ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩

end Rime.BoundSessions.Model.Sim
