import Rime.BoundSessions.Proof.Identity.OnceLog
import Rime.Proof.Identity.OnceView
open Common.Hop
namespace Rime.BoundSessions.Identity
export Rime.Identity (asks_route hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Identity.Once
export Rime.Identity.Once (Spot logger_grows viewOf)
end Rime.BoundSessions.Identity.Once
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Asks Shell.leaves_serve leaves_fmap leaves_mono leaves_serve leaves_via)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (leaves_serve leaves_via serve_then)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Identity.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell
variable {G : Setting} {T : Signer G} {α β γ : Type}
abbrev Logs (T : Signer G) := List Spot × Seen (Below T)
def both (m : ℕ) : (z : Ora T ⊕ Cell G) → Logs T → Low T (Below T z × Logs T) :=
  Law.nest (fun z l => (marked m z).serve note l) (logger watch)
def Off : Ora T ⊕ Cell G → Prop | .inl (.h (.draw _ _ .sig)) => False | _ => True
variable {m : ℕ}
theorem grows (p : Low T α) (s : Logs T) : Leaves (fun r => s.2 ⊆ r.2.2) (p.serve (both m) s) := by
  induction p generalizing s with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun b => ih b s
  | ask z k ih =>
    exact leaves_bind (P := fun r => s.2 ⊆ r.2.2) (leaves_fmap (logger_grows ..)) fun r h =>
      Keygen.leaves_mono (ih r.1 r.2) fun _ h' _ u => h' (h u)
theorem both_off (z : Ora T ⊕ Cell G) (h : Off z) (s : Logs T) : Leaves (fun r => r.2.1 = s.1) (both m z s) := by
  rcases z with (x | _ | _ | _) | _
  · cases x
    case draw s U x => cases x <;> first | exact fun _ => rfl | exact h.elim
    all_goals exact fun _ => rfl
  all_goals exact fun _ => rfl
theorem keeps {P : α → Prop} {p : Low T α} (a : Keygen.Asks Off p) (l : Leaves P p) (s : Logs T) :
    Leaves (fun r => P r.1 ∧ r.2.1 = s.1 ∧ s.2 ⊆ r.2.2) (p.serve (both m) s) := by
  induction p generalizing s with
  | ret b => exact ⟨l, rfl, fun _ h => h⟩
  | draw q k ih => exact fun b => ih b (a b) (l b) s
  | ask z k ih =>
    refine leaves_bind (P := fun r => r.2.1 = s.1 ∧ s.2 ⊆ r.2.2) ?_ fun r h =>
      Keygen.leaves_mono (ih r.1 (a.2 _) (l _) r.2) fun _ h' => ⟨h'.1, h'.2.1.trans h.1, fun _ u => h'.2.2 (h.2 u)⟩
    have u := both_off (m := m) z a.1 s
    have v : Leaves (fun r => s.2 ⊆ r.2.2) (both m z s) := leaves_fmap (logger_grows ..)
    generalize both m z s = q at u v
    induction q with
    | ret b => exact ⟨u, v⟩
    | draw q k ih => exact fun b => ih b (u b) (v b)
    | ask z k ih => exact fun b => ih b (u b) (v b)
theorem off_quiet (z : Ora T ⊕ Cell G) (h : Quiet z) : Off z := by
  rcases z with (x | _ | _ | _) | _
  · cases x <;> first | exact trivial | exact h.elim
  all_goals trivial
theorem off_near (i : Party G) {s : Dig} {p : Y T α} (h : On (Near' s) p) : Keygen.Asks Off (p.run.via (priv i)) :=
  asks_route (fun z u => by
    rcases z with x | _ | _ | _
    · cases x
      case draw s U x => cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact u.elim
      all_goals exact ⟨trivial, fun _ => trivial⟩
    all_goals exact ⟨trivial, fun _ => trivial⟩) h

def Viewed (k : ℕ) (U : Dig) (l : Seen (Below T)) : Prop := ∃ V es, ⟨.inl (.h (.view V k es [])), U⟩ ∈ l
theorem Viewed.mono {k U} {l l' : Seen (Below T)} (h : Viewed k U l) (s : l ⊆ l') : Viewed k U l' :=
  let ⟨V, es, h⟩ := h; ⟨V, es, s h⟩
variable (m) (i : Party G)
def run (p : Y T α) (s : Logs T) : Low T (Option α × Logs T) := (p.run.via (priv i)).serve (both m) s
theorem run_bind (p : Y T α) (f : α → Y T β) (s : Logs T) :
    run m i (p >>= f) s = run m i p s >>= fun r => r.1.elim (pure (none, r.2)) fun a => run m i (f a) r.2 := by
  refine (congrArg (Prog.serve _ · s) (Hop.via_bind (priv i) p.run _)).trans ((serve_then ..).trans (congrArg _ (funext fun r => ?_)))
  rcases r with ⟨_ | a, s⟩ <;> rfl
def Saw (k : ℕ) (u : α → Dig) (p : Y T α) : Prop := ∀ s, Leaves (fun r => ∀ a ∈ r.1, Viewed k (u a) r.2.2) (run m i p s)
variable {m i} {k : ℕ}
theorem saw_skip {u : β → Dig} {p : Y T α} {f : α → Y T β} (h : ∀ a, Saw m i k u (f a)) : Saw m i k u (p >>= f) := fun s => by
  rw [run_bind]
  exact leaves_bind (leaves_true _) fun | (none, _), _ => nofun | (some a, t), _ => h a t
theorem saw_then {u : α → Dig} {u' : β → Dig} {p : Y T α} {f : α → Y T β} (h : Saw m i k u p)
    (e : ∀ a, Ends (fun b => u' b = u a) (f a)) : Saw m i k u' (p >>= f) := fun s => by
  rw [run_bind]
  refine leaves_bind (h s) fun | (none, _), _ => nofun | (some a, t), v => ?_
  have x := grows (m := m) ((f a).run.via (priv i)) t
  have y := Shell.leaves_serve (both m) (Keygen.leaves_via (priv i) (e a)) t
  change Leaves _ (((f a).run.via (priv i)).serve (both m) t)
  generalize ((f a).run.via (priv i)).serve (both m) t = q at x y
  induction q with
  | ret b => exact fun c hc => y c hc ▸ (v a rfl).mono x
  | draw q k ih => exact fun b => ih b (x b) (y b)
  | ask z k ih => exact fun b => ih b (x b) (y b)
theorem saw_view (V : Dig) (es : Party G → Entry G) : Saw (T := T) m i k id (view V k es) :=
  saw_skip fun ds _ _ _ e => by cases e; exact ⟨V, ds, List.mem_cons_self⟩
theorem saw_reach (p : Description G) (rs V₂ V₃ rho sid e₃ s got mine e) :
    Saw m i 4 (·.1) (reach (T := T) p i rs V₂ V₃ rho sid e₃ s got mine e) := by
  unfold reach
  refine saw_skip fun _ => saw_skip fun _ => saw_skip fun _ => saw_then (saw_view _ _) fun _ => ?_
  repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only | split
  all_goals exact ends_pure rfl
theorem saw_todo (p : Description G) (a : Run G) (r : Reply G) (h : a.round = 1 ∨ a.round = 4) :
    Saw m i a.round viewOf (todo (T := T) p i a r) := by
  cases a <;> cases r
  case one.one =>
    rw [todo]
    refine saw_skip fun _ => saw_skip fun _ => saw_skip fun _ => saw_then (saw_view _ _) fun _ => ?_
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
    exact ends_pure rfl
  case four.four =>
    rw [todo]
    refine saw_then (saw_reach _ _ _ _ _ _ _ _ _ _ _) fun _ => ?_
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
    exact ends_pure rfl
  case two.two | three.three => exact absurd h (by simp [Run.round])
  all_goals exact fun _ => nofun
end Rime.BoundSessions.Identity.Once
