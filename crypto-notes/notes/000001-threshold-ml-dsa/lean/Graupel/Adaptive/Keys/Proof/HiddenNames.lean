import Graupel.Adaptive.Keys.Proof.LiftBelow
import Graupel.Adaptive.Keys.Statement.Hidden
/-! # Hidden keys: each call of the PRF by a party names its pair with the other holder of the key -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (pair)
variable {E : Evaluator} {α β γ : Type} {n : ℕ} {i : Party}

def Fair (i : Party) : Graupel.Call E → Prop | .prf j y => pair y = (min i j, max i j) | _ => True
/-- Each call of the code meets Fair. -/
def Names (i : Party) : Code E α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Names i (k b)
  | .ask x k => Fair i x ∧ ∀ v, Names i (k v)
namespace Names
theorem bind' {p : Code E α} {f : α → Code E β} {P} (h : Names i p) (l : Leaves P p) (h' : ∀ a, P a → Names i (f a)) : Names i (p >>= f) := by
  show Names i (p.bind f)
  induction p with
  | ret a => exact h' a l
  | draw q k ih => exact fun b => ih b (h b) (l b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v) (l v)⟩
theorem bind {p : Code E α} {f : α → Code E β} (h : Names i p) (h' : ∀ a, Names i (f a)) : Names i (p >>= f) :=
  h.bind' (leaves_true _) fun a _ => h' a
theorem map {p : Code E α} (f : α → β) (h : Names i p) : Names i (f <$> p) := h.bind fun _ => trivial
theorem one {x : Graupel.Call E} (h : Fair i x := by first | trivial | rfl) : Names i (call x) := ⟨h, fun _ => trivial⟩
theorem each {f : Fin n → Code E α} (h : ∀ a, Names i (f a)) : Names i (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun a => h a.succ).bind fun _ => trivial
variable (q : Secrets) (S : Finset Party)
theorem coin (a b c) : Names q.id (coins (E := E) q a b c) := one (show (q.id, q.id) = _ by simp)
theorem pad (m x) : Names q.id (pad (E := E) q S m x) := map _ (each fun _ => by split_ifs; exacts [one, trivial])
theorem forEach {L : Fin n → Option β} {f : Fin n → β → Code E γ} (h : ∀ a v, Names i (f a v)) : Names i (forEach L f) :=
  each fun a => by cases L a; exacts [trivial, map _ (h a _)]
theorem mapM {f : β → Code E γ} (h : ∀ b, Names i (f b)) (l : List β) : Names i (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact bind (h b) fun _ => bind ih fun _ => trivial
theorem openAll {commit : Party → Opener → Code E (Digest × β)} (h : ∀ j o, Names i (commit j o)) (L o) :
    Names i (openAll S commit L o) := map _ (each fun _ => by split_ifs; exacts [map _ (h _ _), trivial])
theorem pick (A μ x) : Names i (pickChallenge (E := E) A μ x) := by
  have sh (y) : Names i (shake (E := E) y) := one
  delta pickChallenge
  with_reducible refine bind (each fun _ => sh _) fun _ => ?_
  with_reducible refine bind (each fun _ => map _ (sh _)) fun _ => ?_
  exact trivial
theorem commitW (s rid a b) : Names q.id (commitW (E := E) q S s rid a b) :=
  bind (coin ..) fun _ => bind (coin ..) fun _ => bind (pad ..) fun _ => bind (coin ..) fun _ => bind one fun _ => trivial
theorem shareValue (view a k) : Names q.id (shareValue (E := E) q S view a k) := bind one fun _ => bind (coin ..) fun _ => map _ (pad ..)
theorem shareResponse (rid view a k) : Names q.id (shareResponse (E := E) q S rid view a k) := by
  unfold Graupel.shareResponse
  repeat first
    | exact trivial
    | refine bind (by first | exact coin .. | exact one | exact pad .. | exact each fun _ => one) fun _ => ?_
theorem gated (view r) : Names q.id (Graupel.gated (E := E) q S view r) :=
  bind (forEach fun _ _ => one) fun _ => bind (forEach fun _ _ => one) fun _ => map _ (forEach fun _ _ => map _ one)
theorem digest (pk m) : Names i (digest (shake (E := E)) pk m) := bind one fun _ => bind one fun _ => trivial
theorem step (s : State E) (r x) : Names s.secrets.id (step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Code E α} (h : Names s.secrets.id a) (h' : Names s.secrets.id b) :
      Names s.secrets.id (ite c a b) := by split_ifs <;> assumption
  have hash (y) : Names s.secrets.id (Graupel.hash (E := E) y) := one
  have ask (y) : Names s.secrets.id (oracle (E := E) y) := one
  have draw : Names (E := E) s.secrets.id (sample (unif Seed)) := fun _ => trivial
  unfold Graupel.step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible exact digest ..
    | with_reducible exact gated ..
    | with_reducible refine bind ?_ fun _ => ?_
    | with_reducible refine map _ ?_
    | with_reducible refine forEach fun _ _ => ?_
    | with_reducible refine each fun _ => ?_
    | with_reducible refine mapM (fun _ => ?_) _
    | with_reducible refine openAll _ (fun _ _ => ?_) ..
    | with_reducible exact hash _
    | with_reducible exact ask _
    | with_reducible exact coin ..
    | with_reducible exact draw
    | with_reducible exact commitW ..
    | with_reducible exact shareValue ..
    | with_reducible exact shareResponse ..
    | with_reducible exact pick ..
    | split
    | exact trivial
theorem secrets (s : State E) (r x) : Leaves (fun y => y.2.secrets = s.secrets) (Graupel.step s r x) := by
  have cond {c : Prop} {_ : Decidable c} {a b : Code E (Output × State E)} {P} (h : Leaves P a) (h' : Leaves P b) : Leaves P (ite c a b) := by
    split_ifs <;> assumption
  have next {α : Type} {a : Code E α} {f : α → Code E (Output × State E)} {P} (h : ∀ v, Leaves P (f v)) : Leaves P (a >>= f) :=
    leaves_bind (leaves_true _) fun v _ => h v
  unfold Graupel.step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine next fun _ => ?_
    | exact rfl
    | exact leaves_map _ fun _ => rfl
    | split
theorem history (p : Secrets) : ∀ l, Names p.id (history (E := E) p l) ∧ Leaves (·.1.secrets = p) (Falls.history (E := E) p l)
  | [] => ⟨trivial, rfl⟩
  | y :: l => by
    obtain ⟨a, b⟩ := history p l
    have c (s : State E) : Names s.secrets.id (redo s y.1 y.2.1 y.2.2) ∧ Leaves (·.secrets = s.secrets) (redo s y.1 y.2.1 y.2.2) := by
      unfold redo; dsimp only; split
      · split_ifs
        exacts [⟨bind one fun _ => bind (coin ..) fun _ => bind one fun _ => trivial, fun _ _ _ => rfl⟩, ⟨trivial, rfl⟩]
      · exact ⟨map _ (step ..), Falls.Mirror.leaves_fmap (secrets ..) fun _ => id⟩
    exact ⟨a.bind' b fun s e => map _ (e ▸ (c s.1).1), leaves_bind b fun s e => Falls.Mirror.leaves_fmap (c s.1).2 fun _ u => u.trans e⟩
/-- Two tables that give the same answers to fair calls. -/
theorem fixed_eq {Z Z' σ : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z}
    {h : (x : Graupel.Call E) → σ → Prog Z V (x.Ans × σ)} {h' : (x : Graupel.Call E) → σ → Prog Z' V' (x.Ans × σ)}
    (e : ∀ x s, Fair i x → fixed g (h x s) = fixed g' (h' x s)) {p : Code E α} (u : Names i p) (s) :
    fixed g (p.serve h s) = fixed g' (p.serve h' s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (u b) s)
  | ask x k ih =>
    exact (fixed_bind g (h x s) _).trans ((congrArg₂ PMF.bind (e x s u.1) (funext fun r => ih r.1 (u.2 _) r.2)).trans (fixed_bind g' (h' x s) _).symm)
end Names
end Graupel.Adaptive.After.Hidden
