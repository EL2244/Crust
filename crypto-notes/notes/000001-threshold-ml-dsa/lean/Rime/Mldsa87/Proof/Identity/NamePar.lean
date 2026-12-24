import Rime.Mldsa87.Proof.Identity.Code
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Mldsa87.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell
variable {G : Setting} {T : Signer G} {α β γ ι : Type} {o o' : (z : Ora T) → z.Ans}
theorem eval_congr {Z : Type} {V : Z → Type} {c : Z → Prop} {g g' : (z : Z) → V z} (e : ∀ z, c z → g z = g' z) {p : Prog Z V α}
    (h : Keygen.Asks c p) : Hop.eval g p = Hop.eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => rw [eval_ask, eval_ask, ← e z h.1]; exact ih _ (h.2 _)
def Ev (o o' : (z : Ora T) → z.Ans) (F : β → α) (p : Y T α) (q : Y T β) : Prop := Hop.eval o p.run = (Hop.eval o' q.run).map F
theorem ev_pure {F : β → α} {a : α} {b : β} (h : a = F b) : Ev o o' F (pure a) (pure b) := congrArg some h
theorem ev_failure {F : β → α} : Ev o o' F failure failure := rfl
theorem ev_tame (h : ∀ z, Tame z → o z = o' z) {p : Y T α} (a : On Tame p) : Ev o o' id p p :=
  (eval_congr h a).trans (Option.map_id_apply ..).symm
theorem ev_test (c : Prop) : Ev o o' id (test c) (test c) := by unfold test; split_ifs <;> rfl
theorem ev_draw {s s' U : Dig} {x : DrawName G} (h : o (.h (.draw s U x)) = o' (.h (.draw s' U x))) :
    Ev o o' id (H (.draw s U x)) (H (.draw s' U x)) := congrArg some h
theorem ev_bind {F : γ → β} {p q : Y T α} {f : α → Y T β} {f' : α → Y T γ} (h : Ev o o' id p q) (h' : ∀ a, Ev o o' F (f a) (f' a)) :
    Ev o o' F (p >>= f) (q >>= f') := by
  unfold Ev at *
  rw [eval_optionBind, eval_optionBind, h]
  cases Hop.eval o' q.run
  exacts [rfl, h' _]
theorem ev_map {δ : Type} {F : β → α} {F' : δ → γ} {p : Y T α} {q : Y T β} {f : α → γ} {f' : β → δ} (h : Ev o o' F p q)
    (e : ∀ b, f (F b) = F' (f' b)) : Ev o o' F' (f <$> p) (f' <$> q) := by
  unfold Ev at *
  rw [eval_optionMap, eval_optionMap, h]
  cases Hop.eval o' q.run
  exacts [rfl, congrArg some (e _)]
theorem ev_map' {p q : Y T α} {f : α → β} (h : Ev o o' id p q) : Ev o o' id (f <$> p) (f <$> q) := ev_map h fun _ => rfl
theorem ev_ite {F : β → α} {p p' : Y T α} {q q' : Y T β} {b : Prop} {d : Decidable b} (h : Ev o o' F p q) (h' : Ev o o' F p' q') :
    Ev o o' F (@ite _ b d p p') (@ite _ b d q q') := by split_ifs <;> assumption
theorem ev_mapM {l : List ι} {f f' : ι → Y T α} (h : ∀ i, Ev o o' id (f i) (f' i)) : Ev o o' id (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact ev_pure rfl
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact ev_bind (h i) fun _ => ev_bind ih fun _ => ev_pure rfl
theorem ev_all {l : List ι} {f f' : ι → Y T Unit} (h : ∀ i, Ev o o' id (f i) (f' i)) : Ev o o' id (all l f) (all l f') := by
  induction l with
  | nil => exact ev_pure rfl
  | cons i l ih => exact ev_bind (h i) fun _ => ih

def renNext (s : Dig) (x : Next G) : Next G := (x.1, x.2.map (Run.rename s))
def renTodo (s : Dig) : Todo G.W.identity (Next G) × Dig → Todo G.W.identity (Next G) × Dig
  | (.done b, g) => (.done (renNext s b), g)
  | (.sign c m U k, g) => (.sign c m U (renNext s ∘ k), g)
attribute [local irreducible] gaussianSample
variable {p : Description G} {i : Party G} {s s' : Dig} (h : ∀ z, Tame z → o z = o' z)
  (h' : ∀ U x, o (.h (.draw s U x)) = o' (.h (.draw s' U x)))
include h h'
theorem ev_one {rs mine e} : Ev o o' (renTodo s) (todo p i (.one s rs mine) (.one e)) (todo p i (.one s' rs mine) (.one e)) := by
  rw [todo, todo]
  repeat' first
    | with_reducible first
      | exact ev_test _ | apply ev_bind | apply ev_mapM | apply ev_ite | apply ev_map'
      | exact ev_tame h (tame_piece ..) | exact ev_tame h (tame_keyId ..) | exact ev_tame h (tame_payload ..)
      | exact ev_tame h (tame_view ..) | exact ev_tame h (tame_unbox ..) | exact ev_tame h (tame_reach ..)
      | exact ev_tame h (tame_expand _) | exact ev_tame h (on_discard (tame_load ..))
      | exact ev_draw (h' _ _) | refine ev_all fun _ => ?_ | refine ev_pure ?_
    | ((with_reducible refine ev_tame h (on_H ?_)); exact trivial)
    | intro _ | dsimp only | exact rfl
theorem ev_two {rs V₁ e₁ mine e} :
    Ev o o' (renNext s) (Run.step p 0 i (.two s rs V₁ e₁ mine) (.two e)) (Run.step p 0 i (.two s' rs V₁ e₁ mine) (.two e)) := by
  rw [Run.step, Run.step]
  repeat' first
    | with_reducible first
      | exact ev_test _ | apply ev_bind | apply ev_mapM | apply ev_ite | apply ev_map'
      | exact ev_tame h (tame_piece ..) | exact ev_tame h (tame_keyId ..) | exact ev_tame h (tame_payload ..)
      | exact ev_tame h (tame_view ..) | exact ev_tame h (tame_unbox ..) | exact ev_tame h (tame_reach ..)
      | exact ev_tame h (tame_expand _) | exact ev_tame h (on_discard (tame_load ..))
      | exact ev_draw (h' _ _) | refine ev_all fun _ => ?_ | refine ev_pure ?_
    | ((with_reducible refine ev_tame h (on_H ?_)); exact trivial)
    | intro _ | dsimp only | exact rfl
theorem ev_three {rs V₁ V₂ e₁ rho sid k mine e z} : Ev o o' (renNext s) (Run.step p 0 i (.three s rs V₁ V₂ e₁ rho sid k mine) (.three e z))
    (Run.step p 0 i (.three s' rs V₁ V₂ e₁ rho sid k mine) (.three e z)) := by
  rw [Run.step, Run.step]
  repeat' first
    | with_reducible first
      | exact ev_test _ | apply ev_bind | apply ev_mapM | apply ev_ite | apply ev_map'
      | exact ev_tame h (tame_piece ..) | exact ev_tame h (tame_keyId ..) | exact ev_tame h (tame_payload ..)
      | exact ev_tame h (tame_view ..) | exact ev_tame h (tame_unbox ..) | exact ev_tame h (tame_reach ..)
      | exact ev_tame h (tame_expand _) | exact ev_tame h (on_discard (tame_load ..))
      | exact ev_draw (h' _ _) | refine ev_all fun _ => ?_ | refine ev_pure ?_
    | ((with_reducible refine ev_tame h (on_H ?_)); exact trivial)
    | intro _ | dsimp only | exact rfl
omit h' in
theorem ev_four {rs V₂ V₃ rho sid e₃ k got mine e} : Ev o o' (renTodo s) (todo p i (.four s rs V₂ V₃ rho sid e₃ k got mine) (.four e))
    (todo p i (.four s' rs V₂ V₃ rho sid e₃ k got mine) (.four e)) := by
  have h' (U : Dig) (x : DrawName G) : o (.h (.description p)) = o' (.h (.description p)) := h _ trivial
  rw [todo, todo]
  repeat' first
    | with_reducible first
      | exact ev_test _ | apply ev_bind | apply ev_mapM | apply ev_ite | apply ev_map'
      | exact ev_tame h (tame_piece ..) | exact ev_tame h (tame_keyId ..) | exact ev_tame h (tame_payload ..)
      | exact ev_tame h (tame_view ..) | exact ev_tame h (tame_unbox ..) | exact ev_tame h (tame_reach ..)
      | exact ev_tame h (tame_expand _) | exact ev_tame h (on_discard (tame_load ..))
      | refine ev_all fun _ => ?_ | refine ev_pure ?_
    | ((with_reducible refine ev_tame h (on_H ?_)); exact trivial)
    | intro _ | dsimp only | exact rfl
theorem ev_opened {pid} : Ev o o' (fun y => (y.1, y.2.rename s)) (opened i pid s) (opened i pid s') := by
  unfold opened
  repeat' first
    | with_reducible first
      | exact ev_test _ | apply ev_bind | apply ev_mapM | apply ev_ite | apply ev_map'
      | exact ev_tame h (tame_piece ..) | exact ev_tame h (tame_keyId ..) | exact ev_tame h (tame_payload ..)
      | exact ev_tame h (tame_view ..) | exact ev_tame h (tame_unbox ..) | exact ev_tame h (tame_reach ..)
      | exact ev_tame h (tame_expand _) | exact ev_tame h (on_discard (tame_load ..))
      | exact ev_draw (h' _ _) | refine ev_all fun _ => ?_ | refine ev_pure ?_
    | ((with_reducible refine ev_tame h (on_H ?_)); exact trivial)
    | intro _ | dsimp only | exact rfl
omit h' in
theorem ev_todo (a : Run G) (r : Reply G) (h' : ∀ U x, o (.h (.draw s U x)) = o' (.h (.draw a.sigma U x))) :
    Ev o o' (renTodo s) (todo p i (a.rename s) r) (todo p i a r) := by
  cases a <;> cases r
  case one.one => exact ev_one h h'
  case two.two => exact ev_map (ev_two h h') fun _ => rfl
  case three.three => exact ev_map (ev_three h h') fun _ => rfl
  case four.four => exact ev_four h
  all_goals exact ev_map (F := renNext s) ev_failure fun _ => rfl
omit h' in
theorem ev_spill (a : Run G) (r : Reply G) (h' : ∀ U x, o (.h (.draw s U x)) = o' (.h (.draw a.sigma U x))) :
    Ev o o' id ((a.rename s).spill i r) (a.spill i r) := by
  cases a <;> cases r
  case two.two | three.three | four.four =>
    rw [Run.rename, Run.spill, Run.spill]
    repeat' first
      | with_reducible first
        | apply ev_bind | apply ev_mapM | exact ev_tame h (tame_view ..) | exact ev_draw (h' _ _) | refine ev_pure ?_
      | ((with_reducible refine ev_tame h (on_H ?_)); exact trivial)
      | exact ev_draw (h' _ _) | intro _ | dsimp only | exact rfl
  all_goals exact ev_pure rfl
end Rime.Mldsa87.Identity
