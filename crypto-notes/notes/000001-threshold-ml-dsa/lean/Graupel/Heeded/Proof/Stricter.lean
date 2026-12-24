import Graupel.Heeded.Proof.Release
/-! # Graupel with refused commands: each win is stricter -/
noncomputable section
namespace Graupel.Heeded
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof Release.Marks
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} (w : Log (scheme F T N))

theorem enough_eq : (model F T N).Enough (w.heeded Output.refused) = (model F T N).Enough w := enough_heeded
theorem honest_eq : (model F T N).Honest (w.heeded Output.refused) = (model F T N).Honest w := honest_heeded
theorem answered_eq : answered F T N (w.heeded Output.refused) = answered F T N w := by
  funext h m
  unfold answered
  rw [enough_eq, honest_eq, finished_heeded]
theorem released_eq (l) : Release.Released F T N l (w.heeded Output.refused) = Release.Released F T N l w := by
  funext y z c r
  unfold Release.Released
  rw [finished_heeded]
  exact propext (and_congr_right' (exists_congr fun _ => and_congr_left' started_sign))
theorem releases_eq (l) : releases F T N l (w.heeded Output.refused) = releases F T N l w := by
  funext h m
  unfold releases
  rw [enough_eq, honest_eq, released_eq]
  exact Set.ext fun _ => exists₄_congr fun _ _ _ _ => and_congr_right' <| and_congr_right' <| and_congr_right' <|
    and_congr_right' <| and_congr_right' <| and_congr_right' <| exists₂_congr fun _ _ => and_congr_left' started_sign
theorem requestOf_eq : requestOf F T N (w.heeded Output.refused) = requestOf F T N w := by
  funext c run
  refine findSome_heeded fun e r => ?_
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> first | rfl | exact r.elim
theorem bodiesOf_eq : bodiesOf F T N (w.heeded Output.refused) = bodiesOf F T N w := by
  funext c rid
  refine congrArg₂ Option.bind (findSome_heeded fun e r => ?_) (funext fun _ => findSome_heeded fun e r => ?_)
  · rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i
    case step.inl.reshare => obtain ⟨rfl, -⟩ := r; rfl
    all_goals exact r.elim
  · rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> first | rfl | exact r.elim
theorem marks_eq : marks F T N (w.heeded Output.refused) = marks F T N w := by
  funext h m
  have a : AnsweredOn F T N (w.heeded Output.refused) = AnsweredOn F T N w := by
    funext r o a
    unfold AnsweredOn
    rw [enough_eq, honest_eq, finished_heeded]
  unfold marks
  rw [requestOf_eq, bodiesOf_eq, a]
  refine congrArg (_ >>= ·) (funext fun μ => mapM_heeded fun e r => ?_)
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> first | rfl | exact r.elim
theorem picked_eq (l) : picked F T N l (w.heeded Output.refused) = picked F T N l w := by
  funext h m
  have a : ReleasedOn F T N l (w.heeded Output.refused) = ReleasedOn F T N l w := by
    funext r o a
    unfold ReleasedOn
    rw [enough_eq, honest_eq, released_eq]
  unfold picked points
  rw [requestOf_eq, bodiesOf_eq, a, honest_eq]
  refine congrArg (Prog.via _) (congrArg (_ >>= ·) (funext fun μ => mapM_heeded fun e r => ?_))
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> first | rfl | exact r.elim
variable (g : Config (scheme F T N))
theorem valid_le (f) {k k' : Prop → Prog Oracle Oracle.Ans Prop} (u : ∀ a b : Prop, (a → b) → (k a).Le (k' b)) :
    ((model F T N).valid g.log 4 f >>= k).Le ((model F T N).valid (g.log.heeded Output.refused) 4 f >>= k') := by
  simp only [Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun _ => u _ _ fun ⟨a, b⟩ => ⟨a, protects_heeded b⟩
theorem release_le (l f) : (Release.goal F T N l f g).Le ((Release.goal F T N l).heeded Output.refused f g) :=
  valid_le g f fun _ _ i => Prog.Le.ret fun ⟨a, b⟩ => ⟨i a, fun y z => (released_eq g.log l).symm ▸ new_heeded (b y z)⟩
theorem more_le (l f) : (moreGoal F T N l f g).Le ((moreGoal F T N l).heeded Output.refused f g) :=
  Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b, c, d⟩ => ⟨a, b, protects_heeded c, by
    unfold released at d ⊢
    rw [releases_eq]; exact d⟩
theorem list_le (l f) : (listGoal F T N l f g).Le ((listGoal F T N l).heeded Output.refused f g) :=
  Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b, c, d⟩ => ⟨a, b, protects_heeded c, by
    unfold Excused released at d ⊢
    rw [releases_eq]; exact d⟩
theorem point_le (l f) : (pointGoal F T N l f g).Le ((pointGoal F T N l).heeded Output.refused f g) := by
  obtain ⟨h, m, L⟩ := f
  simp only [Goal.heeded, pointGoal, picked_eq]
  exact Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b⟩ => ⟨protects_heeded a, b⟩
theorem strong_le (l f) : (strongGoal F T N l f g).Le ((strongGoal F T N l).heeded Output.refused f g) := by
  obtain ⟨f, s⟩ := f
  simp only [Goal.heeded, strongGoal, Release.Marks.unmarked, Model.forged, twice, LawfulMonad.bind_assoc, pure_bind]
  refine valid_le g f fun _ _ i => valid_le g f fun _ _ j => Prog.Le.bind fun _ => Prog.Le.ret (Or.imp (fun ⟨a, b⟩ => ⟨i a, ?_⟩)
    fun ⟨a, b⟩ => ⟨j a, b⟩)
  unfold Excused at b ⊢
  rw [releases_eq]; exact b
theorem goal_le (moment f) (g : Config (scheme F T N)) :
    (goal F T N moment f g).Le ((goal F T N moment).heeded Output.refused f g) := by
  refine valid_le g f fun _ _ i => Prog.Le.ret fun ⟨a, u⟩ => ⟨i a, ?_⟩
  cases moment
  · exact fun y => new_released (u y)
  · exact fun y => (congrFun (finished_heeded g.log) y).symm ▸ new_heeded (u y)
theorem oneMore_le (f) (g : Config (scheme F T N)) : ((model F T N).oneMore (answered F T N) f g).Le
    (((model F T N).oneMore (answered F T N)).heeded Output.refused f g) :=
  Prog.Le.bind fun _ => Prog.Le.ret fun ⟨a, b, c, d⟩ =>
    ⟨a, b, protects_heeded c, (congrFun (congrFun (answered_eq g.log) f.1) f.2.1).trans_lt d⟩
theorem marked_le (f) (g : Config (scheme F T N)) :
    let win : Goal (scheme F T N) (Forgery types × Sig) := fun y g => do pure ((← Graupel.unmarked F T N y.1 g) ∨ (← twice F T N y g))
    (win f g).Le (win.heeded Output.refused f g) := by
  obtain ⟨f, s⟩ := f
  simp only [Goal.heeded, Graupel.unmarked, twice, marks_eq, LawfulMonad.bind_assoc, pure_bind]
  exact valid_le g f fun _ _ i => Prog.Le.bind fun _ => valid_le g f fun _ _ j => Prog.Le.bind fun _ =>
    Prog.Le.ret (Or.imp (fun ⟨a, b⟩ => ⟨i a, b⟩) fun ⟨a, b⟩ => ⟨j a, b⟩)
theorem stricter_holds : Stricter := fun E F T N C => by
  refine ⟨fun A => adv_le (M := model F T N) oneMore_le _ C A, fun A => adv_le (M := model F T N) marked_le _ C A,
    fun A => ⟨Prog.Le.pr _ (Prog.Le.bind fun r => release_le _ _ _), Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ =>
      Prog.Le.bind fun _ => Prog.Le.bind fun r => release_le _ _ _)⟩, fun win m A => ?_,
    fun A => ⟨Prog.Le.pr _ (Prog.Le.bind fun r => strong_le _ _ _), Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ =>
      Prog.Le.bind fun _ => Prog.Le.bind fun r => strong_le _ _ _)⟩⟩
  · have le (l f g) : (win l f g).Le ((win l).heeded Output.refused f g) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      exacts [more_le g l f, list_le g l f, point_le g l f]
    exact ⟨Prog.Le.pr _ (Prog.Le.bind fun r => le _ _ _), Prog.Le.pr _ (Prog.Le.bind fun _ => Prog.Le.bind fun _ =>
      Prog.Le.bind fun _ => Prog.Le.bind fun r => le _ _ _)⟩
end Graupel.Heeded
