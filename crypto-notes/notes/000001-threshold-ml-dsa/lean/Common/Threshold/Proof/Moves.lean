import Common.Threshold.Statement.Moves
import Common.Tools.Law
/-! # Proofs: each written play is run through the game's definition -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Common.Threshold.Moves
open Classical Finset Function Common

theorem pr_const {Q : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R Prop) (a : Prop) (h : Leaves (· ↔ a) p) :
    E.Pr p = if a then 1 else 0 := by
  have : E.law p = .pure a := by
    refine (bind_congr_support _ fun s _ => ?_).trans (PMF.bind_const _ _)
    exact (bind_congr_support _ fun r hr => congrArg PMF.pure (propext (lawWith_leaves h s r hr))).trans (PMF.bind_const _ _)
  by_cases a <;> simp [Env.Pr, this, PMF.pure_apply, *]
theorem pr_sure {Q : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R Prop) (h : Leaves (· ↔ True) p) : E.Pr p = 1 := by
  rw [pr_const E p True h, if_pos trivial]
section
variable {S : Scheme toy Empty fun _ => Unit} {i run : ℕ} {t : Command toy} {l : List (Event S)}
theorem started_nil : (Log.mk () [] : Log S).Started i run t ↔ False := by simp [Log.Started]
theorem started_corrupt {j} : (Log.mk () (.corrupt j :: l) : Log S).Started i run t ↔ (Log.mk () l : Log S).Started i run t := by
  simp [Log.Started]
theorem started_step {j r x o n} : (Log.mk () (.step j r x o n :: l) : Log S).Started i run t ↔
    (i = j ∧ run = r ∧ .inl t = x) ∨ (Log.mk () l : Log S).Started i run t := by
  simp [Log.Started, exists_or]
theorem some_other : (∀ t', ¬ t' = t) ↔ False := ⟨fun h => h t rfl, False.elim⟩
end

theorem runs : Runs := by
  intro M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl <;>
  simp [Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem noCap : NoCap := by
  intro κ w i run x M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl <;> simp [Model.static, Model.adaptive, Model.roaming]
theorem leaves_then {Q α β : Type} {R : Q → Type} {P : β → Prop} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) :
    ∀ p : Prog Q R α, Leaves P (p.bind f)
  | .ret a => h a
  | .draw _ k => fun b => leaves_then h (k b)
  | .ask _ k => fun b => leaves_then h (k b)
theorem noOtherRefusal : NoOtherRefusal := by
  intro τ O RO S M g
  refine ⟨fun i run x a b c => ?_, fun i a b => ?_, fun c x a => ?_⟩
  · rw [Model.answer, if_pos (by cases x <;> simp_all)]
    apply leaves_then
    intro _
    apply leaves_then
    exact fun _ => Eq.refl true
  · rw [Model.answer, if_pos (by simp_all)]
    exact rfl
  · rw [Model.answer, if_pos (by simp_all)]
    apply leaves_then
    exact fun _ => Eq.refl true
theorem corruptions : Corruptions := by
  refine ⟨fun M hM => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl <;>
    simp [Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
  · simp [Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem rules : Rules := by
  constructor <;>
  simp [Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem resources : Resources := by
  simp [Resources, Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply]
theorem firstStates : FirstStates := fun κ M C => pr_sure _ _ (by
  simp +contextual [Model.game, Model.play, Prog.serve, Prog.bind, bind, pure, Leaves, Log.Corrupt])
theorem freshCoins : FreshCoins := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;>
  simp [Gets, Reading.chance, Model.adv, Model.game, Model.play, Env.Pr, Env.closed, Env.law_fixed, fixed, Reading.watch,
    Reading.reply, plain, start, send, Prog.serve, Prog.bind, Model.answer, Scheme.link, bind, pure, Functor.map, sample, Log.Corrupt,
    started_nil, started_step, started_corrupt, some_other, forall_and, Log.add, Model.static, Model.adaptive, Model.roaming, update_apply, PMF.bind_map, PMF.bind_apply, tsum_fintype, ← add_mul,
    ENNReal.inv_two_add_inv_two]
theorem bound : Bound := by
  intro κ T N f C hC M hM
  have bad : ∀ c, M.Honest ⟨(), C.toList.map .corrupt⟩ ⟨(), T, range N, 0⟩ c ↔ c ∉ C := fun c => by
    simp [Model.Honest, Log.Party, Log.Corrupt, Log.Noted]
  have set : ({c ∈ range N | c ∈ C} : Finset ℕ) = C := by ext c; simpa using fun h => by simpa using hC h
  have fit : M.Fit ⟨(), C.toList.map .corrupt⟩ ⟨(), T, range N, 0⟩ ↔ #C < T ∧ #C ≤ f := by
    simp only [Model.Fit, bad, not_not, set]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl <;> simp [Model.static, Model.adaptive, Model.roaming]
  refine (pr_const _ _ (#C < T ∧ #C ≤ f) ?_).trans (by congr)
  show M.Protects ⟨(), C.toList.map .corrupt⟩ false ⟨(), T, range N, 0⟩ ∧ True ↔ _
  rw [and_true, ← fit]
  refine ⟨fun p => p.2 _ .first, fun p => ⟨.inl trivial, fun h r => ?_⟩⟩
  cases r with
  | first => exact p
  | next _ a => simp [Model.Agreed, Log.Party, Log.Started] at a
end Common.Threshold.Moves
