import Resets.Witness.Pad
/-! # A witness and a control for the claims at release

One party approves a request in a first round and releases in a second, and a verifier accepts all. The rule that counts
releases reads the transcript. -/
noncomputable section
namespace Resets.Release
open Classical Finset Function Common Common.Threshold Resets.Toy

abbrev P : Sessions τ Empty fun _ => Unit where
  In := Unit
  Out := ZMod 2
  Store := Unit
  Mem := Unit
  Coins := Unit
  setup := pure ((), fun _ => ())
  card _ i := i
  given _ _ := True
  coins := .pure ()
  fresh := ()
  next _ _ _ _ x _ := .ret ((0, if x.2.isRight then [.release ()] else []), ())
  tossed _ _ _ _ _ _ := trivial
  verify _ _ _ _ := pure True
  echo _ _ := none
/-- A round on a message counts as a release, and a round on a command does not. -/
def rule (i : Unit) (n : P.Node U) : List Unit := match n.2 with
  | X :: _ => if (X i).2.isRight then [()] else []
  | [] => []
variable (tell : Unit → P.Node U → List Unit)
abbrev S := P.padded U Unit (ZMod 2) (fun _ => none) tell
abbrev G : Model (S tell) := .static fun _ => 0
abbrev M : Model P.plain := .static fun _ => 0
def ask : Command τ := .sign ⟨hold, {()}, (), ()⟩
def first : P.Round := fun _ => (0, .inl ask)
def second : P.Round := fun _ => (0, .inr ())
def act (x : Command τ ⊕ (P.Order U ⊕ Unit × P.Node U)) := call (R := Move.Reply) (Move.step (S := S tell) () 0 x)
/-- The round on the request, and then a forgery. -/
def early : Adversary (S tell) (Forgery τ) := fun _ => do
  let _ ← act tell (.inl ask)
  let _ ← act tell (.inr (.inl (.start 0 0)))
  let _ ← act tell (.inr (.inl (.offer 0 first)))
  let _ ← act tell (.inr (.inl (.go 0)))
  pure ⟨hold, (), ()⟩
/-- Both rounds, a call for the pad of the second, and then a forgery. -/
def late : Adversary (S tell) (Forgery τ) := fun _ => do
  let _ ← act tell (.inl ask)
  let _ ← act tell (.inr (.inl (.start 0 0)))
  let _ ← act tell (.inr (.inl (.offer 0 first)))
  let _ ← act tell (.inr (.inl (.go 0)))
  let _ ← act tell (.inr (.inl (.offer 0 second)))
  let _ ← act tell (.inr (.inl (.go 0)))
  let _ ← call (R := Move.Reply) (Move.oracle (S := S tell) (.inr (.inr ((), 0), 0, [second, first])))
  pure ⟨hold, (), ()⟩
abbrev left (win : Goal (S tell) (Forgery τ)) (A : Adversary (S tell) (Forgery τ)) : ℝ :=
  paddedAdv ∅ (G tell) (fun x => x.elim) (withinPads win) A

theorem tells : Tells (P := P) (U := U) rule := fun i _ _ _ X _ _ => by
  cases h : (X i).2.isRight <;> simp [h, Leaves, rule]
theorem silent : ¬ Tells (P := P) (U := U) fun _ _ => [] := fun h => by
  simpa [Leaves, second] using h () () () 0 second [] ()
theorem late_bounded : Bounded (late tell) 0 1 := fun _ => by
  constructor <;> simp [late, act, call, bind, Prog.bind, Prog.Calls, pure]
theorem one {β : Type} {p : PMF β} {g : β → ENNReal} {c : ENNReal} (h : ∀ a, g a = c) : mean p g = c := by
  simp only [funext h, mean_const]

section
variable {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Log S}
theorem excused {did exact} (h : did () ⟨hold, {()}, (), ()⟩) : ¬ M.New w did exact 0 ⟨hold, (), ()⟩ := fun n =>
  n hold .first ⟨_, ⟨rfl, rfl⟩, (), mem_singleton_self _, h⟩
theorem released (a : w.Started () 0 ask) (b : w.Noted () 0 (.release ())) : w.Released () () ⟨hold, {()}, (), ()⟩ := ⟨(), rfl, 0, a, b⟩
theorem unexcused (h : ∀ k, ¬ w.Noted () k (.release ())) :
    M.New w w.Answered true 0 ⟨hold, (), ()⟩ ∧ M.New w (w.Released ()) true 0 ⟨hold, (), ()⟩ :=
  ⟨fun _ _ ⟨_, _, _, _, _, _, _, k, _, y⟩ => h k y, fun _ _ ⟨_, _, _, _, _, _, k, _, y⟩ => h k y⟩
end
theorem budget (w : Log (P.guarded U)) (c : ¬ w.Corrupt ()) (h : ∀ p r x u n, .step () r x (.holds p u) n ∈ w.events → p = 0) :
    Budget w := fun H i r x y n a => by
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨c, fun p p' _ _ _ _ _ _ a b => (h _ _ _ _ _ a).trans (h _ _ _ _ _ b).symm⟩]; simp

set_option maxHeartbeats 1000000 in
theorem early_left : left rule ((G rule).unapproved 0) (early rule) = 0 ∧ left rule ((G rule).unanswered 0) (early rule) = 1 ∧
    left rule ((G rule).unreleased 0) (early rule) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals simp [left, paddedAdv, aside, keeps, early, act, first, second, ask, rule, withinPads, unpadded, Astray, others, sumOver, Env.pr_eq_mean,
    Model.unapproved, Model.unanswered, Model.unreleased, Model.forged, Model.valid, Model.game, Model.play, Env.random, Prog.serve,
    Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, Sessions.Padder.act, holds,
    Scheme.link, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  · exact (congrArg ENNReal.toReal (one fun _ => ind_neg fun h => excused ⟨(), rfl, 0, by simp [Log.Started]⟩ h.1.2)).trans rfl
  · exact (congrArg ENNReal.toReal (one fun _ => ind_pos ⟨⟨unharmed _ _ ⟨Nat.one_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) (by simp [Log.Corrupt])
      (by simp [Log.Started]), (unexcused (by simp +contextual [Log.Noted, or_imp])).1⟩, budget _ (by simp [Log.Corrupt]) (by simp +contextual)⟩)).trans rfl
  · exact (congrArg ENNReal.toReal (one fun _ => ind_pos ⟨⟨unharmed _ _ ⟨Nat.one_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) (by simp [Log.Corrupt])
      (by simp [Log.Started]), fun _ => (unexcused (by simp +contextual [Log.Noted, or_imp])).2⟩, budget _ (by simp [Log.Corrupt]) (by simp +contextual)⟩)).trans rfl
set_option maxHeartbeats 4000000 in
theorem late_left : left rule ((G rule).unanswered 0) (late rule) = 0 ∧ left rule ((G rule).unreleased 0) (late rule) = 0 ∧
    left _ ((G fun _ _ => []).unanswered 0) (late _) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals simp [left, paddedAdv, aside, keeps, late, act, first, second, ask, rule, withinPads, unpadded, Astray, others, sumOver, Env.pr_eq_mean,
    Model.unapproved, Model.unanswered, Model.unreleased, Model.forged, Model.valid, Model.game, Model.play, Env.random, Prog.serve,
    Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, Sessions.Padder.act, holds,
    Scheme.link, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  · exact (congrArg ENNReal.toReal (one fun _ => one fun _ => ind_neg fun h => excused ⟨(), (released (by simp [Log.Started, ask]) ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩)⟩ h.1.2)).trans rfl
  · exact (congrArg ENNReal.toReal (one fun _ => one fun _ => ind_neg fun h => excused (released (by simp [Log.Started, ask]) ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩) (h.1.2 ()))).trans rfl
  · exact (congrArg ENNReal.toReal (one fun _ => one fun _ => ind_pos ⟨⟨unharmed _ _ ⟨Nat.one_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) (by simp [Log.Corrupt])
      (by simp [Log.Started]), (unexcused (by simp +contextual [Log.Noted, or_imp])).1⟩, budget _ (by simp [Log.Corrupt]) (by simp +contextual)⟩)).trans rfl
set_option maxHeartbeats 2000000 in
theorem late_right : M.adv (.random fun x => x.elim) ∅ (M.unanswered 0) (unwrap ∅ (unpad ∅ (late tell))) = 0 ∧
    M.adv (.random fun x => x.elim) ∅ (M.unreleased 0) (unwrap ∅ (unpad ∅ (late tell))) = 0 := by
  constructor
  all_goals simp [Model.unreleased, late, act, first, second, ask, unwrap, unpad, padder, opener, openTo, fetch, Seals.take, Ready, Astray, others, sumOver,
    Model.adv, Env.pr_eq_mean, Model.unanswered, Model.forged, Model.valid, Model.game, Model.play, Env.random, Prog.serve,
    Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, onOracles,
    Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  · exact (congrArg _ (ind_neg fun h => excused ⟨(), (), rfl, Nat.pair 0 0, by simp [Log.Started],
      _, _, _, List.mem_cons_self, List.mem_cons_self⟩ h.2)).trans rfl
  · exact (congrArg _ (ind_neg fun h => excused ⟨(), rfl, Nat.pair 0 0, by simp [Log.Started],
      _, _, _, List.mem_cons_self, List.mem_cons_self⟩ (h.2 ()))).trans rfl

/-- The rule meets Tells. Within the budget, a forgery at level 0 after the approval alone is excused at approval and counts at release, and
after the release it is excused. The rule that lists nothing fails Tells, and under it the claim at release is false. -/
def AtRelease : Prop := Tells (P := P) (U := U) rule ∧
  (left rule ((G rule).unapproved 0) (early rule) = 0 ∧ left rule ((G rule).unanswered 0) (early rule) = 1 ∧
    left rule ((G rule).unreleased 0) (early rule) = 1) ∧
  (left rule ((G rule).unanswered 0) (late rule) = 0 ∧ left rule ((G rule).unreleased 0) (late rule) = 0 ∧
    M.adv (.random fun x => x.elim) ∅ (M.unanswered 0) (unwrap ∅ (unpad ∅ (late rule))) = 0 ∧
    M.adv (.random fun x => x.elim) ∅ (M.unreleased 0) (unwrap ∅ (unpad ∅ (late rule))) = 0) ∧
  let none : Unit → P.Node U → List Unit := fun _ _ => []
  ¬ Tells (P := P) (U := U) none ∧ Bounded (late none) 0 1 ∧ ¬ left none ((G none).unanswered 0) (late none) ≤
    M.adv (.random fun x => x.elim) ∅ (M.unanswered 0) (unwrap ∅ (unpad ∅ (late none))) + (0 / Fintype.card Unit + 1 / Fintype.card (ZMod 2))
theorem atRelease : AtRelease := ⟨tells, early_left, ⟨late_left.1, late_left.2.1, late_right _⟩, silent, late_bounded _, by
  rw [late_left.2.2, (late_right _).1]; norm_num⟩
end Resets.Release
