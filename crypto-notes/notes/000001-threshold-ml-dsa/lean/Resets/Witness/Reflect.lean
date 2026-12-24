import Resets.Witness.Sealing
import Resets.Proof.Padded
/-! # A control for the padded form: a tag must name its direction

The two signers of `Witness/Sealing` run the padded form. The second is copied after its nonce, and the first tags one
round alone, so the budget holds. If the tag between two parties is the same in both directions, the tag that a copy
sends opens its own pad, and two answers on one nonce show the secret. With tags that name sender and receiver the same
network finds it one time in three, up to the term for tags. -/
noncomputable section
namespace Resets.Duo.Reflect
open Classical Finset Function Common Common.Threshold

abbrev Tag := ZMod 1000
abbrev S := P.padded U Unit Tag (fun _ => none) fun _ _ => []
/-- The padded form in which both directions read one key. -/
abbrev S' : Scheme τ (Empty ⊕ P.More U Unit Tag) (Two (fun _ => Unit) (P.MoreVal U Unit Tag)) := { S with
  step := fun i run x _ s =>
    let keyed (t : Slot τ) (n : P.Node U) :=
      call (R := Two (fun _ : Empty => Unit) (P.MoreVal U Unit Tag)) (.inr (.inl (t, s.2 t), n))
    onOracles <| (fun r => (r.1, r.2, s.2)) <$> (s.1.act (fun _ => none) (fun _ _ => []) i run x).via fun
    | .inl o => o.elim
    | .inr (.coins n) => keyed (i, none) n
    | .inr (.give _ n) => keyed (false, some true) n
    | .inr (.pad n) => do
      call (R := Two (fun _ : Empty => Unit) (P.MoreVal U Unit Tag))
        (.inr (.inr (i, ← sumOver (fun _ => keyed (false, some true) n) (others i n)), n)) }
theorem oth (n : P.Node U) : others true n = [false] ∧ others false n = [true] := by
  constructor <;> unfold others <;> rw [← toList_singleton] <;> congr 1 <;> ext j <;> cases j <;> simp
abbrev Said := Option ((P.Said U ⊕ Tag) × List (Note τ))
def value : Said → ZMod 3 | some (.inl (.ran _ y), _) => y | _ => 0
def tag : Said → Tag | some (.inr a, _) => a | _ => 0
/-- The network takes from each copy its sealed answer and its tag, and hashes the tag to a pad. -/
def plan {Q : Type} {R : Q → Type} (act : Bool → Command τ ⊕ (P.Order U ⊕ Bool × P.Node U) → Prog Q R Said)
    (pad : Tag → P.Node U → Prog Q R (ZMod 3)) : Prog Q R (Holding τ × ZMod 3) := do
  let _ ← act false (.inl (.other ()))
  let _ ← act false (.inr (.inl (.start 0 0)))
  let _ ← act false (.inr (.inl (.offer 0 first)))
  let _ ← act true (.inl (.other ()))
  let _ ← act true (.inr (.inl (.start 0 0)))
  let _ ← act true (.inr (.inl (.offer 0 first)))
  let _ ← act true (.inr (.inl (.go 0)))
  let _ ← act true (.inr (.inl (.copy 0 1)))
  let _ ← act true (.inr (.inl (.offer 0 (ask 0))))
  let y ← act true (.inr (.inl (.go 0)))
  let _ ← act true (.inr (.inl (.offer 1 (ask 1))))
  let y' ← act true (.inr (.inl (.go 1)))
  let a ← act true (.inr (.inr (false, 0, [ask 0, first])))
  let a' ← act true (.inr (.inr (false, 0, [ask 1, first])))
  let p ← pad (tag a) (0, [ask 0, first])
  let p' ← pad (tag a') (0, [ask 1, first])
  pure (hold, value y' - p' - (value y - p))
def runner : Adversary S (Holding τ × ZMod 3) := fun _ =>
  plan (fun i x => call (R := Move.Reply) (Move.step (S := S) i 0 x))
    fun a n => call (R := Move.Reply) (Move.oracle (S := S) (.inr (.inr (true, a), n)))
def runner' : Adversary S' (Holding τ × ZMod 3) := fun _ =>
  plan (fun i x => call (R := Move.Reply) (Move.step (S := S') i 0 x))
    fun a n => call (R := Move.Reply) (Move.oracle (S := S') (.inr (.inr (true, a), n)))
/-- The budget, read as in `withinPads`. -/
def budgeted {α : Type} (win : Goal S' α) : Goal S' α := fun a g => do
  pure ((← win a g) ∧ Budget (unpadded (P := P) (U := U) (K := Unit) (T := Tag) (lead := fun _ => none)
    (tell := fun _ _ => []) ⟨g.log.pub, g.log.events.map fun
      | .step i r x y n => .step i r x y n | .corrupt i => .corrupt i⟩))
abbrev G : Model S := .static fun _ => 0
abbrev G' : Model S' := .static fun _ => 0
set_option maxHeartbeats 4000000 in
theorem blind_shows : (Env.random fun x : Empty => x.elim).Pr (aside (P.more U Unit Tag)
    (G'.game ∅ (budgeted (G'.recovered fun g _ x => x = (g.state true).1.store)) runner')) = 1 := by
  simp [ask_ne, oth, runner', plan, value, tag, first, ask, aside, keeps, budgeted, unpadded, Astray, sumOver,
    Env.pr_eq_mean, Model.recovered, Model.game, Model.play, Env.random, Prog.serve, Model.answer, Model.static, Log.Corrupt,
    Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, Sessions.Padder.act, holds, Scheme.link, onOracles, Prog.via,
    lawWith, call, sample, bind, Prog.bind, pure, Functor.map, Sessions.more]
  have one : ∀ {β : Type} {p : PMF β} {g : β → ENNReal}, (∀ a, g a = 1) → mean p g = 1 := fun h => by
    simp only [funext h, mean_const]
  rw [ENNReal.toReal_eq_one_iff]
  repeat refine one fun _ => ?_
  refine ind_pos ⟨unharmed _ _ ⟨Nat.two_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) ?_ ?_, fun H i r x y n e => ?_⟩
  · simp [Log.Corrupt]
  · simp [Log.Started]
  have small : ∀ (p : Bool → Prop) [DecidablePred p], ¬ p false → #{j ∈ (univ : Finset Bool) | p j} ≤ 1 := fun p _ h =>
    card_le_card (t := {true}) fun j hj => by
      cases j
      exacts [absurd (mem_filter.1 hj).2 h, mem_singleton_self _]
  refine lt_of_le_of_lt (Nat.add_le_add_left (small _ (not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩)) _) ?_
  simp
set_option maxHeartbeats 4000000 in
theorem unpad_loses : M.adv (.random fun x => x.elim) ∅ (M.recovered fun g _ x => x = (g.state true).1)
    (unwrap ∅ (unpad ∅ runner)) ≤ 1 / 3 := by
  simp [ask_ne, oth, runner, plan, value, tag, first, ask, unpad, padder, fetch, place, openTo, unwrap, opener, Seals.take,
    Ready, Astray, tokens, Model.adv, Env.pr_eq_mean, Model.recovered, Model.game, Model.play, Env.random, Prog.serve,
    Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, onOracles, Prog.via,
    lawWith, call, sample, bind, Prog.bind, pure, Functor.map, Sessions.more]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (mean_le _ fun a _ => mean_le _ fun b _ => mean_le _ fun c _ => mean_le _ fun d _ => ?_)
  refine (mean_mono _ fun e _ => ind_mono fun y => (by rw [← y.2]; ring : e = c - (b - d) - a)).trans ?_
  rw [mean_ind_eq, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
theorem runner_bounded : Bounded runner 0 2 := fun _ => by
  constructor <;> simp [runner, plan, Prog.Calls, call, bind, Prog.bind, pure]
theorem tells : Tells (P := P) (U := U) fun _ _ => [] := fun i _ m _ X _ _ => by
  rcases h : (X i).2 with _ | _ <;> cases m <;> simp [h, Leaves]
/-- Within the budget, the network finds the secret each time if both directions share a tag, and one time in three, up
to the term for two guesses of a tag, in the form of the claim. -/
theorem direction_needed :
    (Env.random fun x : Empty => x.elim).Pr (aside (P.more U Unit Tag)
      (G'.game ∅ (budgeted (G'.recovered fun g _ x => x = (g.state true).1.store)) runner')) = 1 ∧
    paddedAdv ∅ G (fun x => x.elim) (withinPads (G.recovered fun g _ x => x = (g.state true).1.store)) runner ≤
      1 / 3 + 2 / 1000 := ⟨blind_shows, by
  refine ((padded_holds τ Empty _ P U Unit Tag (fun _ => none) (fun _ _ => []) (fun _ => 0) (fun x => x.elim) ∅ 0 2
    (fun _ => le_rfl) tells).2.1 (ZMod 3) (fun s _ x => x = s true) _ runner_bounded).trans
    (add_le_add unpad_loses (le_of_eq ?_))
  simp [ZMod.card]⟩
end Resets.Duo.Reflect
