import Resets.Witness.Copy
import Resets.Proof.Sealed
/-! # A witness and two controls for the sealed form

The party of `Witness/Copy` runs both rounds before any seal opens. The seals then open in order, within the budget.
A copy that runs ahead on a second challenge shows the secret in two cases: when the budget is exceeded, and when the
seal opens on no echo. -/
noncomputable section
open Classical Finset Function Common Common.Threshold
theorem Resets.unharmed {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Log S) {h₀ : Holding τ}
    (m : M.tolerates h₀.com ∅) (g : S.given w.pub h₀) (p : ∀ c, ∃ i, S.card w.pub i = c) (c : ∀ i, ¬ w.Corrupt i)
    (r : ∀ i k h n a, ¬ w.Started i k (.reshare h n a)) : M.Protects w false h₀ := by
  refine ⟨.inl g, fun h x => ?_⟩
  obtain rfl : h = h₀ := by
    cases x with
    | first => rfl
    | next _ a => obtain ⟨aux, _, -, _, -, k, y⟩ := a; exact (r _ _ _ _ _ y).elim
  have : {c ∈ h.com.parties | ¬ M.Honest w h c} = ∅ := filter_eq_empty_iff.2 fun a _ =>
    not_not.2 ⟨(p a).imp fun _ e => ⟨e, trivial⟩, fun ⟨_, _, y⟩ => c _ y.1⟩
  unfold Model.Fit; rw [this]; exact m

namespace Resets.Toy

abbrev S'' := P.sealed U fun _ => none
def first : P.Round := fun _ => (0, .inl (.other ()))
def second : P.Round := fun _ => (0, .inr 1)
def act (x : Command τ ⊕ (P.Order U ⊕ P.Node U)) := call (R := Move.Reply) (Move.step (S := S'') () 0 x)
def ahead : Adversary S'' Unit := fun _ => do
  let _ ← act (.inl (.other ()))
  let _ ← act (.inr (.inl (.start 0 0)))
  let _ ← act (.inr (.inl (.offer 0 first)))
  let _ ← act (.inr (.inl (.go 0)))
  let _ ← act (.inr (.inl (.offer 0 second)))
  let _ ← act (.inr (.inl (.go 0)))
  let _ ← act (.inr (.inr (0, [first])))
  let _ ← act (.inr (.inr (0, [second, first])))
abbrev E'' : Env _ (P.Wide U) := .random fun | .inl x => x.elim | .inr _ => P.coins
theorem sealed_runs : (Model.static fun _ => 0 : Model S'').adv E'' ∅
    (withinSeals fun _ g => pure (g.log.events.length = 8 ∧ (∀ r x n, .step () r x .refused n ∉ g.log.events) ∧
      ∃ x y, g.log.events.head? = some (.step () 0 x (.ran head y) []))) ahead = 1 := by
  simp [ahead, act, first, second, withinSeals, unsealed, Ready, Model.adv, Env.pr_eq_mean, Model.game, Model.play, Env.random,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  refine sure fun _ _ H i r x y n a => ?_
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩]; simp

/-! ## The budget is needed -/
def other : P.Round := fun _ => (0, .inr 0)
theorem second_ne : (second = other) = False :=
  eq_false fun e => absurd (Sum.inr.inj (Prod.mk.inj (congrFun e ())).2) (by decide)
theorem other_ne : (other = second) = False := eq_false fun e => second_ne.mp e.symm
def value (r : Option (P.Said U × List (Note τ))) : ZMod 3 := match r with | some (.ran _ y, _) => y | _ => 0
/-- The one signer is copied after its nonce, both processes run ahead, and each echoes its own challenge. -/
def runner : Adversary S'' (Holding τ × ZMod 3) := fun _ => do
  let _ ← act (.inl (.other ()))
  let _ ← act (.inr (.inl (.start 0 0)))
  let _ ← act (.inr (.inl (.offer 0 first)))
  let _ ← act (.inr (.inl (.go 0)))
  let _ ← act (.inr (.inl (.copy 0 1)))
  let _ ← act (.inr (.inl (.offer 0 other)))
  let _ ← act (.inr (.inl (.go 0)))
  let _ ← act (.inr (.inl (.offer 1 second)))
  let _ ← act (.inr (.inl (.go 1)))
  let _ ← act (.inr (.inr (0, [first])))
  let a ← act (.inr (.inr (0, [other, first])))
  let b ← act (.inr (.inr (0, [second, first])))
  pure (hold, value b - value a)
theorem third {F : ZMod 3 → ZMod 3 → Prop} (h : ∀ a b, F a b → -b = a) :
    (mean (unif (ZMod 3)) fun a => mean (unif (ZMod 3)) fun b => ind (F a b)).toReal ≤ 3⁻¹ := by
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le _ fun a _ => ?_)
  refine (mean_mono _ fun b _ => ind_mono fun y => neg_eq_iff_eq_neg.1 (h a b y)).trans ?_
  rw [mean_ind_eq, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
theorem runner_blind : Blind ∅ runner := fun _ => by simp [runner, act, Prog.Calls, call, bind, Prog.bind, pure]
theorem runner_wins : (Model.static fun _ => 0 : Model S'').adv E'' ∅
    ((Model.static fun _ => 0 : Model S'').recovered fun g _ x => x = (g.state ()).store) runner = 1 := by
  simp [second_ne, other_ne, runner, value, act, first, second, other, Model.recovered, Ready, Model.adv, Env.pr_eq_mean, Model.game, Model.play,
    Env.random, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  refine sure fun _ _ => unharmed _ _ ⟨Nat.one_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) ?_ ?_ <;> simp [Log.Corrupt, Log.Started]
set_option maxHeartbeats 1000000 in
theorem unwrap_loses : M.adv (.random fun x => x.elim) ∅ (M.recovered fun g _ x => x = (g.state ()).1)
    (unwrap ∅ runner) ≤ 1 / 3 := by
  simp [second_ne, other_ne, runner, value, act, first, second, other, Model.recovered, unwrap, opener, Seals.take, Ready, Model.adv,
    Env.pr_eq_mean, Model.game, Model.play, Env.random, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started,
    Log.add, Sessions.Desk.take, Sessions.Takes, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure,
    Functor.map]
  exact third fun _ _ y => y.2
/-- So the claim on secrecy fails once the budget is dropped. -/
theorem sealed_budget_needed : Blind ∅ runner ∧ ¬ (Model.static fun _ => 0 : Model S'').adv E'' ∅
    ((Model.static fun _ => 0 : Model S'').recovered fun g _ x => x = (g.state ()).store) runner ≤
      M.adv (.random fun x => x.elim) ∅ (M.recovered fun g _ x => x = (g.state ()).1) (unwrap ∅ runner) :=
  ⟨runner_blind, fun h => by have := unwrap_loses; rw [runner_wins] at h; linarith⟩
end Resets.Toy

/-! ## The seal is needed

Two signers hold the secret, with a quorum of two. The second is copied after its nonce, and the first echoes one
challenge alone, so the budget holds. -/
namespace Resets.Duo
abbrev τ : Types := { Id := Bool, Card := Bool, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
abbrev P : Sessions τ Empty fun _ => Unit where
  In := ZMod 3
  Out := ZMod 3
  Store := ZMod 3
  Mem := Option (ZMod 3)
  Coins := ZMod 3
  setup := (fun s => ((), fun _ => s)) <$> sample (unif (ZMod 3))
  card _ i := i
  given _ _ := True
  coins := unif (ZMod 3)
  fresh := none
  next _ s m _ x c := .ret <| match x.2, m with
    | .inl _, _ => ((0, []), some c)
    | .inr e, some y => ((y + e * s, []), none)
    | .inr _, none => ((0, []), none)
  tossed _ _ _ _ _ _ := trivial
  verify _ _ _ _ := pure False
  echo _ _ := none
abbrev U : Headers τ := ⟨ℕ, ℕ, fun _ => univ, fun H _ => H, fun _ => 2, .refl ℕ, fun _ _ => True⟩
/-- The sealed form. If `broken` holds, a seal finds its quorum whatever was echoed. -/
abbrev S (broken : Bool) : Scheme τ _ (P.Wide U) := { P.sealed U fun _ => none with
  ideal := fun _ caller x z => pure <| bif broken then (match x with | .post _ => () | .heard _ => (2 : ℕ), z)
    else x.serve caller z }
example : S false = P.sealed U fun _ => none := rfl
def first : P.Round := fun _ => (0, .inl (.other ()))
def ask (e : ZMod 3) : P.Round := fun _ => (0, .inr e)
theorem ask_ne : (ask 0 = ask 1) = False ∧ (ask 1 = ask 0) = False :=
  ⟨eq_false fun e => absurd (Sum.inr.inj (Prod.mk.inj (congrFun e true)).2) (by decide),
    eq_false fun e => absurd (Sum.inr.inj (Prod.mk.inj (congrFun e true)).2) (by decide)⟩
def hold : Holding τ := ⟨(), 2, univ, 0⟩
def act (b i : Bool) (x : Command τ ⊕ (P.Order U ⊕ P.Node U)) := call (R := Move.Reply) (Move.step (S := S b) i 0 x)
def value (r : Option (P.Said U × List (Note τ))) : ZMod 3 := match r with | some (.ran _ y, _) => y | _ => 0
def runner (b : Bool) : Adversary (S b) (Holding τ × ZMod 3) := fun _ => do
  let _ ← act b false (.inl (.other ()))
  let _ ← act b false (.inr (.inl (.start 0 0)))
  let _ ← act b false (.inr (.inl (.offer 0 first)))
  let _ ← act b false (.inr (.inl (.go 0)))
  let _ ← act b false (.inr (.inl (.offer 0 (ask 0))))
  let _ ← act b true (.inl (.other ()))
  let _ ← act b true (.inr (.inl (.start 0 0)))
  let _ ← act b true (.inr (.inl (.offer 0 first)))
  let _ ← act b true (.inr (.inl (.go 0)))
  let _ ← act b true (.inr (.inl (.copy 0 1)))
  let _ ← act b true (.inr (.inl (.offer 0 (ask 0))))
  let _ ← act b true (.inr (.inl (.go 0)))
  let _ ← act b true (.inr (.inl (.offer 1 (ask 1))))
  let _ ← act b true (.inr (.inl (.go 1)))
  let _ ← act b true (.inr (.inr (0, [first])))
  let y ← act b true (.inr (.inr (0, [ask 0, first])))
  let y' ← act b true (.inr (.inr (0, [ask 1, first])))
  pure (hold, value y' - value y)
/-- The budget, read as in `withinSeals`. -/
def budgeted {α : Type} (b : Bool) (win : Goal (S b) α) : Goal (S b) α := fun a g => do
  pure ((← win a g) ∧ Budget (unsealed (lead := fun _ => none) ⟨g.log.pub, g.log.events.map fun
    | .step i r x y n => .step i r x y n | .corrupt i => .corrupt i⟩))
abbrev E : Env _ (P.Wide U) := .random fun | .inl x => x.elim | .inr _ => P.coins
abbrev G (b : Bool) : Model (S b) := .static fun _ => 0
abbrev M : Model P.plain := .static fun _ => 0
set_option maxHeartbeats 1000000 in
theorem broken_shows : (G true).adv E ∅ (budgeted true ((G true).recovered fun g _ x => x = (g.state true).store))
    (runner true) = 1 := by
  simp [ask_ne, runner, value, act, first, ask, budgeted, unsealed, Model.recovered, Ready, Model.adv, Env.pr_eq_mean, Model.game,
    Model.play, Env.random, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take,
    Sessions.Takes, Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure,
    Functor.map]
  refine Toy.sure fun _ _ => ⟨unharmed _ _ ⟨Nat.two_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) ?_ ?_, fun H i r x y n e => ?_⟩
  · simp [Log.Corrupt]
  · simp [Log.Started]
  have small : ∀ (p : Bool → Prop) [DecidablePred p], ¬ p false → #{j ∈ (univ : Finset Bool) | p j} ≤ 1 := fun p _ h =>
    card_le_card (t := {true}) fun j hj => by
      cases j
      exacts [absurd (mem_filter.1 hj).2 h, mem_singleton_self _]
  refine lt_of_le_of_lt (Nat.add_le_add_left (small _ (not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩)) _) ?_
  simp
set_option maxHeartbeats 2000000 in
theorem unwrap_loses : M.adv (.random fun x => x.elim) ∅ (M.recovered fun g _ x => x = (g.state true).1)
    (unwrap ∅ (runner false)) ≤ 1 / 3 := by
  simp [ask_ne, runner, value, act, first, ask, Model.recovered, unwrap, opener, Seals.take, Ready, Model.adv,
    Env.pr_eq_mean, Model.game, Model.play, Env.random, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started,
    Log.add, Sessions.Desk.take, Sessions.Takes, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure,
    Functor.map, filter_insert, filter_singleton]
  exact Toy.third fun _ _ y => y.2
theorem runner_blind : Blind ∅ (runner false) := fun _ => by simp [runner, act, Prog.Calls, call, bind, Prog.bind, pure]
/-- Within the budget, the network finds the secret each time if the seal opens on no echo, and one time in three at
most under the seal of the claim. -/
theorem seal_needed :
    (G true).adv E ∅ (budgeted true ((G true).recovered fun g _ x => x = (g.state true).store)) (runner true) = 1 ∧
    (G false).adv E ∅ (withinSeals ((G false).recovered fun g _ x => x = (g.state true).store)) (runner false) ≤ 1 / 3 := by
  have e : E = .random (wide (fun x => x.elim) P U) := congrArg Env.random (funext fun | .inl x => x.elim | .inr _ => rfl)
  refine ⟨broken_shows, le_trans ?_ unwrap_loses⟩
  rw [e]
  exact (sealed_holds τ Empty _ P U (fun _ => none) (fun _ => 0) (fun x => x.elim) ∅).2.1 (ZMod 3)
    (fun s _ x => x = s true) (runner false) runner_blind
end Resets.Duo
