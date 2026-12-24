import Resets.Proof.Guarded
/-! # A witness and a control for the guarded form

One party holds a secret `s`. A session draws a nonce `y` and answers one challenge `e` with `y + e s`.
An honest network gets its answer within the budget. A copy taken after the nonce answers a second challenge and shows
`s`, while the reduction finds `s` one time in three, so the claim is false without its budget. -/
noncomputable section
namespace Resets.Toy
open Classical Finset Function Common Common.Threshold

abbrev τ : Types := { Id := Unit, Card := Unit, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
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
/-- A header is the one signer's string. -/
abbrev U : Headers τ := ⟨ℕ, ℕ, fun _ => {()}, fun H _ => H, fun _ => 1, .refl ℕ, fun _ _ => True⟩
abbrev S := P.guarded U
abbrev head : U.Head := 0
def hold : Holding τ := ⟨(), 1, {()}, 0⟩
def order (o : P.Order U) : Prog (Move S) Move.Reply (ZMod 3) := do
  match ← call (R := Move.Reply) (Move.step () 0 (.inr o)) with
  | some (.ran _ y, _) => pure y
  | _ => pure 0
/-- The first round, which draws the nonce. -/
def prepare : Prog (Move S) Move.Reply Unit := do
  let _ ← call (R := Move.Reply) (Move.step (S := S) () 0 (.inl (.other ())))
  let _ ← order (.start 0 head)
  let _ ← order (.offer 0 fun _ => (0, .inl (.other ())))
  let _ ← order (.go 0)
def answer (p : ℕ) (e : ZMod 3) : Prog (Move S) Move.Reply (ZMod 3) := do
  let _ ← order (.offer p fun _ => (0, .inr e))
  order (.go p)
def honest : Adversary S Unit := fun _ => do prepare; let _ ← answer 0 1
def copier : Adversary S (Holding τ × ZMod 3) := fun _ => do
  prepare
  let _ ← order (.copy 0 1)
  let a ← answer 0 0
  let b ← answer 1 1
  pure (hold, b - a)
abbrev G : Model S := .static fun _ => 0
abbrev M : Model P.plain := .static fun _ => 0

theorem safe {S : Scheme τ Empty fun _ => Unit} (M : Model S) (w : Log S) (m : M.tolerates hold.com ∅)
    (g : S.given w.pub hold) (c : ¬ w.Corrupt ()) (r : ∀ k h n a, ¬ w.Started () k (.reshare h n a)) :
    M.Protects w false hold := by
  refine ⟨.inl g, fun h x => ?_⟩
  obtain rfl : h = hold := by
    cases x with
    | first => rfl
    | next _ a => obtain ⟨aux, _, -, _, -, k, y⟩ := a; exact (r _ _ _ _ y).elim
  have : {c ∈ hold.com.parties | ¬ M.Honest w hold c} = ∅ :=
    filter_eq_empty_iff.2 fun _ _ => not_not.2 ⟨⟨(), rfl, trivial⟩, fun ⟨_, _, y⟩ => c y.1⟩
  unfold Model.Fit; rw [this]; exact m
theorem sure {F : ZMod 3 → ZMod 3 → Prop} (h : ∀ a b, F a b) :
    (mean (unif (ZMod 3)) fun a => mean (unif (ZMod 3)) fun b => ind (F a b)).toReal = 1 := by
  simp [ind_pos (h _ _)]

/-- The honest network is refused nothing, its six steps end with the answer, and the budget holds. -/
theorem honest_runs : G.adv .closed ∅ (within fun _ g => pure (g.log.events.length = 6 ∧
    (∀ r x n, .step () r x .refused n ∉ g.log.events) ∧ ∃ x y, g.log.events.head? = some (.step () 0 x (.ran head y) [])))
    honest = 1 := by
  simp [honest, within, Model.adv, Env.pr_eq_mean, Model.game, Model.play, prepare, answer, order, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  refine sure fun _ _ => ?_
  intro H i r x y n a
  obtain rfl : H = 0 := by simp at a; rcases a with a | a <;> simp [a]
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩]; simp
/-- With a copy the adversary always finds the secret. -/
theorem copier_wins : G.adv .closed ∅ (G.recovered fun g _ x => x = (g.state ()).store) copier = 1 := by
  simp [copier, Model.recovered, Model.adv, Env.pr_eq_mean, Model.game, Model.play, prepare, answer, order, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  exact sure fun _ _ => safe _ _ ⟨Nat.one_pos, rfl⟩ trivial (by simp [Log.Corrupt]) (by simp [Log.Started])
/-- The reduction, whose plain session answers once, finds it one time in three. -/
theorem reduction_loses :
    M.adv .closed ∅ (M.recovered fun g _ x => x = (g.state ()).1) (unguard ∅ copier) ≤ 1 / 3 := by
  have ne : ((fun _ : Unit => ((0 : ℕ), (Sum.inr (1 : ZMod 3) : Command τ ⊕ ZMod 3))) = fun _ => (0, .inr 0)) = False :=
    eq_false fun e => absurd (Sum.inr.inj (Prod.mk.inj (congrFun e ())).2) (by decide)
  simp [ne, copier, Model.recovered, unguard, replay, Model.adv, Env.pr_eq_mean, Model.game, Model.play, prepare, answer, order, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le _ fun a _ => ?_)
  refine (mean_mono _ fun b _ => ind_mono fun y => neg_eq_iff_eq_neg.1 y.2).trans ?_
  rw [mean_ind_eq, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
/-- So the claim on secrecy fails once the budget is dropped. -/
theorem budget_needed :
    ¬ G.adv .closed ∅ (G.recovered fun g _ x => x = (g.state ()).store) copier ≤
      M.adv .closed ∅ (M.recovered fun g _ x => x = (g.state ()).1) (unguard ∅ copier) := fun h => by
  have := reduction_loses
  rw [copier_wins] at h; linarith
end Resets.Toy

/-! ## A copy inside the budget

Two parties sign with a quorum of two. The second is copied, both of its processes run the round, and they send the same
value. -/
namespace Resets.Pair
open Classical Finset Function Common Common.Threshold
abbrev τ : Types := { Id := Bool, Card := Bool, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
abbrev P : Sessions τ Empty fun _ => Unit where
  In := Unit
  Out := Bool
  Store := Unit
  Mem := Unit
  Coins := Bool
  setup := pure ((), fun _ => ())
  card _ i := i
  given _ _ := True
  coins := unif Bool
  fresh := ()
  next _ _ _ _ _ c := .ret ((c, []), ())
  tossed _ _ _ _ _ _ := trivial
  verify _ _ _ _ := pure False
  echo _ _ := none
abbrev U : Headers τ := ⟨ℕ, ℕ, fun _ => univ, fun H _ => H, fun _ => 2, .refl ℕ, fun _ _ => True⟩
abbrev S := P.guarded U
def X : P.Round := fun _ => (0, .inl (.other ()))
def order (i : Bool) (o : P.Order U) : Prog (Move S) Move.Reply Unit := do
  let _ ← call (R := Move.Reply) (Move.step (S := S) i 0 (.inr o))
def arm (i : Bool) : Prog (Move S) Move.Reply Unit := do
  let _ ← call (R := Move.Reply) (Move.step (S := S) i 0 (.inl (.other ())))
def A : Adversary S Unit := fun _ => do
  arm false; arm true
  order false (.start 0 0); order true (.start 0 0); order true (.copy 0 1)
  order false (.offer 0 X); order true (.offer 0 X); order true (.go 0); order true (.offer 1 X); order true (.go 1)
theorem copy_within : (Model.static fun _ => 0 : Model S).adv .closed ∅ (within fun _ g => pure (g.log.events.length = 10 ∧
    (∀ i r x n, .step i r x .refused n ∉ g.log.events) ∧ ∃ y, .step true 0 (.inr (.go 0)) (.ran 0 y) [] ∈ g.log.events ∧
      .step true 0 (.inr (.go 1)) (.ran 0 y) [] ∈ g.log.events)) A = 1 := by
  simp [A, within, Model.adv, Env.pr_eq_mean, Model.game, Model.play, order, arm, X, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map,
    filter_insert, filter_singleton]
  have sure : ∀ F : Bool → Prop, (∀ a, F a) → (mean (unif Bool) fun a => ind (F a)).toReal = 1 := fun F h => by
    simp [ind_pos (h _)]
  refine sure _ fun a H i r x y n e => ?_
  obtain rfl : H = 0 := by simp at e; rcases e with e | e <;> simp [e]
  have small : ∀ (p : Bool → Prop) [DecidablePred p], ¬ p false → #{j ∈ (univ : Finset Bool) | p j} ≤ 1 := fun p _ h =>
    card_le_card (t := {true}) fun j hj => by
      cases j
      exacts [absurd (mem_filter.1 hj).2 h, mem_singleton_self _]
  refine lt_of_le_of_lt (Nat.add_le_add_left (small _ (not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩)) _) ?_
  simp
end Resets.Pair

namespace Resets
open Classical Common.Threshold
/-- Headers exist for countably many machines and strings: lists of signers with their strings. -/
def Headers.lists (τ : Types) (Str : Type) [Countable τ.Id] [Countable Str] [Inhabited Str]
    (quorum : List (τ.Id × Str) → ℕ) (fits : List (τ.Id × Str) → Command τ → Prop) : Headers τ :=
  ⟨List (τ.Id × Str), Str, fun l => (l.map Prod.fst).toFinset, fun l i => (l.lookup i).getD default, quorum,
    (nonempty_embedding_nat _).some, fits⟩
end Resets
