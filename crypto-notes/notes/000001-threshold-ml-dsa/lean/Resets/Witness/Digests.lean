import Resets.Witness.Pad
import Resets.Proof.Digests
/-! # Witnesses and controls for the forms with digests

A party runs two sessions, each within the budget, and answers one challenge in each. With digests of one value the two
sessions share their nonce, and in the padded form their pad too, so the difference of the answers is the secret. The
reduction finds it one time in three. So each claim needs a term for digests, and long digests hide the secret. The
adversary calls no hash here, so these controls do not show that the term must be a square. -/
noncomputable section
namespace Resets.Toy
open Classical Finset Function Common Common.Threshold

abbrev S₄ (D : Type) := digested D (P₃.padded U Unit (ZMod 2) (fun _ => some first) fun _ _ => [])
def put (D : Type) (o : Command τ ⊕ P₃.Order U) : Prog (Move (S₄ D)) Move.Reply (ZMod 3) := do
  match ← call (R := Move.Reply) (Move.step (S := S₄ D) () 0 (o.map id .inl)) with
  | some (.inl (.ran _ y), _) => pure y
  | _ => pure 0
def twoSessions (D : Type) : Adversary (S₄ D) (Holding τ × ZMod 3) := fun _ => do
  let _ ← put D (.inl (.other ()))
  let _ ← put D (.inr (.start 0 0))
  let _ ← put D (.inr (.start 1 1))
  let _ ← put D (.inr (.offer 0 first))
  let _ ← put D (.inr (.go 0))
  let _ ← put D (.inr (.offer 1 first))
  let _ ← put D (.inr (.go 1))
  let _ ← put D (.inr (.offer 0 other))
  let a ← put D (.inr (.go 0))
  let _ ← put D (.inr (.offer 1 second))
  let b ← put D (.inr (.go 1))
  pure (hold, b - a)
theorem twoSessions_capped (D : Type) : Capped (twoSessions D) 0 11 := fun _ => by
  have one : ∀ (c : Move (S₄ D) → Bool) o, (put D o).Calls c (c (.step () 0 (o.map id .inl))).toNat := fun c o =>
    ⟨le_rfl, fun r => by dsimp only [Prog.bind]; split <;> trivial⟩
  constructor
  · iterate 11 refine Prog.Calls.bind (a := 0) (b := 0) (one _ _) fun _ => ?_
    trivial
  · refine Prog.Calls.bind (a := 1) (b := 10) (one _ _) fun _ => Prog.Calls.bind (a := 1) (b := 9) (one _ _) fun _ =>
      Prog.Calls.bind (a := 1) (b := 8) (one _ _) fun _ => Prog.Calls.bind (a := 1) (b := 7) (one _ _) fun _ =>
      Prog.Calls.bind (a := 1) (b := 6) (one _ _) fun _ => Prog.Calls.bind (a := 1) (b := 5) (one _ _) fun _ =>
      Prog.Calls.bind (a := 1) (b := 4) (one _ _) fun _ => Prog.Calls.bind (a := 1) (b := 3) (one _ _) fun _ =>
      Prog.Calls.bind (a := 1) (b := 2) (one _ _) fun _ => Prog.Calls.bind (a := 1) (b := 1) (one _ _) fun _ =>
      Prog.Calls.bind (a := 1) (b := 0) (one _ _) fun _ => trivial
abbrev G₄ (D : Type) : Model (S₄ D) := .static fun _ => 0
set_option maxHeartbeats 1000000 in
theorem short_shows : shortAdv (P₃.value Unit (ZMod 2)) (G₄ Unit) (.random fun x => x.elim) ∅
    (withinDigests unpadded ((G₄ Unit).recovered fun g _ x => x = (g.state ()).1.store)) (twoSessions Unit) = 1 := by
  simp [shortAdv, aside, keeps, short, shorten, twoSessions, put, first, second, other, withinDigests, long, unpadded, Astray,
    others, sumOver, tokens, Env.pr_eq_mean, Model.recovered, Model.game, Model.play, Env.random, Prog.serve, Model.answer,
    Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, Sessions.Padder.act, holds,
    Scheme.link, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  have one : ∀ {β : Type} {p : PMF β} {g : β → ENNReal}, (∀ a, g a = 1) → mean p g = 1 := fun h => by
    simp only [funext h, mean_const]
  refine (congrArg ENNReal.toReal (one fun _ => one fun _ => one fun _ => one fun _ => one fun _ => one fun _ => ind_pos
    ⟨unharmed _ _ ⟨Nat.one_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) ?_ ?_, fun H i r x y n e => ?_⟩)).trans rfl
  · simp [Log.Corrupt]
  · simp [Log.Started]
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], fun p p' r r' x x' n n' a b => by
    simp at a b; omega⟩]
  simp
set_option maxHeartbeats 1000000 in
theorem lengthen_loses (D : Type) [Fintype D] [Nonempty D] : (Model.static fun _ => 0 : Model P₃.plain).adv (.random fun x => x.elim) ∅
    ((Model.static fun _ => 0 : Model P₃.plain).recovered fun g _ x => x = (g.state ()).1)
    (unwrap ∅ (unpad ∅ (lengthen (P₃.value Unit (ZMod 2)) (twoSessions D)))) ≤ 1 / 3 := by
  simp [twoSessions, put, first, second, other, lengthen, namer, unpad, padder, openTo, unwrap, opener, Seals.take, Ready, Astray,
    tokens, Model.adv, Env.pr_eq_mean, Model.recovered, Model.game, Model.play, Env.random, Prog.serve, Model.answer,
    Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, onOracles, Prog.via, lawWith, call,
    sample, bind, Prog.bind, pure, Functor.map]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le _ fun a _ => mean_le _ fun b _ => ?_)
  refine (mean_mono _ fun c _ => ind_mono fun y => eq_add_of_sub_eq y.2).trans ?_
  rw [mean_ind_eq, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
/-- Within the budget, the network finds the secret each time with digests of one value. With digests from a set `D` it
finds it one time in three, up to the birthday term. -/
theorem digests_needed :
    shortAdv (P₃.value Unit (ZMod 2)) (G₄ Unit) (.random fun x => x.elim) ∅
      (withinDigests unpadded ((G₄ Unit).recovered fun g _ x => x = (g.state ()).1.store)) (twoSessions Unit) = 1 ∧
    ∀ (D : Type) [Fintype D] [Nonempty D], shortAdv (P₃.value Unit (ZMod 2)) (G₄ D) (.random fun x => x.elim) ∅
      (withinDigests unpadded ((G₄ D).recovered fun g _ x => x = (g.state ()).1.store)) (twoSessions D) ≤
        1 / 3 + 121 / Fintype.card D := ⟨short_shows, fun D _ _ => by
  refine ((paddedDigests_holds τ Empty _ P₃ U Unit (ZMod 2) D (fun _ => some first) (fun _ _ => []) (fun _ => 0)
    (fun x => x.elim) ∅ 0 11 quorum_le tells).2.1 (ZMod 3) (fun s _ x => x = s ()) _ (twoSessions_capped D)).trans
    (add_le_add (lengthen_loses D) (le_of_eq ?_))
  norm_num⟩

/-! ## The keyed form -/
abbrev Tag := Fin 1000
abbrev S₅ (D : Type) := digested D (P.keyed U Unit Tag)
def ask (D : Type) (x : Command τ ⊕ P.Order' U Tag) := call (R := Move.Reply) (Move.step (S := S₅ D) () 0 x)
/-- The network offers a round, carries the party's tag back to it, and lets the round run. -/
def round (D : Type) (p H : ℕ) (Y : P.Round) (past : List P.Round) : Prog (Move (S₅ D)) Move.Reply (ZMod 3) := do
  let _ ← ask D (.inr (.inl (.offer p Y)))
  let a ← ask D (.inr (.inr ((), (H, Y :: past), none)))
  let _ ← ask D (.inr (.inr ((), (H, Y :: past), (a.bind fun r => r.1.getRight?).or (some 0))))
  match ← ask D (.inr (.inl (.go p))) with
  | some (.inl (.ran _ y), _) => pure y
  | _ => pure 0
def oneRound (D : Type) : Adversary (S₅ D) Unit := fun _ => do
  let _ ← ask D (.inl (.other ()))
  let _ ← ask D (.inr (.inl (.start 0 0)))
  let _ ← round D 0 0 first []
def twoKeyed (D : Type) : Adversary (S₅ D) (Holding τ × ZMod 3) := fun _ => do
  let _ ← ask D (.inl (.other ()))
  let _ ← ask D (.inr (.inl (.start 0 0)))
  let _ ← ask D (.inr (.inl (.start 1 1)))
  let _ ← round D 0 0 first []
  let _ ← round D 1 1 first []
  let a ← round D 0 0 other [first]
  let b ← round D 1 1 second [first]
  pure (hold, b - a)
abbrev G₅ (D : Type) : Model (S₅ D) := .static fun _ => 0
abbrev μ₅ (z : Slot τ × Unit) := P.val Tag z.1
theorem twoKeyed_capped (D : Type) : Capped (twoKeyed D) 0 19 := fun v => by
  have count (c : Move (S₅ D) → Bool) (k : ℕ) (h : ∀ x, (c (.step () 0 x)).toNat ≤ k) : (twoKeyed D v).Calls c (19 * k) := by
    have one : ∀ x, (ask D x).Calls c k := fun x => (Prog.Calls.call _).mono (h x)
    have four : ∀ p H Y past, (round D p H Y past).Calls c (4 * k) := fun p H Y past =>
      (one _).bind_le (b := 3 * k) (fun _ => (one _).bind_le (b := 2 * k) (fun _ => (one _).bind_le (b := k) (fun _ =>
        (one _).bind_le (b := 0) (fun _ => by split <;> trivial) le_rfl) (by omega)) (by omega)) (by omega)
    exact (one _).bind_le (b := 18 * k) (fun _ => (one _).bind_le (b := 17 * k) (fun _ => (one _).bind_le (b := 16 * k)
      (fun _ => (four ..).bind_le (b := 12 * k) (fun _ => (four ..).bind_le (b := 8 * k) (fun _ => (four ..).bind_le (b := 4 * k)
        (fun _ => (four ..).bind_le (b := 0) (fun _ => trivial) le_rfl) (by omega)) (by omega)) (by omega)) (by omega))
      (by omega)) (by omega)
  exact ⟨count _ 0 fun _ => le_rfl, count _ 1 fun _ => le_rfl⟩
set_option maxHeartbeats 1000000 in
/-- For digests from any set, an honest network is refused nothing, its round runs, and the budget holds. -/
theorem keyed_digests_run (D : Type) [Fintype D] [Nonempty D] : shortAdv μ₅ (G₅ D) .closed ∅
    (withinDigests untagged fun _ g => pure (g.log.events.length = 6 ∧
      (∀ r x n, .step () r x (.inl .refused) n ∉ g.log.events) ∧
      ∃ x y, g.log.events.head? = some (.step () 0 x (.inl (.ran head y)) []))) (oneRound D) = 1 := by
  simp [shortAdv, short, shorten, long, aside, keeps, oneRound, round, ask, first, withinDigests, untagged, Env.pr_eq_mean,
    Model.game, Model.play, Env.closed, Env.fixed, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add,
    Sessions.Desk.take, Sessions.Takes, Sessions.Core.act, Sessions.first, Sessions.val, holds, Scheme.link, onOracles,
    Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  refine (congrArg ENNReal.toReal (ind_pos fun H i r x y n a => ?_)).trans rfl
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩]; simp
set_option maxHeartbeats 4000000 in
theorem keyed_shows : shortAdv μ₅ (G₅ Unit) .closed ∅
    (withinDigests untagged ((G₅ Unit).recovered fun g _ x => x = (g.state ()).1.store)) (twoKeyed Unit) = 1 := by
  simp (config := {maxSteps := 3000000}) [shortAdv, short, shorten, long, aside, keeps, twoKeyed, round, ask, first, second,
    other, withinDigests, untagged, Env.pr_eq_mean, Model.recovered, Model.game, Model.play, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Sessions.Core.act, Sessions.first, Sessions.val, holds, Scheme.link, onOracles, Prog.via, lawWith, call, sample, bind,
    Prog.bind, pure, Functor.map]
  have one : ∀ {β : Type} {p : PMF β} {g : β → ENNReal}, (∀ a, g a = 1) → mean p g = 1 := fun h => by
    simp only [funext h, mean_const]
  refine (congrArg ENNReal.toReal (a₂ := 1) ?_).trans rfl
  repeat (refine one fun _ => ?_)
  refine ind_pos ⟨unharmed _ _ ⟨Nat.one_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) ?_ ?_, fun H i r x y n e => ?_⟩
  · simp [Log.Corrupt]
  · simp [Log.Started]
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], fun p p' r r' x x' n n' a b => by
    simp at a b; omega⟩]
  simp
set_option maxHeartbeats 4000000 in
theorem keyed_loses (D : Type) [Fintype D] [Nonempty D] : M.adv .closed ∅ (M.recovered fun g _ x => x = (g.state ()).1)
    (unguard ∅ (unkey ∅ (lengthen μ₅ (twoKeyed D)))) ≤ 1 / 3 := by
  simp (config := {maxSteps := 3000000}) [twoKeyed, round, ask, first, second, other, lengthen, namer, unkey, tagger,
    Tags.look, unguard, replay, Sessions.Echo.serve, Sessions.val, Model.adv, Env.pr_eq_mean, Model.recovered, Model.game,
    Model.play, Env.closed, Env.fixed, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add,
    Sessions.Desk.take, Sessions.Takes, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le _ fun a _ => mean_le _ fun b _ => ?_)
  refine (mean_mono _ fun c _ => ind_mono fun y => (by have := y.2; linear_combination this : c = b)).trans ?_
  rw [mean_ind_eq, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
/-- With 1,000 tags and 19 steps within the budget, the network finds the secret each time with digests of one value.
With digests from a set `D` it finds it one time in three, up to the terms for tags and digests. -/
theorem keyed_digests_needed :
    shortAdv μ₅ (G₅ Unit) .closed ∅
      (withinDigests untagged ((G₅ Unit).recovered fun g _ x => x = (g.state ()).1.store)) (twoKeyed Unit) = 1 ∧
    ∀ (D : Type) [Fintype D] [Nonempty D], shortAdv μ₅ (G₅ D) .closed ∅
      (withinDigests untagged ((G₅ D).recovered fun g _ x => x = (g.state ()).1.store)) (twoKeyed D) ≤
        1 / 3 + 19 / 1000 + 361 / Fintype.card D := ⟨keyed_shows, fun D _ _ => by
  refine ((keyedDigests_holds τ Empty _ P U Unit Tag D (fun _ => 0) .closed ∅ 0 19 (repeats_fixed _)).2.1 (ZMod 3)
    (fun s _ x => x = s ()) _ (twoKeyed_capped D)).trans ((add_le_add (keyed_loses D) le_rfl).trans (le_of_eq ?_))
  simp only [Fintype.card_fin, Fintype.card_unit]; push_cast; ring⟩

set_option exponentiation.threshold 600 in
/-- The loss of the keyed and of the padded form at keys and tags of 256 bits, digests of 384 bits, `2^128` calls and
`2^70` steps. The birthday term reaches 1 at `2^192` calls, and at `2^128` calls for digests of 256 bits. -/
theorem lengths : (2 : ℝ) ^ 128 / 2 ^ 256 + 2 ^ 70 / 2 ^ 256 + (2 ^ 128 + 2 ^ 70) ^ 2 / 2 ^ 384 < 2.001 / 2 ^ 128 ∧
    (2 : ℝ) ^ 128 / 2 ^ 256 + 2 ^ 128 / 2 ^ 256 + (2 ^ 128 + 2 ^ 70) ^ 2 / 2 ^ 384 < 3.001 / 2 ^ 128 ∧
    ((2 : ℝ) ^ 192 + 0) ^ 2 / 2 ^ 384 = 1 ∧ (1 : ℝ) < (2 ^ 128 + 2 ^ 70) ^ 2 / 2 ^ 256 := by norm_num
end Resets.Toy
