import Resets.Witness.Pad
import Resets.Proof.Named
/-! # A witness and a control for identifiers

One party holds a secret `s` and one prepared nonce `y`, which belongs to the session with the number 0. That session
answers once, with `y + e s` for the number `e` of its run. The network runs two sessions of the padded form under two
headers, each within the budget. With identifiers of one value both sessions get the number 0, and the difference of
their answers is the secret, however long the digests are. The reduction finds it one time in three. So the claim needs
a term for identifiers, and long identifiers hide the secret. -/
noncomputable section
namespace Resets.Toy
open Classical Finset Function Common Common.Threshold

abbrev P₆ : Sessions τ Empty fun _ => Unit := { P with
  Store := ZMod 3 × ZMod 3
  Mem := Bool
  setup := (fun s => ((), fun _ => s)) <$> sample (unif (ZMod 3 × ZMod 3))
  fresh := false
  next := fun _ s m n x _ => .ret ((if n = 0 ∧ m = false then s.2 + x.1 * s.1 else 0, []), true)
  tossed := fun _ _ _ _ _ _ => trivial }
variable (D : Type) {I : Type} (code : I ↪ ℕ)
theorem tells_named : Tells (P := P₆.named code) (U := U) fun _ _ => [] := fun _ _ _ _ _ _ _ _ => ⟨by simp, by simp⟩
def opening (H : ℕ) : P₆.Round := fun _ => (H, .inl (.other ()))
abbrev S₆ := digested D ((P₆.named code).padded U Unit (ZMod 2) (fun H => some (opening H)) fun _ _ => [])
def send (run : ℕ) (o : Command τ ⊕ (P₆.named code).Order U) : Prog (Move (S₆ D code)) Move.Reply (ZMod 3) := do
  match ← call (R := Move.Reply) (Move.step (S := S₆ D code) () run (o.map id .inl)) with
  | some (.inl (.ran _ y), _) => pure y
  | _ => pure 0
def session (H : ℕ) : Prog (Move (S₆ D code)) Move.Reply (ZMod 3) := do
  let _ ← send D code H (.inl (.other ()))
  let _ ← send D code H (.inr (.start H H))
  let _ ← send D code H (.inr (.offer H (opening H)))
  send D code H (.inr (.go H))
def twoNamed : Adversary (S₆ D code) (Holding τ × ZMod 3) := fun _ => do
  let a ← session D code 0
  let b ← session D code 1
  pure (hold, b - a)
theorem twoNamed_counted : Counted (twoNamed D code) 0 8 := fun v => by
  have count (c : Move (S₆ D code) → Bool) (k : ℕ) (h : ∀ r x, (c (.step () r x)).toNat ≤ k) :
      (twoNamed D code v).Calls c (8 * k) := by
    have one : ∀ r o, (send D code r o).Calls c k := fun r o =>
      ((Prog.Calls.call _).mono (h r _)).bind_le (b := 0) (fun _ => by split <;> trivial) le_rfl
    have four : ∀ H, (session D code H).Calls c (4 * k) := fun H => (one ..).bind_le (b := 3 * k) (fun _ =>
      (one ..).bind_le (b := 2 * k) (fun _ => (one ..).bind_le (fun _ => one ..) (by omega)) (by omega)) (by omega)
    exact (four 0).bind_le (b := 4 * k) (fun _ => (four 1).bind_le (b := 0) (fun _ => trivial) le_rfl) (by omega)
  exact ⟨count _ 0 fun _ _ => le_rfl, count _ 1 fun _ _ => le_rfl⟩
abbrev G₆ : Model (S₆ D code) := .static fun _ => 0
abbrev M₆ : Model P₆.plain := .static fun _ => 0
abbrev none₆ : Env Empty fun _ => Unit := .random fun x => x.elim
/-- The one identifier is written as the number 0. -/
def zero : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => rfl⟩
variable [Fintype D] [Nonempty D]
set_option maxHeartbeats 1000000 in
theorem named_shows : shortAdv ((P₆.named zero).value Unit (ZMod 2)) (G₆ D zero) (beside Unit none₆) ∅
    (withinDigests unpadded ((G₆ D zero).recovered fun g _ x => x = (g.state ()).1.store.1)) (twoNamed D zero) = 1 := by
  have all : Leaves id ((G₆ D zero).game ∅ (withinDigests unpadded ((G₆ D zero).recovered fun g _ x =>
      x = (g.state ()).1.store.1)) (twoNamed D zero)) := by
    simp [Leaves, zero, shorten, twoNamed, session, send, opening, withinDigests, long, unpadded, Astray, tokens,
      Model.recovered, Model.game, Model.play, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add,
      Sessions.Desk.take, Sessions.Takes, Sessions.Padder.act, Scheme.link, onOracles, Prog.via, call, sample, bind,
      Prog.bind, pure, Functor.map]
    refine fun a b i => ⟨⟨unharmed _ _ ⟨Nat.one_pos, rfl⟩ trivial (fun c => ⟨c, rfl⟩) ?_ ?_,
      (congrArg₂ (· - ·) (if_pos rfl) (if_pos rfl)).trans (add_sub_cancel_left ..)⟩, fun H j r x y n e => ?_⟩
    · simp [Log.Corrupt]
    · simp [Log.Started]
    rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], fun p p' r r' x x' n n' a b => by
      simp at a b; omega⟩]
    simp
  rw [shortAdv, Env.pr_eq_mean]
  simp only [aside, mean_lawWith_map, mean_lawWith_serve]
  exact (congrArg ENNReal.toReal ((mean_congr _ fun s _ => (mean_congr _ fun r hr =>
    ind_pos (lawWith_leaves all _ r hr)).trans (mean_const ..)).trans (mean_const ..))).trans rfl
set_option maxHeartbeats 1000000 in
theorem rename_loses [Fintype I] [Nonempty I] : M₆.adv none₆ ∅ (M₆.recovered fun g _ x => x = (g.state ()).1.1)
    (rename ∅ (unwrap ∅ (unpad ∅ (lengthen ((P₆.named code).value Unit (ZMod 2)) (twoNamed D code))))) ≤ 1 / 3 := by
  simp [twoNamed, session, send, opening, rename, renamer, fetch, lengthen, namer, unpad, padder, openTo, unwrap, opener,
    Seals.take, Ready, Astray, tokens, Model.adv, Env.pr_eq_mean, Model.recovered, Model.game, Model.play, Env.random,
    Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes, onOracles,
    Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map]
  have third (c : ZMod 3) : mean (unif (ZMod 3)) (fun b => ind (b = c)) ≤ ENNReal.ofReal 3⁻¹ := by
    rw [mean_ind_eq, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  rw [mean_comm]; refine mean_le _ fun d _ => ?_
  rw [mean_comm]; refine mean_le _ fun d' _ => ?_
  rw [mean_unif_prod]
  by_cases h' : code d' = 0 ∧ update (fun _ => false) (code d) true (code d') = false
  · have h : code d ≠ 0 := fun e => by have := h'.2; rw [h'.1, e, update_self] at this; cases this
    exact mean_le _ fun a _ => (mean_mono _ fun b _ => ind_mono fun y => by
      have := y.2; rw [if_pos h', if_neg h] at this; linear_combination this).trans (third 0)
  by_cases h : code d = 0
  · exact mean_le _ fun a _ => (mean_mono _ fun b _ => ind_mono fun y => by
      have := y.2; rw [if_neg h', if_pos h] at this; linear_combination -this).trans (third (-a))
  · rw [mean_comm]
    exact mean_le _ fun b _ => (mean_mono _ fun a _ => ind_mono fun y => by
      have := y.2; rw [if_neg h', if_neg h] at this; linear_combination -this).trans (third 0)
/-- Within the budget, the network finds the secret each time with identifiers of one value, for digests from any set
`D`. With identifiers from a set `I` it finds it one time in three, up to the two birthday terms. -/
theorem identifiers_needed :
    shortAdv ((P₆.named zero).value Unit (ZMod 2)) (G₆ D zero) (beside Unit none₆) ∅
      (withinDigests unpadded ((G₆ D zero).recovered fun g _ x => x = (g.state ()).1.store.1)) (twoNamed D zero) = 1 ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (code : I ↪ ℕ),
      shortAdv ((P₆.named code).value Unit (ZMod 2)) (G₆ D code) (beside I none₆) ∅
        (withinDigests unpadded ((G₆ D code).recovered fun g _ x => x = (g.state ()).1.store.1)) (twoNamed D code) ≤
          1 / 3 + 64 / Fintype.card D + 64 / Fintype.card I := ⟨named_shows D, fun I _ _ code => by
  refine ((paddedNamed_holds τ Empty _ P₆ U Unit (ZMod 2) D I code (fun H => some (opening H)) (fun _ _ => []) (fun _ => 0)
    (fun x => x.elim) ∅ 0 8 quorum_le (tells_named code)).2.1 (ZMod 3) (fun s _ x => x = (s ()).1) _
    (twoNamed_counted D code)).trans ((add_le_add (rename_loses D code) le_rfl).trans (le_of_eq ?_))
  push_cast; ring⟩

/-! ## The keyed form -/
/-- A protocol that sends the number under which it works. -/
abbrev P₇ : Sessions τ Empty fun _ => Unit := { P with
  Out := ℕ
  next := fun _ _ m n _ _ => .ret ((n, []), m)
  tossed := fun _ _ _ _ _ _ => trivial }
abbrev S₇ := digested D ((P₇.named code).keyed U Bool Bool)
def pass (x : Command τ ⊕ (P₇.named code).Order' U Bool) := call (R := Move.Reply) (Move.step (S := S₇ D code) () 0 x)
def carry (H : ℕ) : Adversary (S₇ D code) Unit := fun _ => do
  let _ ← pass D code (.inl (.other ()))
  let _ ← pass D code (.inr (.inl (.start 0 H)))
  let _ ← pass D code (.inr (.inl (.offer 0 first)))
  let a ← pass D code (.inr (.inr ((), (H, [first]), none)))
  let _ ← pass D code (.inr (.inr ((), (H, [first]), (a.bind fun r => r.1.getRight?).or (some false))))
  let _ ← pass D code (.inr (.inl (.go 0)))
set_option maxHeartbeats 1000000 in
/-- Under each header the round runs within the budget, and the protocol works under an identifier. -/
theorem named_runs [Fintype I] [Nonempty I] (H : ℕ) : shortAdv (fun z : Slot τ × Bool => (P₇.named code).val Bool z.1)
    (.static fun _ => 0 : Model (S₇ D code)) (beside I .closed) ∅ (withinDigests untagged fun _ g =>
      pure (∃ x d, g.log.events.head? = some (.step () 0 x (.inl (.ran H (code d))) []))) (carry D code H) = 1 := by
  rw [shortAdv, beside_pr]
  simp [under, short, shorten, long, aside, keeps, carry, pass, first, withinDigests, untagged, Model.game, Model.play,
    Env.closed, Env.fixed, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take,
    Sessions.Takes, Sessions.Core.act, Sessions.first, Sessions.val, holds, Scheme.link, onOracles, Prog.via, lawWith, call,
    sample, bind, Prog.bind, pure, Functor.map]
  refine (congrArg ENNReal.toReal ((mean_congr _ fun d _ => ind_pos fun H i r x y n a => ?_).trans (mean_const ..))).trans rfl
  rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨by simp [Log.Corrupt], by simp +contextual⟩]; simp

set_option exponentiation.threshold 600 in
/-- The loss of the two forms at keys and tags of 256 bits, digests and identifiers of 384 bits, `2^128` calls and `2^70`
steps. -/
theorem named_lengths :
    (2 : ℝ) ^ 128 / 2 ^ 256 + 2 ^ 70 / 2 ^ 256 + (2 ^ 128 + 2 ^ 70) ^ 2 / 2 ^ 384 + (2 ^ 128 + 2 ^ 70) ^ 2 / 2 ^ 384 <
      3.001 / 2 ^ 128 ∧
    (2 : ℝ) ^ 128 / 2 ^ 256 + 2 ^ 128 / 2 ^ 256 + (2 ^ 128 + 2 ^ 70) ^ 2 / 2 ^ 384 + (2 ^ 128 + 2 ^ 70) ^ 2 / 2 ^ 384 <
      4.001 / 2 ^ 128 := by norm_num
end Resets.Toy
