import Stateless.Steps.Witness.Play
/-! # Two controls

Parties that refuse step 9 never give a signature (`mute_never_signs`), so `HonestRunSigns` reads this step. The loss lies below the design's
printed terms at one point (`loss_below_text`). -/
noncomputable section
namespace Stateless.Steps.Witness
open Classical Common

set_option exponentiation.threshold 600 in
/-- **The loss can lie below the design's printed terms**, `(2^12 n + 66 Q)/2^256 + Q²/2^512`: it does at `2^64` requests with no call of the
forger, where `Q = 128 n`. -/
theorem loss_below_text (P : Setup) (hE : Fintype.card P.F.E = 2 ^ 256) (hb : P.blocks = 1536) :
    loss P 0 (2 ^ 64) < ((2 : ℝ) ^ 64 * 2 ^ 12 + 66 * (128 * 2 ^ 64)) / 2 ^ 256 + (128 * 2 ^ 64) ^ 2 / 2 ^ 512 := by
  unfold loss
  simp only [hE, hb]
  norm_num

namespace Mute
variable {Q : Type} {R : Q → Type} {α β : Type}

theorem lb {P : α → Prop} {P' : β → Prop} (p : Prog Q R α) (k : α → Prog Q R β) (hp : Leaves P p)
    (h : ∀ a, P a → Leaves P' (k a)) : Leaves P' (p >>= k) := by
  induction p with
  | ret a => exact h a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem la (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih

/-- Each answer that is no refusal has the property. -/
def Ok (φ : α → Prop) (p : OptionT (Prog Q R) α) : Prop := Leaves (fun r => ∀ a ∈ r, φ a) p.run
theorem ok_bind' {ψ : α → Prop} {φ : β → Prop} (p : OptionT (Prog Q R) α) (k : α → OptionT (Prog Q R) β) (hp : Ok ψ p)
    (h : ∀ a, ψ a → Ok φ (k a)) : Ok φ (p >>= k) :=
  lb _ _ hp fun r hr => by
    cases r with
    | none => intro a ha; cases ha
    | some a => exact h a (hr a rfl)
theorem ok_any (p : OptionT (Prog Q R) α) : Ok (fun _ => True) p := by
  have := lb (P' := fun r : Option α => ∀ a ∈ r, True) p.run pure (la _) fun a _ _ _ => trivial
  rwa [bind_pure] at this
theorem ok_bind {φ : β → Prop} (p : OptionT (Prog Q R) α) (k : α → OptionT (Prog Q R) β) (h : ∀ a, Ok φ (k a)) : Ok φ (p >>= k) :=
  ok_bind' p k (ok_any p) fun a _ => h a
theorem ok_pure {φ : α → Prop} {a : α} (h : φ a) : Ok φ (pure a : OptionT (Prog Q R) α) := fun b hb => by cases hb; exact h
theorem ok_fail {φ : α → Prop} : Ok φ (failure : OptionT (Prog Q R) α) := fun b hb => by cases hb
theorem ok_fail_bind {φ : β → Prop} (k : α → OptionT (Prog Q R) β) : Ok φ ((failure : OptionT (Prog Q R) α) >>= k) :=
  fun b hb => by cases hb
theorem ok_lift {φ : α → Prop} (p : Prog Q R α) (h : Leaves φ p) : Ok φ (OptionT.lift p) :=
  lb _ _ h fun a ha b hb => by cases hb; exact ha
theorem ok_map {φ : β → Prop} (f : α → β) (p : OptionT (Prog Q R) α) (h : ∀ a, φ (f a)) : Ok φ (f <$> p) := by
  rw [map_eq_pure_bind]; exact ok_bind _ _ fun a => ok_pure (h a)
theorem ok_map' {ψ : α → Prop} {φ : β → Prop} (f : α → β) (p : OptionT (Prog Q R) α) (hp : Ok ψ p) (h : ∀ a, ψ a → φ (f a)) :
    Ok φ (f <$> p) := by
  rw [map_eq_pure_bind]; exact ok_bind' _ _ hp fun a ha => ok_pure (h a ha)
theorem lb' {P' : β → Prop} (p : Prog Q R α) (k : α → Prog Q R β) (h : ∀ a, Leaves P' (k a)) : Leaves P' (p >>= k) :=
  lb p k (la p) fun a _ => h a

theorem ok_ite {φ : α → Prop} {c : Prop} [Decidable c] {p q : OptionT (Prog Q R) α} (hp : Ok φ p) (hq : Ok φ q) :
    Ok φ (if c then p else q) := by split_ifs <;> assumption
theorem l_pure {φ : α → Prop} {a : α} (h : φ a) : Leaves φ (pure a : Prog Q R α) := h
variable {P : Setup} {Memo : Type} (h : Hook P Q R Memo) (A : Mat)

theorem dealer_mute (s l n inbox z) : Ok (fun r : Said P => r.sig = fun _ => none) (dealerRound h A s l n inbox z) := by
  unfold dealerRound
  dsimp only
  repeat' (first
    | with_reducible refine ok_ite ?_ ?_
    | with_reducible refine ok_pure ?_
    | with_reducible exact ok_fail
    | with_reducible exact ok_fail_bind _
    | with_reducible refine ok_map _ _ fun _ => ?_
    | with_reducible refine ok_lift _ ?_
    | with_reducible refine ok_bind _ _ fun _ => ?_
    | with_reducible refine l_pure ?_
    | with_reducible refine lb' _ _ fun _ => ?_
    | rfl
    | split)

theorem evaluator_mute (h9 : ∀ x m o a b, h.step9 x m o a b = failure) (s l g y n inbox z) :
    Ok (fun r : Said P × Run P Memo => r.1.sig = fun _ => none) (evaluatorRound h A s l g y n inbox z) := by
  unfold evaluatorRound
  simp only [h9]
  repeat' (first
    | with_reducible refine ok_ite ?_ ?_
    | with_reducible refine ok_pure ?_
    | with_reducible exact ok_fail
    | with_reducible exact ok_fail_bind _
    | with_reducible refine ok_map _ _ fun _ => ?_
    | with_reducible refine ok_lift _ ?_
    | with_reducible refine ok_bind _ _ fun _ => ?_
    | with_reducible refine l_pure ?_
    | with_reducible refine lb' _ _ fun _ => ?_
    | rfl
    | split)

theorem round_mute (h9 : ∀ x m o a b, h.step9 x m o a b = failure) (s l g y n V inbox z) :
    Ok (fun r : Said P × Run P Memo => r.1.sig = fun _ => none) (round h A s l g y n V inbox z) := by
  have key (z : Run P Memo) : Ok (fun r : Said P × Run P Memo => r.1.sig = fun _ => none)
      (if y = 0 then (·, z) <$> dealerRound h A s l n inbox z else evaluatorRound h A s l g y n inbox z) := by
    split_ifs
    · exact ok_map' _ _ (dealer_mute h A s l n inbox z) fun a ha => ha
    · exact evaluator_mute h A h9 s l g y n inbox z
  unfold round
  dsimp only
  repeat' (first
    | exact ok_bind' (ψ := fun r : Said P × Run P Memo => r.1.sig = fun _ => none) _ _ (ok_map' _ _ (dealer_mute h A s l n inbox _) fun a ha => ha) fun r hr => ok_bind _ _ fun _ => ok_pure hr
    | exact ok_bind' _ _ (evaluator_mute h A h9 s l g y n inbox _) fun r hr => ok_bind _ _ fun _ => ok_pure hr
    | exact ok_bind' _ _ (key _) fun r hr => ok_bind _ _ fun _ => ok_pure hr
    | with_reducible refine ok_ite ?_ ?_
    | with_reducible refine ok_bind _ _ fun _ => ?_)

end Mute
open Mute
variable {Q : Type} {R : Q → Type} {P : Setup} {Memo : Type} (h : Hook P Q R Memo) (A : Mat)
/-- **Control of `HonestRunSigns`.** Parties whose hook refuses step 9 never put a signature into a reply. -/
theorem mute_never_signs (h9 : ∀ x m o a b, h.step9 x m o a b = failure) (l rq y g) :
    Ok (fun r : Reply P => r.sig = fun _ => none) (rounds h A l rq y g) := by
  unfold rounds
  dsimp only
  refine ok_bind _ _ fun _ => ok_bind _ _ fun V₀ => ok_bind' _ _ (round_mute h A h9 _ _ _ _ _ _ _ _) fun r0 h0 => ?_
  refine ok_bind' (ψ := fun r : Said P × Run P Memo => r.1.sig = fun _ => none) _ _ ?_ fun r hr => ok_bind _ _ fun _ => ok_pure hr
  generalize rq.deliveries.zipIdx = ds
  induction ds generalizing r0 with
  | nil => exact ok_pure h0
  | cons d ds ih =>
    rw [List.foldlM_cons]
    exact ok_bind' _ _ (ok_bind _ _ fun _ => round_mute h A h9 _ _ _ _ _ _ _ _) fun r hr => ih r hr
end Stateless.Steps.Witness
