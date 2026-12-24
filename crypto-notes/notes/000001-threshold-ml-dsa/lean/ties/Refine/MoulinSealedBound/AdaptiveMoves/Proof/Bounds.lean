import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Transfer
import Refine.MoulinSealedBound.Proof.Bounds
import Common.Threshold.Refused.Proof.Counts
import Common.OracleGames.Proof.AlikeLaw
import Common.Tools.Same
/-! # The bounds on the code, from the bounds on bytes with falls -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

theorem passed_calls (o : Threshold.Move (onBytes T K G) → Bool) (o' : Call G → Bool) (h₁ : ∀ z, o (.oracle (.inl z)) = o' (.ora z))
    (h₂ : ∀ f, o (.oracle (.inr (.inl f))) = o' (.fn f)) (h₃ : ∀ i run x, o (.step i run (upBidden x)) = o' (.step i run x)) (h₄ : ∀ j, o (.ideal none j) = o' (.key j))
    (h₅ : ∀ i, o (.corrupt i) = o' (.fall i)) (h₆ : ∀ x, o (.oracle (.inr (.inr x))) = o' (.spare x)) (p : Prog (Call G) Call.Reply α) : ∀ n, Law.Calls o' p n → Law.Calls o (p.via (passed T K)) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n u b m => ih b n (u b m)
  | ask x k ih =>
    intro n u
    cases x with
    | ora z => exact ⟨h₁ z ▸ u.1, fun r => h₁ z ▸ ih r _ (u.2 r)⟩
    | fn f => exact ⟨h₂ f ▸ u.1, fun r => h₂ f ▸ ih r _ (u.2 r)⟩
    | spare x => exact ⟨h₆ x ▸ u.1, fun r => h₆ x ▸ ih r _ (u.2 r)⟩
    | key j => exact ⟨h₄ j ▸ u.1, fun r => h₄ j ▸ ih _ _ (u.2 _)⟩
    | fall i => exact ⟨h₅ i ▸ u.1, fun r => h₅ i ▸ ih _ _ (u.2 _)⟩
    | step i run x =>
      by_cases c : Short x
      · simp only [Prog.via, passed, if_pos c]; exact ⟨h₃ i run x ▸ u.1, fun r => h₃ i run x ▸ ih _ _ (u.2 _)⟩
      · simp only [Prog.via, passed, if_neg c]; exact Law.calls_mono (ih _ _ (u.2 none)) (Nat.sub_le ..)
section
variable {A : Adversary G α} {n M r : ℕ}
theorem lifted_calls (h : Law.Calls Call.isOra (A ()) n) (i) : Law.Calls Threshold.Move.isOracle (lifted T K A i) n := by
  rw [lifted_eq]; exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ h
theorem lifted_paced (h : Paced A M r) : Making.Paced (lifted T K A) M r := by
  refine ⟨fun i => ?_, fun y i => ?_⟩ <;> rw [lifted_eq]
  · exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (h.1 _)
  · refine passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ x => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (h.2 i)
    rcases x with _ | _ | _ | _ | _ <;> rfl
end
theorem Suits.even (h : Suits T G K) : T.Even K := ⟨h.context, h.sized.key⟩
theorem unforgeable_of (t : Transfer) (few : AdaptiveMoves.Borne) (b : Making.Unforgeable) : AdaptiveMoves.Unforgeable := fun G T K ρ n M r A h f a m =>
  have u := b G T K n M r _ h.even f (lifted_calls a) (lifted_paced m)
  ⟨((t G T K ρ h).1 A).trans u, fun e v => ((few G T K ρ e h v).1 A).trans u⟩
theorem secret_of (t : Transfer) (few : AdaptiveMoves.Borne) (b : Making.Secret) : AdaptiveMoves.Secret := fun G T K ρ n M r pre A h f a m =>
  have u := b G T K n M r pre _ h.even f (lifted_calls a) (lifted_paced m)
  ⟨((t G T K ρ h).2 A).trans u, fun e v => ((few G T K ρ e h v).2 A).trans u⟩

/-! ## Calls in superposition -/
section
variable {A : Foe G α} {q d h M r : ℕ}
theorem lift_pointwise : Law.Pointwise Call.isOra Threshold.Move.isOracle 1 (lift T K G α).host := fun x s u => by
  cases x with
  | ora z => exact ⟨.ask (.oracle (.inl z)) .ret, And.intro rfl ⟨one_pos, fun _ => trivial⟩, rfl⟩
  | fn f => exact ⟨.ask (.oracle (.inr (.inl f))) .ret, And.intro rfl ⟨one_pos, fun _ => trivial⟩, rfl⟩
  | spare x => exact ⟨.ask (.oracle (.inr (.inr x))) .ret, And.intro rfl ⟨one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases u
theorem lift_counts (x : Call G) (s) : Law.Calls Threshold.Move.isOracle ((lift T K G α).host x s) (x.isOra).toNat := by
  cases x with
  | step i run x =>
    by_cases c : Short x
    · simp only [lift, if_pos c]; exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [lift, if_neg c]; trivial
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem raised_caps (u : A.Caps Call.isOra 1 q d h) : (raised T K A).Caps Threshold.Move.isOracle 1 q d h :=
  ⟨u.1, fun _ => Refused.Proof.caps_serve (h := (lift T K G α).host) lift_counts (fun _ s v => Quantum.plain_served lift_pointwise v s) (u.2 _) _⟩
theorem raised_alike (u : A.Caps Call.isOra 1 q d h) (y) : Alike (lifted T K A.shadow y) ((raised T K A).shadow y) := by
  exact Quantum.shadow_serve (h := (lift T K G α).host) (lift T K G α).last (u.2 ()) (fun f w => Quantum.stays_plain lift_pointwise w) A.start ()
theorem raised_paced (u : A.Caps Call.isOra 1 q d h) (m : Paced A.shadow M r) : Making.Paced (raised T K A).shadow M r :=
  ⟨fun y => ((raised_alike u y).calls_iff _).1 ((lifted_paced m).1 y), fun y i => ((raised_alike u y).calls_iff _).1 ((lifted_paced m).2 y i)⟩
theorem raised_reach (u : A.Caps Call.isOra 1 q d h) (win) : reach T K win (lifted T K A.shadow) = reach T K win (raised T K A).shadow :=
  Prog.Same.pr (.left (.right _ fun _ => .serve (.of_alike (raised_alike u _)) _ _) _) _
theorem Met.up {w fin c s} (u : Met T K w fin r A c s q d h M) : Superposed.Met w fin r (raised T K A) c s q d h M :=
  ⟨u.1.even, u.2.1, ⟨raised_caps u.2.2.1, raised_paced u.2.2.1 u.2.2.2.1⟩, u.2.2.2.2⟩
end
theorem unforgeableQuantum_of (t : Transfer) (few : AdaptiveMoves.Borne) (b : Superposed.UnforgeableQuantum) : UnforgeableQuantum := fun G T K ρ r _ w c s q d h M u =>
  have v := b G T K r _ w c s q d h M u.up
  ⟨near_down v (((t G T K ρ u.1).1 _).trans_eq (raised_reach u.2.2.1 _)), fun e f => near_down v (((few G T K ρ e u.1 f).1 _).trans_eq (raised_reach u.2.2.1 _))⟩
theorem secretQuantum_of (t : Transfer) (few : AdaptiveMoves.Borne) (b : Superposed.SecretQuantum) : SecretQuantum := fun G T K ρ r _ w c s q d h M pre u =>
  have v := b G T K r _ w c s q d h M pre u.up
  ⟨near_down v (((t G T K ρ u.1).2 _).trans_eq (raised_reach u.2.2.1 _)), fun e f => near_down v (((few G T K ρ e u.1 f).2 _).trans_eq (raised_reach u.2.2.1 _))⟩
end Refine.MoulinSealedBound.AdaptiveMoves
