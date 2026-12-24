import Refine.MoulinSealedBound.Keys.Proof.Transfer
import Refine.MoulinSealedBound.Proof.Bounds
import Common.Hops.Back
/-! # The bounds on the code, from the bounds on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}
variable {T : Site} {K : MoulinMajority.Kem}

theorem passed_calls (o : Threshold.Move (onBytes T K G) → Bool) (o' : Call G → Bool) (h₁ : ∀ z, o (.oracle (.inl (.inl z))) = o' (.ora z))
    (h₂ : ∀ f, o (.oracle (.inl (.inr (.inl f)))) = o' (.fn f)) (h₃ : ∀ i run x, o (.step i run x) = o' (.step i run x)) (h₄ : ∀ j, o (.ideal none j) = o' (.key j))
    (p : Prog (Call G) Call.Reply α) : ∀ n, Law.Calls o' p n → Law.Calls o (p.via (passed T K)) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n u b m => ih b n (u b m)
  | ask x k ih =>
    intro n u
    cases x with
    | ora z => exact ⟨h₁ z ▸ u.1, fun r => h₁ z ▸ ih r _ (u.2 r)⟩
    | fn f => exact ⟨h₂ f ▸ u.1, fun r => h₂ f ▸ ih r _ (u.2 r)⟩
    | key j => exact ⟨h₄ j ▸ u.1, fun r => h₄ j ▸ ih _ _ (u.2 _)⟩
    | step i run x =>
      by_cases c : MoulinSealedBound.Short x
      · simp only [Prog.via, passed, if_pos c]; exact ⟨h₃ i run x ▸ u.1, fun r => h₃ i run x ▸ ih _ _ (u.2 _)⟩
      · simp only [Prog.via, passed, if_neg c]; exact Law.calls_mono (ih _ _ (u.2 none)) (Nat.sub_le ..)
variable {A : Adversary G α} {n M S : ℕ}
theorem lift_calls (h : ∀ i, Law.Calls Call.isOra (A i) n) (i) : Law.Calls Threshold.Move.isOracle ((lift T K G α).run A i) n := by
  rw [lift_eq]; exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) _ _ (h _)
theorem lift_paced (h : Paced A M S) : Making.Paced ((lift T K G α).run A) M S := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [lift_eq]
  · exact passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) _ _ (h.1 _)
  · refine passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ x => ?_) (fun _ => rfl) _ _ (h.2 _)
    rcases x with _ | _ | _ | _ <;> rfl
theorem lift_profile : (lift T K G α).Profile Call.isOra Threshold.Move.isOracle id := fun x s u => by
  cases x with
  | ora z => exact ⟨.ask (.inl (.oracle (.inl (.inl z)))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | fn f => exact ⟨.ask (.inl (.oracle (.inl (.inr (.inl f))))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | key => cases u
  | step => cases u
theorem lift_steps : (lift T K G α).Steps Call.isOra (onBelow Threshold.Move.isOracle) (fun _ => True) 0 := ⟨fun _ => trivial, fun x s u _ => by
  cases x with
  | ora z => exact (u rfl).elim
  | fn f => exact (u rfl).elim
  | key j => exact ⟨le_rfl, fun _ => trivial⟩
  | step i run x =>
    by_cases c : MoulinSealedBound.Short x
    · simp only [lift, if_pos c]; exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [lift, if_neg c]; trivial, fun _ _ _ => trivial⟩
theorem lifts : Lifts := fun G T K α => ⟨lift_profile, fun _ M _ A => ⟨lift_calls, fun h => ⟨lift_paced h, by
  have own := (Hop.owns _ _ _ _ _ _ _ _ (lift T K G α) _ _ A M h.1).1 _ _ lift_steps
  rwa [zero_mul] at own⟩⟩⟩
theorem lift_gains {v : Gains} (h : Sends Call.isOra A M) : (v.Bounds Call.isOra A → v.Bounds Threshold.Move.isOracle ((lift T K G α).run A)) ∧
    (v.Back Call.isOra A → v.Back Threshold.Move.isOracle ((lift T K G α).run A)) := by
  have profile := lift_profile (T := T) (K := K) (G := G) (α := α)
  have own := (Hop.owns _ _ _ _ _ _ _ _ (lift T K G α) _ _ A M h).1 _ _ lift_steps
  have same : v.under id 0 = v := by cases v; simp [Gains.under]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have := (Hop.passes _ _ _ _ _ _ _ _ (lift T K G α) _ _ _ profile).1 ⟨()⟩ A v _ own hv
    rwa [zero_mul, same] at this
  · have := Hop.back.1 _ _ _ _ _ _ _ _ (lift T K G α) _ _ _ A v _ profile ⟨()⟩ own hv
    rwa [zero_mul, same] at this
theorem Suits.kem (h : Suits T G K) : RealKem.Sized K := fun x m => h.sized.2 _ _ (h.valid x)
theorem unforgeable_of (t : Transfer) (b : Making.UnforgeableHere) : Unforgeable := fun G T K r n M S A h f a m =>
  ((t G T K r h).2.1 A).trans (b G T K n M S _ h.kem f (lift_calls a) (lift_paced m))
theorem secret_of (t : Transfer) (b : Making.Secret) : Secret := fun G T K r n M S pre A h f a m =>
  ((t G T K r h).2.2 A).trans (b G T K n M S pre _ h.kem f (lift_calls a) (lift_paced m))
theorem unforgeableQuantum_of (t : Transfer) (b : UnforgeableHereBy) : UnforgeableQuantum := fun G T K r n d h M S A u f a m =>
  near_down (b G T K n d h M S _ u.kem f ((lift_gains m.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))
    ((lift_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)) (lift_paced m)) ((t G T K r u).2.1 _)
theorem secretQuantum_of (t : Transfer) (b : SecretBy) : SecretQuantum := fun G T K r n d h M S pre A u f a m =>
  near_down (b G T K n d h M S pre _ u.kem f ((lift_gains m.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))
    ((lift_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)) (lift_paced m)) ((t G T K r u).2.2 _)
end Refine.MoulinSealedBound.Keys
