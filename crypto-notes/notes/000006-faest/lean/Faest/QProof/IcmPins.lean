import Faest.Spec.QIdealSanity
import Faest.QProof.IcmSanityDeutsch
/-! The budgets of the quantum ideal-cipher model. -/
namespace Faest.QI.Pins
open Prog hiding pure bind
variable {S : Sig} {κ n m d : Nat} {α : Type}

theorem blind_query (q : S.Q) (k : S.R q → QProg S m d α) : ((QProg.query q k).blind : CP S κ n m d α) =
    .query (S := S.qcipher κ n d) (.ask q) fun r => (k r).blind := rfl

theorem given_blind (B : QProg S m d α) (E : Cipher κ n) : B.blind.given E = B := by
  induction B with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext ih)
  | query q k ih => exact congrArg (QProg.query q) (funext ih)
  | gate U h k ih => exact congrArg (QProg.gate U h) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put h k ih => exact congrArg (QProg.qquery x put h) ih

theorem blind_atMost (P : (S.qcipher κ n d).Q → Bool) (P' : S.Q → Bool) (h : ∀ q, P (.ask q) = P' q) (p')
    (B : QProg S m d α) (j) : (B.blind : CP S κ n m d α).AtMost P p' j ↔ B.AtMost P' p' j := by
  induction B generalizing j with
  | pure a => exact Iff.rfl
  | unif i k ih => exact forall_congr' fun i => ih i j
  | query q k ih => rw [blind_query]; simp only [QProg.AtMost, ih, h]
  | gate U hU k ih => exact ih j
  | measure b k ih => exact forall_congr' fun i => ih i j
  | qquery x put hk k ih =>
    show (QProg.qquery x put hk k.blind).AtMost P p' j ↔ _
    simp only [QProg.AtMost, ih]

theorem calls_blind (B : QProg S m d α) : (B.blind : CP S κ n m d α).Calls 0 0 :=
  ⟨(blind_atMost _ _ (fun _ => rfl) _ B 0).2 (QProg.atMost_false ..),
    (blind_atMost _ _ (fun _ => rfl) _ B 0).2 (QProg.atMost_false ..)⟩

theorem qCipherSteps : QCipherSteps := fun _ _ _ _ _ _ =>
  ⟨fun B => ⟨given_blind B, calls_blind B, fun P j => blind_atMost _ P (fun _ => rfl) _ B j⟩, fun _ _ _ _ =>
    ⟨⟨fun h => ⟨h.1.2 (), h.2 ()⟩, fun h => ⟨⟨Nat.le_add_left .., fun _ => h.1⟩, fun _ => h.2⟩⟩,
      fun h => absurd h.1.1 (by decide), fun _ _ => ⟨fun h => h (), fun h _ => h⟩⟩⟩

theorem qCipherPairs : QCipherPairs := fun _ _ _ z z' t => ⟨same z z' t, calls_same .., fun E => prob_const fun H => by
  have := run_same H z z' t E id
  rw [show (fun b => QProg.pure (id b)) = QProg.pure from rfl, QProg.bind_pure] at this
  rw [this]; cases t (E.answer z) <;> cases t (E.answer z') <;> rfl⟩

theorem closeSane : CloseSane := by unfold CloseSane Close; decide +kernel

end Faest.QI.Pins
