import MoulinMajority.Sealed.Identify.Proof.AuditPlan
import MoulinMajority.Sealed.Identify.Proof.Forms
/-! # The log of committed batches changes nothing else -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {dec : Reader G}
theorem batch_eq {pub S i key K n} : batch (D := D) dec pub S i key K n = Prod.fst <$> batchAudited dec pub S i key K n := by
  rw [batch, batchAudited]
  refine bind_eq fun a => bind_eq fun _ => bind_eq fun y => ?_
  rw [apply_ite (Prod.fst <$> ·)]
  refine if_congr Iff.rfl (map_pure ..).symm (bind_eq fun _ => bind_eq fun _ => bind_eq fun _ => bind_eq fun y => ?_)
  rcases y with y | ⟨κ, h, x⟩
  · exact (map_pure ..).symm
  · dsimp only; rw [Functor.map_map]; exact (LawfulFunctor.id_map _).symm
theorem lifetime_eq {pub key K} (n : ℕ) : ∀ p, lifetime (D := D) dec pub key K n p = Prod.fst <$> lifetimeAudited dec pub key K n p := by
  induction n with
  | zero => exact fun _ => (map_pure ..).symm
  | succ n ih =>
    intro p
    rw [lifetime, lifetimeAudited]
    refine bind_eq fun a => ?_
    rcases p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · exact (map_pure ..).symm
    · exact (map_pure ..).symm
    dsimp only
    rw [batch_eq, bind_map_left]
    refine bind_eq fun y => ?_
    rw [ih, bind_map_left]
    exact bind_eq fun y => (map_pure ..).symm
theorem whole_eq (pub n) : (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec pub a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
    Coordinator D _) = Prod.map id Prod.fst <$> whole dec pub n := bind_eq fun a => by rw [lifetime_eq, bind_map_left]; exact bind_eq fun y => (map_pure ..).symm
theorem audited_eq (B : Cheaters D) (n) (y : Start D) : B.audited dec n y = (fun u => (((u.1.1.1, u.1.1.2.1.1, u.1.1.2.1.2, u.1.2.missed), u.1.1.2.2), u.1.2.read)) <$>
    ((whole dec y.1.1 n).run {}).serve (cheat B) (B.first y) := by
  unfold Cheaters.audited
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x <;> rfl
theorem sameAudited : SameAudited := fun G V D dec B n z => by
  rw [joined_eq, audited_eq, whole_eq, StateT.run_map, Common.serve_map, Functor.map_map, Functor.map_map]
  rfl
theorem tally_audited (B : Cheaters D) (n z) : Tally (!·.isOracle) G.n (B.audited dec n z) 0 fun y k => y.2.length ≤ k := by
  have := tally_joined dec B n z; rw [sameAudited G V D dec B n z] at this; exact Sure.Tally.unmap this
open MoulinMajority.Sealed.Identify.One in
theorem owed_audited {n o s a N} (z : Start D) (h : Owed o s a (coordCode dec n z) N) : Owed o s a (auditedCode dec n z) N := by
  have := pay_unmap _ _ h
  rw [whole_eq, StateT.run_map] at this
  exact .map _ (pay_unmap _ _ this)
open MoulinMajority.Sealed.Identify.One in
theorem audited_code (B : Cheaters D) (n z) :
    B.audited dec n z = Prod.fst <$> (auditedCode dec n z).serve (beside call (fun _ => sample (unif Dig)) B) (B.first z) := by
  rw [auditedCode, Common.serve_map, Functor.map_map, Cheaters.audited]
  congr 2
  funext x s
  cases x with
  | inl x => rfl
  | inr u => refine congrArg₂ (· >>= ·) (One.via_self _).symm (funext fun y => ?_); unfold salting; cases u.2.salt <;> rfl
end MoulinMajority.Sealed.Identify.Sure.Audit
