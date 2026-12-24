import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinCount
import MoulinMajority.WithoutKeyFile.Proof.Approvals.Plan
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals
open Classical Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.Approvals.Join
variable {G : Setup} {α : Type}

theorem Join.small_of {out : α → D G (Bool × Win)} (h : ∀ a N, Cnt N (out a) 32 0) : Small out := fun a s => (h a _).out s le_rfl
theorem small_unit : Small (G := G) fun _ : Unit => pure (true, .shareModQ 0 0) := small_of fun _ _ => cnt_pure _
theorem small_forged : Small (G := G) fun o : ℕ × Bytes × Sig => pure (true, .forged o.1 o.2.1 o.2.2) := small_of fun _ _ => cnt_pure _
theorem small_cert : Small (G := G) (fun o : ℕ × File => do pure (← certified o.2, .forged o.1 (← holding o.2.1) o.2.2)) :=
  small_of fun _ _ => by
    refine cnt_bind (cnt_cert _) (by decide) (by decide) fun _ => ?_
    exact cnt_bind (cnt_holding _) (by decide) (by decide) fun _ => cnt_pure _
theorem small_trust : Small (G := G) (fun o : ℕ × Report × File => do
    let ok := (← certified o.2.2) ∧ o.2.2.1.origin = o.2.1.name ∧ (← o.2.2.1.keyHash) = (← o.2.1.keyHash)
    pure (decide ok, .forged o.1 (← holding o.2.2.1) o.2.2.2)) :=
  small_of fun _ _ => by
    refine cnt_bind (cnt_cert _) (by decide) (by decide) fun _ => ?_
    refine cnt_bind (cnt_key _) (by decide) (by decide) fun _ => ?_
    refine cnt_bind (cnt_key _) (by decide) (by decide) fun _ => ?_
    exact cnt_bind (cnt_holding _) (by decide) (by decide) fun _ => cnt_pure _
end MoulinMajority.WithoutKeyFile.Approvals
