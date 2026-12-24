import Ogive.Proof.Shared.ApprovalsBase
import Ogive.Statement.Three.Bound
import Ogive.Statement.Pairs.Bound
/-! # A forgery with fewer than T corrupt or approving parties is a win -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
variable {Γ : Setting}
namespace Three
theorem counted_answer (a : Rho × Mat) (x : Option Pair) (m : Move Γ) (σ : State Γ) (h : ∀ e ∈ σ.log, e.r.Counted) :
    Leaves (fun r => ∀ e ∈ r.2.log, e.r.Counted) (answer a x m σ) := by
  cases m with
  | deal rest => show ∀ e ∈ (ite _ _ _ : _ × State Γ).2.log, _; split_ifs <;> exact h
  | pool S J J' => simp only [answer]; split_ifs; exacts [leaves_map _ fun _ => h, h]
  | toss pid named => simp only [answer]; cases (σ.making pid).filter _; exacts [h, leaves_map _ fun _ => h]
  | keep i pid =>
    simp only [answer]
    split
    · show ∀ e ∈ (dite _ _ _ : State Γ).log, _; split_ifs <;> exact h
    · exact h
  | list i r =>
    refine Gives.orElse (P := fun σ : State Γ => ∀ e ∈ σ.log, e.r.Counted) h ((Gives.true _).bind fun s _ => Gives.bind (P := fun _ => r.Counted) ?_ ?_)
    · exact (gives_list ..).bind fun _ c => (Gives.true _).mono fun _ _ => c
    · exact fun _ c => Gives.pure (List.forall_mem_cons.2 ⟨c, h⟩)
  | score i d₁ r => simp only [answer]; cases σ.key; exacts [h, leaves_map _ fun _ => h]
  | release i d₁ n told => simp only [answer]; cases σ.key; exacts [h, leaves_map _ fun _ => h]
  | _ => exact leaves_map _ fun _ => h
theorem approvals : Approvals := fun Γ 𝒜 => by
  refine on_le_of_inv Ora.law (fun st : (Rho × Mat) × Option Pair × State Γ => ∀ e ∈ st.2.2.log, e.r.Counted)
    (fun _ _ _ he => nomatch he) ?_ ?_ 𝒜
  · rintro (z | m) ⟨a, x, σ⟩ h
    · exact leaves_map _ fun _ => h
    · exact leaves_bind (counted_answer a x m σ h) fun _ k => k
  · rintro g o ⟨a, x, σ⟩ h
    dsimp only
    cases σ.key
    · exact le_rfl
    · exact wins_le h g _ o
end Three
namespace Pairs
variable {slots : Bool}
theorem counted_answer (a : Rho × Mat) (x : Option Pair) (m : Move slots Γ) (σ : State slots Γ) (h : ∀ e ∈ σ.log, e.r.Counted) :
    Leaves (fun r => ∀ e ∈ r.2.log, e.r.Counted) (answer a x m σ) := by
  cases m with
  | deal rest => show ∀ e ∈ (ite _ _ _ : _ × State slots Γ).2.log, _; split_ifs <;> exact h
  | toss i S J => simp only [answer, toss]; split_ifs; exacts [leaves_map _ fun _ => h, h]
  | keep n r => simp only [answer, keep]; cases (σ.runs[n]?.join).filter _; exacts [h, leaves_map _ fun _ => h]
  | «open» i pid b K cm sum link =>
    simp only [answer]; split_ifs
    · refine leaves_bind (P := fun r => ∀ e ∈ r.2.log, e.r.Counted) (leaves_map _ fun _ => h) fun r k => ?_
      show ∀ e ∈ (ite _ _ _ : State slots Γ).log, _; split_ifs <;> exact k
    · exact h
  | list i r =>
    refine Gives.orElse (P := fun σ : State slots Γ => ∀ e ∈ σ.log, e.r.Counted) h
      ((Gives.true _).bind fun s _ => Gives.bind (P := fun _ => r.Counted) ?_ ?_)
    · exact (gives_list ..).bind fun _ c => (Gives.true _).mono fun _ _ => c
    · exact fun _ c => Gives.pure (List.forall_mem_cons.2 ⟨c, h⟩)
  | flags i d₁ start n coin => simp only [answer]; cases σ.key; exacts [h, leaves_map _ fun _ => h]
  | «call» i d₁ n value => simp only [answer]; cases σ.key; exacts [h, leaves_map _ fun _ => h]
  | _ => exact leaves_map _ fun _ => h
theorem approvals : Approvals := fun slots Γ 𝒜 => by
  refine on_le_of_inv Ora.law (fun st : (Rho × Mat) × Option Pair × State slots Γ => ∀ e ∈ st.2.2.log, e.r.Counted)
    (fun _ _ _ he => nomatch he) ?_ ?_ 𝒜
  · rintro (z | m) ⟨a, x, σ⟩ h
    · exact leaves_map _ fun _ => h
    · exact leaves_bind (counted_answer a x m σ h) fun _ k => k
  · rintro g o ⟨a, x, σ⟩ h
    dsimp only
    cases σ.key
    · exact le_rfl
    · exact wins_le h g _ o
end Pairs
end Ogive
