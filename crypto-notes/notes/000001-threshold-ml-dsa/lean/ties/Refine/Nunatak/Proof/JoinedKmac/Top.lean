import Refine.Nunatak.Statement.JoinedKmac
import Refine.Nunatak.Proof.JoinedKmac.Designed
import Refine.Nunatak.Proof.JoinedLink.All
import Nunatak.Whole.Bytes.Kmac.Main
/-! # The bounds from key generation on, at KMAC -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Labels (kmac)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem secureKmac_of (s : SecurePrf) (k : Nunatak.Whole.Bytes.Kmac.Keyed) : SecureKmac := by
  intro W h g B C D e e' c A n d r m b o P T ⟨a₁, a₂, a₃, a₄, a₅⟩ short M t hP loss
  letI := EarlyRule.specified
  have x := s W h g B C D e e' kmac _ c A n d r m b o P T ⟨a₃, expands_design a₁ a₄ coefficients fun _ => rfl, a₂, a₅⟩ short M t hP
  obtain ⟨-, n₂, -⟩ := counted B c D.O.mac A n d r m b o M
  have le {X : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Nunatak.Whole.Raw padLen)} (hX : X.Calls (fun x => x matches .inr (.deliver ..)) d) : terms (kmacJoint B) c g d r X ≤ loss X :=
    k field (kem B) padLen padLength coefficients (Keygen.Game.code g) (padName B) (linkMac B) kmac c expandA X d r
      (hX.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  have one (strong j) := le ((Nunatak.Whole.Bytes.oneRun_calls c (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B)
    expandA e e' D.Fw H (crateCode h) strong j (toJoined c D.O.mac A) n₂).2.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  have st {o' t} (k : (toJoined c D.O.mac A).KeyCalls o' t) : Stages expandA H (toJoined c D.O.mac A) (both D c A) o' t := fun key =>
    Prog.Calls.of_map (f := fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val))) (by rw [_root_.map_bind]; exact k key true)
  have two (j) : terms (kmacJoint B) c g d r (forgedRun D (kmacJoint B) c e e' h g j A) ≤ loss (forgedRun D (kmacJoint B) c e e' h g j A) :=
    le ((spotRun_calls c (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B) expandA e e' D.Fw H (crateCode h) _ _ _ j
      (st (Nunatak.Whole.Bytes.recount n₂.1 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))
      (st (Nunatak.Whole.Bytes.recount n₂.2 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))).2.1.of_le
      (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  have last : linkCost D (kmacJoint B) c e e' h g A (terms (kmacJoint B) c g d r) n m b o T ≤
      linkCost D (kmacJoint B) c e e' h g A loss n m b o T :=
    Finset.sum_le_sum fun j _ => add_le_add (add_le_add (add_le_add (two j) le_rfl) le_rfl) le_rfl
  exact ⟨x.1.trans (add_le_add (Finset.sum_le_sum fun j _ => add_le_add le_rfl (add_le_add le_rfl (one false j))) last),
    x.2.trans (add_le_add (Finset.sum_le_sum fun j _ => add_le_add le_rfl (add_le_add le_rfl (one true j))) last)⟩
theorem secureOneKey_of (s : SecurePrf) : SecureOneKey := by
  intro W h g B C D e e' c A n d r m b o P T ⟨a₁, a₂, a₃, a₄, a₅⟩ short M t hP loss
  letI := EarlyRule.specified
  have x := s W h g B C D e e' kmac _ c A n d r m b o P T ⟨a₃, expands_design a₁ a₄ coefficients fun _ => rfl, a₂, a₅⟩ short M t hP
  obtain ⟨-, n₂, -⟩ := counted B c D.O.mac A n d r m b o M
  have le {X : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Nunatak.Whole.Raw padLen)} (hX : X.Calls (fun x => x matches .inr (.start _)) 1) : terms (kmacJoint B) c g d r X ≤ loss X :=
    Nunatak.Whole.Bytes.Kmac.loss_le coefficients (Keygen.Game.code g) (padName B) (linkMac B) c expandA kmac d r
      (hX.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  have one (strong j) := le ((Nunatak.Whole.Bytes.oneRun_calls c (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B)
    expandA e e' D.Fw H (crateCode h) strong j (toJoined c D.O.mac A) n₂).1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  have st {o' t} (k : (toJoined c D.O.mac A).KeyCalls o' t) : Stages expandA H (toJoined c D.O.mac A) (both D c A) o' t := fun key =>
    Prog.Calls.of_map (f := fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val))) (by rw [_root_.map_bind]; exact k key true)
  have two (j) : terms (kmacJoint B) c g d r (forgedRun D (kmacJoint B) c e e' h g j A) ≤ loss (forgedRun D (kmacJoint B) c e e' h g j A) :=
    le ((spotRun_calls c (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B) expandA e e' D.Fw H (crateCode h) _ _ _ j
      (st (Nunatak.Whole.Bytes.recount n₂.1 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))
      (st (Nunatak.Whole.Bytes.recount n₂.2 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl)))).1.of_le
      (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
  have last : linkCost D (kmacJoint B) c e e' h g A (terms (kmacJoint B) c g d r) n m b o T ≤
      linkCost D (kmacJoint B) c e e' h g A loss n m b o T :=
    Finset.sum_le_sum fun j _ => add_le_add (add_le_add (add_le_add (two j) le_rfl) le_rfl) le_rfl
  exact ⟨x.1.trans (add_le_add (Finset.sum_le_sum fun j _ => add_le_add le_rfl (add_le_add le_rfl (one false j))) last),
    x.2.trans (add_le_add (Finset.sum_le_sum fun j _ => add_le_add le_rfl (add_le_add le_rfl (one true j))) last)⟩
theorem secureKmac : SecureKmac := secureKmac_of securePrf Nunatak.Whole.Bytes.Kmac.keyed'
theorem secureOneKey : SecureOneKey := secureOneKey_of securePrf

end Refine.Nunatak.Joined
