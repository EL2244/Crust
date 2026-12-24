import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.Bytes.CtlGateStart
import MoulinMajority.Witness.OnBytes.RunBytesLap
open Moulin.Proof.Box MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common

variable {tab : Wit.Tab kit} {h : Bytes → Dig} {S : Script} {L : Low Below S.g h}

theorem gb_tab_hash (sd : Sound tab L) (m : Below) (x : Bytes) : tab (.inr (.inl (.hash x))) = h x := by
  obtain ⟨y, s', a, -, -, -, nice⟩ := L.sec (.hash x) rfl m (fun e => by cases e)
  have u := sd _ _ _ _ a
  change (y, s') ∈ (fixed tab (.ask (.inr (.inl (.hash x))) fun y => .ret (List.ofFn y, m))).support at u
  have e := (PMF.mem_support_pure_iff _ _).1 u
  have e1 : y = List.ofFn (tab (.inr (.inl (.hash x)))) := congrArg Prod.fst e
  exact List.ofFn_injective (e1.symm.trans nice)
theorem gb_tab_ora (sd : Sound tab L) (m : Below) (z : Ora) : tab (.inl (.inr (.inr z))) = S.g z := by
  have u := sd _ _ _ _ (L.ora z m)
  change (S.g z, m) ∈ (fixed tab (.ask (.inl (.inr (.inr z))) fun y => .ret (y, m))).support at u
  exact (congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 u)).symm
end MoulinMajority.ByteMove.Run.OnBytes

namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.OnBytes

theorem gb_keyAt {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig} {S : Script} {L : ByteMove.Run.Low ByteMove.Run.Below S.g h} (sd : Sound tab L)
    (m : ByteMove.Run.Below) {lv : ℕ} (g : Gt kit lv) (htab : ∀ v, g (.inr v) = tab v) (r : Report) (e1 : r.rho = S.key.rho) (e2 : r.t = S.key.t) :
    ggKeyAt kit g r = Approvals.keyOf S.g h S.key.rho S.key.t := by
  have hH (x : Bytes) : g (.inr (.inr (.inl (.hash x)))) = h x := (htab _).trans (gb_tab_hash sd m x)
  have hO (z : Ora) : g (.inr (.inl (.inr (.inr z)))) = S.g z := (htab _).trans (gb_tab_ora sd m z)
  obtain ⟨roster, name, rho, T, old⟩ := r
  simp only at e1 e2
  subst e1 e2
  simp only [ggKeyAt, ggKey, ggImage, hH, hO, Approvals.keyOf, keyParts, hashOf, imageOf']
end MoulinMajority.OnBytes.Witness
