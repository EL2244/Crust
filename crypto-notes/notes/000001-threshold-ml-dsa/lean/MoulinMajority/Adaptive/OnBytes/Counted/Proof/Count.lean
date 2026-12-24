import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Proof.ByteReduced
/-! # The counts of calls between the layers -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code
open Finset Common Common.Hop MoulinMajority.Byte OnBytes.Byte OnBytes.Linking OnBytes.Linking.Count
open Common (Sends onBelow)
variable {G : Setup} {α : Type} {k : Kit G}

theorem low_isOra : Beneath.isOra (G := G) = Low.isOra := by
  funext x
  rcases x with (((_ | _ | _ | _ | (_ | _ | _ | _)) | _ | _ | _) | x)
  all_goals first | rfl | (cases x <;> rfl)
theorem places_le (h : Party G) : #(k.places h) ≤ Counted.width k := le_sup (f := fun h => #(k.places h)) (mem_univ h)
/-- A move on bytes makes at most 2^19 calls below the vault. -/
theorem vault_steps (ideal : Bool) (hk : k.Ok) (hw : Counted.width k ≤ 2 ^ 16) :
    ((wire k α).comp (vault ideal (Party G → Bytes) α)).Steps ByteMove.isOra (onBelow (!Low.isOra ·)) (fun s => Inv s.1) (2 ^ 19) := by
  refine ⟨fun _ _ m => (nomatch m), fun x s o i => Law.spends_map.2 ?_, fun _ _ _ => trivial⟩
  refine spends_serve_inner (vault ideal _ α) _ (Count.weight 1 1 1) (fun y t => Law.calls_map.2 (Law.calls_iff.2 (spends_via _
    (vault_weighs (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _) ideal y)))) s.2
    (wspends_via _ (answer_spends hk.1 x o s.1 i _ 1 1 40003 _ (fun v o => ?_) (fun v _ e u => ?_) (fun v l e h => ?_) (fun h _ _ => ?_) (by omega)))
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | exact u.elim | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    cases v <;> cases e <;> simp only [Count.weight] <;> omega
  · have := places_le (k := k) h; simp only [Count.weight, length_sort]; omega
theorem counts (k : Kit G) : Counts k := fun α A M ideal hk hw hM => by
  have P := tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (wire_profile k α)
  refine ⟨P.2.1 A _ (wire_own_msgs k hk A M hM), fun i => ?_, fun i => Law.calls_mono (reduced_sends k hk A M hM i)
    (Nat.mul_le_mul_right _ (show _ + Counted.width k ≤ _ by omega))⟩
  rw [low_isOra, ← tools.composes]
  exact Law.calls_mono ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (P.2.2 _ _ _ _ _ _ _ (vault_profile ideal _ α))).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (vault_steps ideal hk hw)) i) (by omega)
end MoulinMajority.Adaptive.OnBytes.Code
