import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyBase
import Refine.MoulinMajorityFull.Proof.LinkShow
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem rounder_start {H : Here G} (hA : ArcsGood H) (hr : H.l.party ∈ H.l.task.rounders) (hK : H.l.task.attempts ≤ 32) (seeded : Audit.Seeded H)
    (sub : ∀ j ∈ H.l.task.rounders, j ∈ H.l.task.dealers) (r64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (named : ∀ j ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, H.streams j = some (arcOf H j H.l.party j, arcOf H j j H.l.party)) :
    RounderStart H := by
  have part (j) (m : j ∈ H.l.task.rounders.erase H.l.party) : j ∈ H.l.task.partners H.l.party := by
    obtain ⟨ne, m⟩ := Finset.mem_erase.1 m
    rw [Task.partners, if_pos (.inl (sub _ hr))]
    exact (List.mem_erase_of_ne ne).2 (List.mem_append_left _ ((Finset.mem_sort _).2 (dealers_subset _ (List.mem_toFinset.2 (sub j m)))))
  have one (j) (m : j ∈ H.l.task.partners H.l.party) (a b : Party G) (h : Bool) : arcOne H j a b .rounding h =
      drawnOf h (Audit.padStream X.toTables H (if h then "field pad" else "round pad") j a b) := by
    have : (H.l.streamId a b .rounding h).input = some (if h then "field pad" else "round pad", [le 2 (H.l.task.number a), le 2 (H.l.task.number b), le 2 0]) := by
      rw [Link.streamId, ← le_two_mod (H.l.task.number a), ← le_two_mod (H.l.task.number b)]; cases h <;> rfl
    rw [arcOne, if_neg nofun, if_pos m, this]; rfl
  refine ⟨seeded, fun j m => r64 j (part j m), fun j m n => ?_, fun j m => ?_⟩
  · have e : H.own.streams j = (arcOf H j H.l.party j, arcOf H j j H.l.party) := by simp [Here.own, named j (other_of_partner (part j m))]
    rw [e]
    exact ⟨by simp only [arcOf, one j (part j m)]; rfl, by simp only [arcOf, one j (part j m)]; rfl⟩
  · have e : min H.l.party j = H.l.party ∧ max H.l.party j = j ∨ min H.l.party j = j ∧ max H.l.party j = H.l.party :=
      (le_total H.l.party j).imp (fun u => ⟨min_eq_left u, max_eq_right u⟩) fun u => ⟨min_eq_right u, max_eq_left u⟩
    have := Audit.cands_le hK
    exact ⟨hA.run (part j m) e (u := .rounding) (b := false) (fun _ _ => rfl) (by omega),
      hA.run (part j m) e (u := .rounding) (b := true) (fun _ _ => rfl) (by omega)⟩
end Refine.MoulinMajorityFull.Batch
