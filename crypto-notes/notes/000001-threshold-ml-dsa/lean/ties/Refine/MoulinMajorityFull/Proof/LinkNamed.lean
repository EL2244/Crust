import Refine.MoulinMajorityFull.Proof.LinkShow
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem named_of_tail {H' H'' : Here G}
    (hnamed : ∀ j ∈ (H'.l.task.partyList ++ H'.l.task.receiverList).erase H'.l.party,
      H'.streams j = some (arcOf H' j H'.l.party j, arcOf H' j j H'.l.party))
    (e1 : H''.streams = H'.streams) (e2 : H''.keys = H'.keys) (e3 : H''.runs = H'.runs) (e4 : H''.l.task = H'.l.task)
    (e5 : H''.l.party = H'.l.party) (e6 : H''.l.sid = H'.l.sid) :
    ∀ j ∈ H''.l.task.dealers.erase H''.l.party, H''.streams j = some (arcOf H'' j H''.l.party j, arcOf H'' j j H''.l.party) := by
  intro j hj
  have hnd := dealers_nodup H''.l.task
  have hne : j ≠ H''.l.party := fun e => by subst e; exact hnd.not_mem_erase hj
  have hjd : j ∈ H''.l.task.dealers := List.mem_of_mem_erase hj
  rw [e4] at hjd
  have hjo : j ∈ H'.l.task.partyList ++ H'.l.task.receiverList :=
    List.mem_append_left _ ((Finset.mem_sort _).2 (dealers_subset _ (List.mem_toFinset.2 hjd)))
  have hj' : j ∈ (H'.l.task.partyList ++ H'.l.task.receiverList).erase H'.l.party := (List.mem_erase_of_ne (e5 ▸ hne)).2 hjo
  have harc (o i k : Party G) : arcOf H'' o i k = arcOf H' o i k := by
    unfold arcOf arcOne
    simp only [Link.streamId, e2, e3, e4, e5, e6]
  rw [e1, hnamed j hj', harc, harc, e5]
end Refine.MoulinMajorityFull
