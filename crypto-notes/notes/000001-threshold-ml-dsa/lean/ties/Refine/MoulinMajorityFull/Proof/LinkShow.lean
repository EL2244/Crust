import Refine.MoulinMajorityFull.Proof.LinkPadded
import Refine.MoulinMajorityFull.Proof.LinkSpot
import Refine.MoulinMajorityFull.Proof.LocalNamed
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def arcOf (H : Here G) (o i j : Party G) : PairStreams := fun u n => ((arcOne H o i j u false n : Fp), (arcOne H o i j u true n : Fq))

theorem showArcs_of_named (ok : G.Ok) (H : Here G) (f : ℕ) (hf : f < 32)
    (hnamed : ∀ j ∈ H.l.task.dealers.erase H.l.party, H.streams j = some (arcOf H j H.l.party j, arcOf H j j H.l.party)) :
    ShowArcs H f := by
  intro j hj n
  have hnd := dealers_nodup H.l.task
  have hne : j ≠ H.l.party := fun e => by subst e; exact (hnd.not_mem_erase) hj
  have hjd : j ∈ H.l.task.dealers := List.mem_of_mem_erase hj
  have hp : j ∈ H.l.task.partners H.l.party := by
    unfold Task.partners
    refine (List.mem_erase_of_ne hne).2 ?_
    split_ifs
    · exact List.mem_append_left _ ((Finset.mem_sort _).2 (dealers_subset H.l.task (List.mem_toFinset.2 hjd)))
    · exact hjd
  have hnum (i : Party G) : H.l.task.number i % 65536 = H.l.task.number i := by
    refine Nat.mod_eq_of_lt ?_
    have := (point_le ok i).2
    unfold Task.number; split_ifs <;> omega
  have hkeys : H.own.streams j = (arcOf H j H.l.party j, arcOf H j j H.l.party) := by
    simp [Here.own, hnamed j hj]
  have hu : (Use.opening (Fin.ofNat 32 f)) ≠ .online := by simp
  have hf' : (Fin.ofNat 32 f).val = f := by simp [Fin.ofNat, Nat.mod_eq_of_lt hf]
  rw [hkeys]
  refine ⟨?_, ?_⟩
  · show ((arcOne H j H.l.party j _ false n : ℕ) : Fp) = _
    rw [arcOne_run H j H.l.party j _ false hu hp (Or.inr rfl) (Ne.symm hne) "show pad" [le 2 f]
      (by simp [Link.streamId, StreamId.input, hnum, Nat.mod_eq_of_lt hf])]
    simp only [if_neg hne, drawnOf, modulus, Bool.false_eq_true, if_false]
  · show ((arcOne H j j H.l.party _ false n : ℕ) : Fp) = _
    rw [arcOne_run H j j H.l.party _ false hu hp (Or.inl rfl) hne "show pad" [le 2 f]
      (by simp [Link.streamId, StreamId.input, hnum, Nat.mod_eq_of_lt hf])]
    simp only [drawnOf, modulus, Bool.false_eq_true, if_false, if_true]

theorem arcOne_eq (H : Here G) (o i j : Party G) (u : Use) (h : Bool) :
    arcOne H o i j u h = (arcStream H o i j u h).elim 0 (drawnOf h) := by
  unfold arcOne arcStream
  split_ifs
  · rfl
  · cases (H.l.streamId i j u h).input <;> rfl
  · rfl

theorem arcOf_eq_arcAt (H : Here G) (o i j : Party G) : arcOf H o i j = arcAt H o i j := by
  funext u n
  simp only [arcOf, arcAt, arcOne_eq]

theorem namedArcs_of_arcOf (H : Here G)
    (h : ∀ j ∈ H.l.task.partners H.l.party, H.streams j = some (arcOf H j H.l.party j, arcOf H j j H.l.party)) : NamedArcs H := by
  intro j hj
  rw [h j hj, arcOf_eq_arcAt, arcOf_eq_arcAt]
end Refine.MoulinMajorityFull
