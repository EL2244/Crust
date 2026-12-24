import Refine.MoulinMajorityFull.Proof.CheckLink
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
open MoulinMajority
namespace Refine.MoulinMajorityFull.Check
open Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {H : Here G} {f : ℕ}

theorem padReady_of (ht : H.l.task.Ok) (h : ArcsGood H) (hf : f < 32) (arcs : H.l.party ∈ H.l.task.dealers → ShowArcs H f)
    (runs : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) : PadReady H f := fun a ha e => by
  have le := placesOf_le_length H.l.task .Dealers
  have lt {p} (hp : p ∈ sidePlaces H.l.task .Dealers) : p < (allParties H.l.task).length := by
    simp only [sidePlaces, mem_Ico] at hp; omega
  have at_ {p} (hp : p ∈ sidePlaces H.l.task .Dealers) : placeParty H.l.task p H.l.party = (allParties H.l.task)[p]'(lt hp) :=
    List.getD_eq_getElem _ _ (lt hp)
  have seat : (allParties H.l.task)[a]'(lt ha) = H.l.party := by
    rw [partyOfPlace_eq, List.getElem?_eq_getElem (lt ha)] at e; exact Option.some.inj e
  have deal : H.l.party ∈ H.l.task.dealers := by
    have := (inSide_iff ht .Dealers (lt ha)).1 (by simpa [sidePlaces, inSide] using ha)
    rwa [seat] at this
  refine ⟨arcs deal, fun p hp ne => ?_⟩
  have part : placeParty H.l.task p H.l.party ∈ H.l.task.partners H.l.party := by
    rw [at_ hp, Task.partners, if_pos (.inl deal)]
    refine (List.mem_erase_of_ne ?_).2 (List.getElem_mem (lt hp))
    rw [← seat]; exact fun c => ne ((allParties_nodup ht).getElem_inj_iff.1 c)
  refine ⟨runs _ part, fun count hc => h.show part (ne_of_partner ht part) ?_ hf (by omega)⟩
  have me := (at_ ha).trans seat
  rcases le_total a p with c | c
  · rw [min_eq_left c, max_eq_right c]; exact .inl ⟨me, rfl⟩
  · rw [min_eq_right c, max_eq_left c]; exact .inr ⟨rfl, me⟩
end Refine.MoulinMajorityFull.Check
