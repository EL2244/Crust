import MoulinMajority.Sealed.OnBytes.ChosenMoves.Filed.CallerProof
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Vetted.Main
/-! # The theorems on valid key files -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Filed
open Common
theorem file_binds : Binds := binds
theorem claiming_keeps : Keeps := keeps
theorem caller_closes : Closes := closes
theorem trust_derived : Derives := fun G K blank v M ok pos =>
  ⟨fun B f => (((closes G K blank ok pos).1 B).imp (·.trans (add_le_add le_rfl ((le_parts ..).trans (binds G K _ v M _ f.1 f.2).2))) (·.trans (add_le_add le_rfl ((le_parts ..).trans (binds G K _ v M _ f.1 f.2).2)))),
    fun B f => ((closes G K blank ok pos).2 B).trans (add_le_add le_rfl ((le_parts ..).trans (binds G K _ v M _ f.1 f.2).2))⟩
theorem description_derived : Describes := describes
theorem third_bound : Parts := parts
theorem caller_counts : Counts := counts
theorem caller_bounded : Bounded := fun G T K blank n M S s ev co pos f => by
  intro fit e
  have part {α} (B : Client K G α) (h : fit B) := counts G K α blank B n 0 0 M S h.1 h.2.1
  have d := trust_derived G K blank (.counted (n + 7 * M)) M f.1.1 pos
  have ft {α} (B : Client K G α) (h : fit B) := And.intro ((Hop.tools.meets _ _ _ _ _).1 _ _ ((part B h).2.2.1 h.2.2).2) (part B h).2.1.2.1
  have v {α} (B : Client K G α) (h : fit B) := Vetted.unforgeable_here G T K _ _ S _ s ev co f ((keeps G K _ _ 0 0 (.counted 0)).1 ((part B h).2.2.1 h.2.2).2) ((keeps G K _ 0 _ _ (.counted 0)).2 (part B h).2.1.2).1
  refine ⟨fun B h => ⟨(d.1 B (ft B h)).1.trans (add_le_add ?_ (add_le_add (v B h) le_rfl)), (d.1 B (ft B h)).2.trans (add_le_add ?_ (add_le_add (v B h) le_rfl))⟩,
    fun B pre h => (d.2 B (ft B h)).trans (add_le_add (Vetted.secret G T K _ _ S pre _ s ev co f ((part B h).2.2.1 h.2.2).1 (part B h).2.1.1) (add_le_add (v B h) le_rfl))⟩
  · exact (Vetted.unforgeable G T K _ _ S _ s ev co f ((part B h).2.2.1 h.2.2).1 (part B h).2.1.1).trans_eq (by simp only [forging, add_zero])
  · exact Vetted.unforgeable_here G T K _ _ S _ s ev co f ((part B h).2.2.1 h.2.2).1 (part B h).2.1.1
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Filed
