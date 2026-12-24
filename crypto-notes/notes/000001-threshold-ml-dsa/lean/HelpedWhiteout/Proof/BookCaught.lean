import HelpedWhiteout.Proof.BookInv
import HelpedWhiteout.Proof.BookShareInv
/-! # A party has recovered once a new process has dealt a batch and holds true tags of all other makers -/
namespace HelpedWhiteout.Book
open Share

theorem caught : Caught all := by
  rintro n D ι X Y B sound s hs i b sv l₁ l₂ hl last hd sure ⟨k₁, k₂, hk, never⟩
  have up : ∀ e ∈ l₁, e ∈ s.log := fun e he => hl ▸ List.mem_append_left _ he
  refine never ⟨b, knows n D ι X Y B sound s hs i b (up _ sure), ((facts n D ι X Y B s hs).dealt i b sv false (up _ hd)).2.1, ?_⟩
  obtain ⟨t, ht, hat⟩ := at_above (.restore i :: l₂) hd
  obtain ⟨u, hu, after, -⟩ := (timed hs).newer t i b sv (hl ▸ hat)
  have hr : At s.log k₂.length (.restore i) := hk ▸ (at_top k₂ _).append k₁
  have early : k₂.length < t := ((At.below (hl ▸ hr)).resolve_right fun h => last h.2).lt.trans_le ht
  have late := after _ early hr
  refine ((At.below (hk ▸ hu)).resolve_left fun h => ?_).2
  have := h.lt
  rw [List.length_cons] at this
  omega
end HelpedWhiteout.Book
