import Common.Hops.Proof.ExpandA.Carry
import Common.Hops.Proof.ExpandA.Hide
import Common.Hops.Proof.ExpandA.Rare
import Common.Hops.Proof.ExpandA.Shape
/-! # From whole matrices to SHAKE128 under ExpandA -/
namespace Common.ExpandA
theorem facts : Facts := ⟨⟨leftInverse, rightInverse⟩, fills, rare⟩
theorem lifts : Lifts := fun _ _ _ _ _ _ _ _ _ _ _ _ A v N s b n _ e => plusShort_of (Hop.chance_nonneg _ _)
  (Short.hides rare _ _ _ _ _ _ _ _ _ _ _ _ A s v N b n) ((Swap.exact _ _ _ _ _ _ _ _ _ _ _ _ A s).trans_le e)
theorem passes : Passes := passing
theorem cheap : Cheap := narrow_cheap
theorem price : Price := ⟨price_counted, price_quantum⟩
theorem carries : Carries := fun _ _ _ _ _ _ _ _ _ _ _ _ s lift hl ha B h =>
  Swap.full_pos _ _ _ _ (h.trans_eq (Swap.lifted_by s lift hl ha B).symm)
theorem tied : Tied := ties
theorem needed : Needed := controls
end Common.ExpandA
