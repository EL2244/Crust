import Refine.SeedEngine.Proof.Fq.Lists
/-! # Residues and the ring F -/
noncomputable section
namespace Refine.SeedEngine.Proof

theorem inF_holds : InF := ⟨isF_zero, fun a b c n ha hb hc => ⟨plusF_spec a b ha hb, minusF_spec a b ha hb, timesF_spec a b ha hb,
  scaleF_spec a c ha hc, embedF_spec c hc, is_nodeF_spec a ha, basisF_spec n a ha, dotF_spec,
  fun st _ _ _ _ h e => drawF_spec st h e⟩⟩

end Refine.SeedEngine.Proof
