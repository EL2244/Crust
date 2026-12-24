import Refine.SeedEngine.Proof.Short.Lists
/-! # Residues modulo p and their check ring -/
noncomputable section
namespace Refine.SeedEngine.Proof

theorem inS_holds : InS := ⟨fp.reduce_spec, fp.reduce_word_spec, fun a b ha hb => ⟨fp.add_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩,
  fp.sub_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩, fp.mul_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩, fp.inverse_spec a ⟨ha, rfl⟩⟩,
  fun U j s hj hs => ⟨fp.phi_at_spec U j s hj hs, fp.lagrange_at_spec U j s hj hs⟩⟩
theorem bytesS_holds : BytesS := ⟨fun st _ _ out _ _ h e => fp.residues_spec st out h e, fp.take_spec, fp.elements_spec⟩
theorem inP26_holds : InP26 := ⟨isP26_zero, fun a b c n ha hb hc => ⟨fp.P.plus_spec a b ha hb, fp.P.minus_spec a b ha hb,
  fp.P.times_spec a b ha hb, fp.P.scale_spec a c ha hc, fp.P.embed_spec c hc, fp.P.is_node_spec a ha, fp.P.basis_spec n a ha, fp.P.dot_spec,
  fun st _ _ _ _ h e => fp.P.draw_spec st h e⟩⟩

end Refine.SeedEngine.Proof
