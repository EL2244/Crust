import Refine.GlazeLasting.Proof.Ring.Quadratic
import Refine.GlazeLasting.Proof.Ring.Undo
/-! # The calls of ring.rs modulo Q -/
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Finset

theorem laws [Arith.Laws] [Quad.Laws] : Laws text where
  forward _ _ h hn hs := spec_mono (forward_list h hn hs) fun _ hr => ⟨hr, hr.len.trans (each_len _)⟩
  backward _ _ h hn hs := spec_mono (backward_list h hn hs) fun _ hr => ⟨hr, hr.len.trans (each_len _)⟩
  inner _ k A _ v hV h hn := spec_mono (inner_pt hV (hn ▸ h.pt)) fun _ hr =>
    ⟨Pt.each (g := fun j i => ∑ u ∈ range k, entry k A j u i * v[256 * u + i]!) hr, hr.1⟩
  quadratic _ k A _ v hV h hn := spec_mono (quadratic_pt hV (hn ▸ h.pt)) fun _ hr =>
    ⟨Pt.each (g := fun j i => ∑ u ∈ range k, ∑ w ∈ Ico u k, (if u = w then 1 else 2) * entry k A j u i * entry k A j w i * v[256 * place k u w + i]!) hr, hr.1⟩
  adjoint _ _ _ _ _ hV h hn := spec_mono (adjoint_list hV h hn) fun _ hr => ⟨hr, hr.len.trans (by simp only [text, flip, backward, each_len])⟩
theorem claim : Claim := ⟨laws, undoes⟩
end Refine.GlazeLasting.Ring
