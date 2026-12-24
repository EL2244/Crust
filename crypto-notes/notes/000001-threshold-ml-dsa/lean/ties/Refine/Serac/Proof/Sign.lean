import Refine.Serac.Proof.Sign.Digests
import Refine.Serac.Proof.Sign.Top
import Refine.Serac.Proof.Sign.Tags
import Refine.Serac.Proof.Sign.Check
/-! # The claims on a signer's messages up to the release -/
namespace Refine.Serac.Proof
open Aeneas.Std.WP Refine.SeedEngine Sign
variable [X : serac.Ext]

theorem digests_holds : Digests := ⟨Sign.layer_spec, Sign.first_spec, Sign.next_spec, Sign.named_spec⟩

theorem sends_holds : Sends := fun W sh _ L st v out h hv ho => by
  have row := h.share.group.row
  have rd := h.ready
  have := rd.small; have := rd.me
  refine ⟨fun a ha => ⟨top_spec W h v a out hv ha (by omega),
    spec_mono (response_spec st v a (by omega) h.share.s1 hv.c.1 ha.y) fun _ => resQ_iff.2, fun b x k e => ?_⟩,
    fun x rest b hx hr e => spec_mono (stage_spec W h v x rest out hv hx hr (by omega) e) fun _ r =>
      ⟨(resQ_iff.2 r.1).1, (resQ_iff.2 r.1).2, r.2⟩, fun point b hp e => mask_spec W rd L point out hp (by omega) e⟩
  have σ := h.share.sigmas
  have ζ := ha.zeta
  rw [tagged, if_pos k] at σ
  rw [tagging, if_pos k, ← h.signs.1.length] at ζ
  refine tags_spec W rd L v a out ?_ row.cores (Batch.Proof.mem_listed.2 ⟨by omega, h.signs.2⟩) hv.c.1 σ ζ ha.shown (by omega) e
  have := row.cores.degree.2; have := row.cores.slots_le.1
  simp only [N]; omega

theorem checks_holds : Checks := fun _ sh _ v mine sums _ _ h k hv hx hy => by
  have t := h.tag
  have := h.me
  rw [tagged, if_pos k, min_eq_left (by omega), one_mul, one_mul] at t
  exact check_spec sh v mine sums hv.low hv.top t hx hy

end Refine.Serac.Proof
