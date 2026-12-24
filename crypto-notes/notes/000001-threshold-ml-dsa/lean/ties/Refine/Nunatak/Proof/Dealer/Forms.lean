import Refine.Nunatak.Proof.Dealer.FormsPad
import Refine.Nunatak.Proof.Dealer.FormsValid
/-! # Plans, requests, pads and seals -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

/-- A signer's tag on a request. -/
theorem request_tag_spec [nunatak.Ext] {k sid s seed} (K : Keyed k sid s seed) (first : Bool) :
    nunatak.engine.request_tag k sid first ⦃ t => bytes t.val = b32Bytes ((seed s).requestTag (if first then 0 else 1)) ⦄ := by
  unfold nunatak.engine.request_tag
  step with label_spec "request" first label_names.2.2.2.2.2.2 (by decide) as ⟨v, hv⟩
  refine WP.spec_bind (K.seed.requestTag s (if first then 0 else 1) k sid v.deref 0#u32 rfl K.named (by simpa using hv) rfl) fun st ⟨f, g, e⟩ => ?_
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step with Mldsa.squeeze_spec st _ g as ⟨t, y, e1, e2, e3⟩
  have ly : y.val.length = 32 := by simpa using e1
  rw [Array.from_slice_val _ _ ly, e2, ← e, ← e1, ly]
theorem forms [nunatak.Ext] : Forms :=
  ⟨plan_takes, fun r p h ok => WP.spec_mono (encode_spec r (h.raw ▸ rawOf_fits ok)) fun _ e => by rw [e, h.raw, planBytes_eq],
    decode_spec plan_takes, request_spec, read_request_spec plan_takes,
    fun _ _ _ _ i a b => WP.spec_mono (request_tag_spec ⟨a, b⟩ _) fun _ e => by fin_cases i <;> exact e⟩

end Refine.Nunatak.Engine
