import Graupel.Model.Witness.Numbers
import Graupel.Model.Witness.Rings
import Graupel.Model.Witness.Draws
import Graupel.Model.Proof.Decode
import Graupel.Model.Proof.Mix
/-! # The top theorems on the model's definitions

The claims are stated in `Graupel.Model.Statement`. -/
namespace Graupel.Model

theorem model_constants : Constants := constants
theorem model_slot_constants : SlotConstants := slot_constants
theorem model_key_rows : KeyRows := key_rows
theorem model_high_bits : HighBits := high_bits
theorem model_embeddings : Embeddings := embeddings
theorem model_test_rate : TestRate := test_rate
theorem model_layout : Layout := layout
theorem model_secret_norm : SecretNorm := secret_norm
theorem model_decodes : Decodes := decodes
theorem model_decode_edge : DecodeEdge := decodes_control
theorem model_sparse : Sparse := sparse
theorem model_mix_scales : MixScales := mix_scales
theorem model_all : All := ⟨constants, slot_constants, key_rows, high_bits, embeddings, test_rate, layout, secret_norm,
  decodes, decodes_control, sparse, mix_scales⟩

end Graupel.Model
