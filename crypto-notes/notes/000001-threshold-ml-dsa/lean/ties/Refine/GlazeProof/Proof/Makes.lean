import Refine.GlazeProof.Statement
import Refine.GlazeProof.Proof.Field
/-! # The calls that make elements -/
namespace Refine.Glaze.Argument

theorem makes : Makes :=
  ⟨zero_canon, one_canon, new_spec, from_i64_spec, from_canonical_spec, fun a b ha hb =>
    ⟨add_spec a b ha hb, sub_spec a b ha hb, mul_spec a b ha hb, neg_spec a ha, inverse_spec a ha, to_u64_spec a ha⟩⟩

end Refine.Glaze.Argument
