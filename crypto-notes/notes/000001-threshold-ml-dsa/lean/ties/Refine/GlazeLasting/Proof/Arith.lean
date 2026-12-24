import Refine.GlazeLasting.Proof.Arith.Pack
import Refine.GlazeLasting.Proof.Arith.Draws
import Refine.GlazeLasting.Proof.Arith.Groups
/-! # The arithmetic closes -/
namespace Refine.GlazeLasting.Arith
open Own
theorem laws : Arith.Laws :=
  ⟨zero, one, modulus, add_spec, sub_spec, neg_spec, mul_spec, add_spec, sub_spec, from_u64_spec, from_words_spec, from_big_spec, from_i128_spec,
    from_i64_spec, value_spec, centred_spec, any_spec, pow_spec, inverse_spec, sum_zero, add_product_spec, add_small_spec, reduce_spec, dot_spec,
    lagrange_spec, size_spec, pack_spec, unpack_masked_spec, unpack_spec, keep_spec, fill_spec, draw_spec⟩
theorem quad : Quad.Laws :=
  ⟨four_zero, of_spec, at_spec, gather_spec, residues_spec, scatter_spec, twice_spec, times_spec, both_spec, sums_zero, add_product_four,
    add_small_four, reduce_four, group_spec, products_spec, dot_four⟩
theorem claim : Arith.Claim := ⟨laws, quad⟩
end Refine.GlazeLasting.Arith
