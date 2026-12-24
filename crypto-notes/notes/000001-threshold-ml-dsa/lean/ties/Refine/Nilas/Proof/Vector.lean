import Refine.Nilas.Proof.Vector.Turns
import Refine.Nilas.Proof.Vector.Cells
import Refine.Nilas.Proof.Vector.Pack
import Refine.Nilas.Proof.Vector.Image
/-! # The claims on vector.rs -/
namespace Refine.Nilas

theorem vectors : Vectors :=
  ⟨negated_spec, rotate_spec, fun p g b _ => rotate_bits_spec p g b, rotate_short_spec, add_rotated_spec,
    fun s p b _ => add_bits_spec s p b, fun s v g b _ => add_rotated_bits_spec s v g b, packed_len_spec, put_polys_spec,
    get_polys_spec, get_vector_spec, poly_below_q_spec, below_q_spec, fun x b hx _ => enc_spec x b hx,
    fun x b _ => dec_spec x b, fun w b _ => enc_vector_spec w b, fun x b _ => dec_vector_spec x b, put_response_spec,
    get_response_spec, image_spec⟩

end Refine.Nilas
