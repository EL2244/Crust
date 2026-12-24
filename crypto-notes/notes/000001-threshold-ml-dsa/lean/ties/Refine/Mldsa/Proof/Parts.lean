import Refine.Mldsa.Statement.Parts
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Exact
/-! # The parts, from the lemmas on single calls -/
namespace Refine.Mldsa

theorem paramsParts : ParamsParts :=
  ⟨@par_stock, @params_spec, @pk_len_spec, @sk_len_spec, @sig_len_spec, @w1_len_spec⟩
theorem scalarParts : ScalarParts :=
  ⟨@reduce_once_spec, @reduce_spec, @reduce_signed_spec, @from_signed_spec, @centre_spec, @add_spec, @sub_spec,
    @mul_spec, @larger_spec, @size_spec⟩
theorem ringParts : RingParts :=
  ⟨@add_assign_spec, @sub_assign_spec, @scale_spec, @product_spec, @add_product_spec, @sub_product_spec,
    @centred_spec, @lifted_spec, @norm_spec, @signed_norm_spec, @vector_norm_spec, @challenge_times_spec,
    @times_ntt_spec⟩
theorem nttParts : NttParts :=
  ⟨@ntt_spec, @intt_spec, @multiply_spec, @multiply_out_spec, @vector_ntt_spec, @vector_intt_spec, @times_spec⟩
theorem roundParts : RoundParts :=
  ⟨@power2round_spec, @decompose_spec, @make_hint_spec, @use_hint_spec, @power2rounds_spec, @high_bits_spec,
    @low_bits_spec, @differences_spec, @use_hints_spec, @weight_spec⟩
theorem keccakParts : KeccakParts :=
  ⟨@shake256_eq, @shake128_eq, @read_h, @labelled_eq, @cshake_eq, @kmac_eq, @keccak_p_spec, @shake128_spec,
    @shake256_spec, @sha3_224_spec, @sha3_256_spec, @sha3_384_spec, @sha3_512_spec, @turbo_shake128_spec,
    @turbo_shake256_spec, @absorb_spec, @with_spec, @finish_spec, @byte_spec, @squeeze_spec, @digest32_spec,
    @digest64_spec, @xof_clone_spec, @absorb_number_spec, @absorb_string_spec, @cshake256_spec, @labelled_spec,
    @kmac256_spec, @finish_kmac_xof_spec⟩
theorem packParts : PackParts :=
  ⟨@pack_spec, @unpack_spec, @pack_centred_spec, @unpack_centred_spec⟩
theorem encodeParts : EncodeParts :=
  ⟨@pk_encode_spec, @pk_decode_spec, @sk_encode_spec, @sk_decode_spec, @hint_weight_spec, @sig_encode_spec,
    @sig_decode_spec, @w1_encode_spec⟩
theorem sampleParts : SampleParts :=
  ⟨@try_sample_in_ball_spec, @sample_in_ball_spec, @try_challenge_spec, @challenge_spec, @try_uniform_spec,
    @uniform_spec, @expand_a_entry_spec, @try_expand_a_spec, @expand_a_spec⟩
theorem secretParts : SecretParts :=
  ⟨@bounded_spec, @expand_s_spec, @expand_mask_spec⟩
theorem hashesParts : HashesParts :=
  ⟨@tr_spec, @mu_internal_spec, @mu_spec, @mu_hashed_spec, @commitment_hash_spec, @split_public_spec,
    @signing_tr_spec, @reduced_spec⟩
theorem exactParts : ExactParts :=
  ⟨@try_sample_in_ball_exact, @sample_in_ball_exact, @try_challenge_exact, @challenge_exact, @try_uniform_exact, @uniform_exact,
    @expand_a_entry_exact, @try_expand_a_exact, @expand_a_exact, @bounded_exact, @expand_s_exact⟩

theorem parts_hold : Parts := ⟨paramsParts, scalarParts, ringParts, nttParts, roundParts, keccakParts, packParts, encodeParts,
  sampleParts, secretParts, hashesParts, exactParts⟩

end Refine.Mldsa
