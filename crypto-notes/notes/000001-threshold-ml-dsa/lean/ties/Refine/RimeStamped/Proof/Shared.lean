import Refine.RimeStamped.Statement.Coordinator
import Refine.Rime87.Abs
import Refine.Rime87.Abs.Poly
import Refine.Rime87.Proof.Accept
import Refine.Rime87.Proof.Accept.First
import Refine.Rime87.Proof.Accept.Square
import Refine.Rime87.Proof.Accept.Tables
import Refine.Rime87.Proof.Accept.Wide
import Refine.Rime87.Proof.Arith
import Refine.Rime87.Proof.ArithTurns
import Refine.Rime87.Proof.Base
import Refine.Rime87.Proof.Fips
import Refine.Rime87.Proof.FipsDraws
import Refine.Rime87.Proof.Frame
import Refine.Rime87.Proof.Gauss
import Refine.Rime87.Proof.Keycheck
import Refine.Rime87.Proof.Keycheck.Base
import Refine.Rime87.Proof.Keycheck.Corr
import Refine.Rime87.Proof.Keycheck.Gram
import Refine.Rime87.Proof.Keycheck.Loops
import Refine.Rime87.Proof.Keycheck.Mgf
import Refine.Rime87.Proof.Keycheck.Psi
import Refine.Rime87.Proof.Keycheck.Step
import Refine.Rime87.Proof.Keycheck.Turn
import Refine.Rime87.Proof.Keycheck.Word
import Refine.Rime87.Proof.KeygenLoops
import Refine.Rime87.Proof.Lessen
import Refine.Rime87.Proof.Lists
import Refine.Rime87.Proof.Pack
import Refine.Rime87.Proof.PackMath
import Refine.Rime87.Proof.PackPoly
import Refine.Rime87.Proof.Sample
import Refine.Rime87.Proof.SessionBytes
import Refine.Rime87.Proof.Sets
import Refine.Rime87.Proof.Steer
import Refine.Rime87.Proof.SteerBase
import Refine.Rime87.Proof.SteerCells
import Refine.Rime87.Proof.SteerCloser
import Refine.Rime87.Proof.SteerFlip
import Refine.Rime87.Proof.SteerFloor
import Refine.Rime87.Proof.SteerHint
import Refine.Rime87.Proof.SteerModel
import Refine.Rime87.Proof.SteerScore
import Refine.Rime87.Proof.SteerTable
import Refine.Rime87.Proof.Transform
import Refine.Rime87.Proof.Turns
import Refine.Rime87.Proof.Wipe
import Refine.Rime87.Proof.Wire
import Refine.Rime87.Proof.CombineModel
import Refine.Rime87.Proof.Coordinator.Bytes
import Refine.Rime87.Proof.SessionBase
import Refine.Rime87.Statement.Picks
/-! # The readings and lemmas of Refine/Rime87 that do not read the form -/
namespace Rime.Mldsa87.StampedTie
/-- Some mode of the masked tie, which these lemmas do not read. -/
abbrev plainForm : Rime.Tie.Form := { mode := .plain }
export Rime.Mldsa87.MaskedForm.Tie (Red IsVq IsPair IsSet IsParty AreParties AreSets form_eq IsFrame pair Sized low Is87
  energy_spec exponent_spec passed_spec accept_spec trials_row scale_both trials_spec coef_zeros in_abs in_of_abs isVq_of times_le scale_vz
  add_poly_spec reduce_poly_spec freeze64_spec respond_poly_spec or_zero xor_zero differ_poly_spec zero_spec zero_pair scale_spec times_spec
  add_times_spec add_scaled_spec add_mod_coef add_mod_spec respond_spec equal_spec image_spec zeros_spec conj_spec add_turned_spec
  mul_part_spec mul_turns_spec get_set ext_get mem_get get_mem array_index slice_index vec_index fill_list bytes_get terms Chal IsMat hat
  q_int fips_q wrap32 freeze_spec freeze_lt cast_mod inverse_spec power2round_spec signed_spec residues_spec all_residues_spec
  all_signed_spec wipe_rows mat_vec_spec entry_spec first_length blank_length fixed_get fixed_first tripleAt takenTo takenTo_succ
  takenTo_zero takenTo_lt rej_eq triples_spec entryAt uniform_spec expand_row_spec expand_a_spec sampleInBall_abs sampleInBall_count
  ball_spec sample_in_ball_spec vec_setSlice_val setSlice_fit two_parts new_spec ascii_length ascii_append new_frame hk_frame part_frame
  word_frame shake_array shake_vec public_frame secret_frame stream_frame pair_number_spec coins_spec key_hash_spec message_hash_spec
  commitment_hash_spec pieceWidths rows_fit pieces_small autocorrelation_spec key_check_spec key_check_row Small Both TrialsAre Tame
  rows_tame keyCheck_small small_iff_size dot_spec dots_spec dots_vec Doubled times_conj_sum times_conj_zero correlation_spec vec128
  log_mgf_spec psi_spec positive_spec magnitude_spec clamp_spec least_spec isqrt_spec lessen_poly_zero keep_at lessen_none bitsOf rank
  setNo_map testBit_setNo setNo_lt mem_bitsOf bitsOf_setNo setNo_bitsOf setNo_injective bitsOf_zero mem_listOf listOf_nodup listOf_length
  rank_lt listOf_sorted rank_listOf listOf_rank flatMap_filter listOf_ranks mem_above mem_below mem_others mem_parties parties_length
  sorted_ext nums_sorted above_nums below_nums others_eq above_length below_length others_length get_of_nums above_get below_get
  idxOf_of_get above_idxOf others_nodup others_idxOf pieceSets_nums mem_pieceSets pieceSets_nodup length_pieceSets_filter pieceSets_length
  mem_dealtBy mem_held mem_sent dealtBy_nodup held_nodup sent_nodup dealer_iff dealer_le dealer_some held_length dealt_nodup mem_dealt
  sum_pieceSets sum_held dealtBy_le sent_le held_le secretLength_le choose_le pieceSets_le held_le_six bitPack_congr le_number slice_fixed
  take_fixed reader_new_spec reader_skip_spec reader_take_spec reader_array_spec reader_byte_spec reader_word_spec reader_rest_spec
  reader_done_spec pack_join_spec pack_take_spec pack_put_spec put_wide pack_below_spec number_set le_of_number pack_put_codes_spec
  pack_add_wrapped_spec reader_mod_q_spec codes_loop_spec reader_codes_spec joined joined_succ joined_add joined_congr number_nil
  number_append number_byte eq_bitPack pow256 or_shift shift_lt Wrote Took streamOf field_lt field_bit high_bit place_lt field_congr
  field_digit joined_lt joined_digit joined_digits bitPack_length field_bitPack field_number bitPack_field coef_at coef_all in_iff co1_set
  zeros_eq low_mask take_poly_spec put_poly_spec below_poly_spec wrap_poly_spec stringsOf keep_poly_spec keep_spec blocks_of gaussian_le
  gaussian_tight gaussian_spec halfAt keptTo keptTo_succ keptTo_le keptTo_lt keptTo_congr keptTo_zero sbelow_spec places_spec
  sample_place_spec halves_spec coefficient_spec values_spec bounded_poly_spec bounded_part_spec halves_list joined_length joined_get
  kept_eq bounded_spec five byte_lt five_lt wide_byte shl_one half_spec ten_eq value_spec mask_poly_spec add_mask_spec row_length row_slot
  row_of members_eq bits_one wrap_lt wrapBytes_length field_shift wrap_val wraps_row wraps_length field_wraps bitPack_wraps wraps_of
  wraps_inj field_first field_drop field_take ones ones_succ ones_le ones_card ones_high lt_of_ones ones_rank ones_setNo u16_lt has_spec
  place_spec size_spec members_spec sets_spec dealer_spec keep_loop without_spec nats_get find_loop index_spec has_model place_model
  size_model members_nums members_model others_in_model quorum_spec quorum_model ArePieces pieces_model dealer_model without_model
  dealt_model held_model sent_model sets_model table_spec admissible_spec offset_spec steer_spec IsTable Columns hashAt w1Encode_injective
  chosen pickOf steerAt steerAt_eq value_steer startAt startAt_le start_spec termAt IsTurns sum_below_succ sum_below_zero sum_below_all
  turns_spec laid_turn times_comm wiped_spec same_loop_spec same_spec cut_spec xor_spec length_B getD_B fix_append fix_B bytes_fix
  bytes_fix_self fix_of_take fix_append_left inj_B fix_eq_iff bytes_fixed chunks chunks_length flatMap_bytes_length chunks_get chunks_cons
  chunks_flatMap flatMap_chunks keys_eq drop_flatMap length_le16 le16_eq le64_eq wide_length wide_val wide_congr wide_drop wide_front
  wide_streamOf wide_read wide_inj xorBytes_length xorBytes_getD wide_xor xorBytes_append bytes_xor flatMap_zipWith flat_hide xorBytes_twice
  xorBytes_take xorBytes_comm keys_flat flat_length digs_length read_of of_read cut_take cut_drop cut_add wide_cut cut_images cut_keys
  flatMap_wide_length flatMap_wide_xor drop_flatMap_wide flagAt flagAt_lt joined_flags flagBytes_le flagBytes_length number_flags flags_lt
  flag_digit flagBytes_inj flagBytes_of responseBytes_length field_response responseBytes_inj responseBytes_of told told_none told_some
  answerBytes_eq told_inj answerBytes_inj commitBytes_length commitBytes_of commit_parts)
export Rime.Tie (Poly co1 coef pz vz vq In1 In)
namespace Powers
export Rime.Mldsa87.MaskedForm.Tie.Powers (series power series_eq squares_eq powers_getD neg_ediv_nat range_loop64 pl_four pl_five num_one
  Term div_small first_power_spec add_row_spec num_make num_low wide_square_spec Holds pl wd num pl_succ pl_add wd_lt num_succ num_lt wd_set
  num_set_ge num_set_top num_set wd_zero num_zero index_wd up_spec down_spec one_shl passed wide_add_spec wide_sub_spec wide_div_spec)
end Powers
namespace Powers.Term
export Rime.Mldsa87.MaskedForm.Tie.Powers.Term (even odd)
end Powers.Term
namespace Powers.Holds
export Rime.Mldsa87.MaskedForm.Tie.Powers.Holds (square words)
end Powers.Holds
namespace Chal
export Rime.Mldsa87.MaskedForm.Tie.Chal (sum_le)
end Chal
namespace Gauss
export Rime.Mldsa87.MaskedForm.Tie.Gauss (strings bit_strings value_lane agrees)
end Gauss
namespace Key
export Rime.Mldsa87.MaskedForm.Tie.Key (shr_val add64 sub64 mul64 mul128 normalise_spec rest_spec all_vec sum_corr or_neg cast_64_128
  cast_128_64 zeroize_array val128 val128_set index128 Inside clip small_clip clip_eq corr extend_spec gather_spec gram_spec gram_vec)
end Key
namespace Small
export Rime.Mldsa87.MaskedForm.Tie.Small (scale)
end Small
namespace Kern
export Rime.Mldsa87.MaskedForm.Tie.Kern (index_get slice_get get_set index_pz neg_spec wrapping_add_i64 wrapping_mul_i64 cast_32_64
  cast_64_32 part_vz small_part dot_vz)
end Kern
namespace Doubled
export Rime.Mldsa87.MaskedForm.Tie.Doubled (shift small)
end Doubled
namespace Mgf
export Rime.Mldsa87.MaskedForm.Tie.Mgf (or_nonneg limit_eq one_eq at' at_set index_at update_at Zeros held Laid mirror_spec excess_spec
  cast128 cast_down mul_size grow_spec turns turns_succ logMgf_eq turns_zero clear_ext Meets loop_spec add64 sub64 mul64 k64 k128 rest257
  cut_table held_size doubled over_spec step_spec mirror_get conj_mirror heldV turnF heldV_get turnF_eq sum_rest mgfStep_parts)
end Mgf
namespace Psi
export Rime.Mldsa87.MaskedForm.Tie.Psi (turn after after_succ psi_eq turn_mono after_top after_bound one_spec add mul shr body_spec
  loop_spec)
end Psi
namespace Arith
export Rime.Mldsa87.MaskedForm.Tie.Arith (ieq sign_spec neg_iff below_spec pick_spec trial_lt take_sum skip_lt)
end Arith
namespace Keygen
export Rime.Mldsa87.MaskedForm.Tie.Keygen (list_loop flatMap_take_succ flatMap_take_le grow_loop push_loop leastIn leastIn_take Rising
  rising_parties rising_below above_val first_loop)
end Keygen
namespace Wrote
export Rime.Mldsa87.MaskedForm.Tie.Wrote (start take send send_byte done)
end Wrote
namespace Took
export Rime.Mldsa87.MaskedForm.Tie.Took (start small fill low give fills)
end Took
namespace IsSet
export Rime.Mldsa87.MaskedForm.Tie.IsSet (bit)
end IsSet
namespace ArePieces
export Rime.Mldsa87.MaskedForm.Tie.ArePieces (length get filter idxOf)
end ArePieces
namespace IsMat
export Rime.Mldsa87.MaskedForm.Tie.IsMat (columns)
end IsMat
namespace Steer
export Rime.Mldsa87.MaskedForm.Tie.Steer (RowIs push_get sum_flat best_offset_spec steer_loop_spec take_cut at2 Laid Phased off6 pair_div
  pair_self array_set repeat_get slice_get rows_spec copy_spec vec_put vec_put' sat_sub8 sat_add8 sat_sub16 add8 add16 none_yet steer_q
  wrote cell_row_spec zero_rows cells_spec size_abs least_but_spec nearest_spec stepOf stepAt add_steps_spec steps_row_spec
  closer_floor_spec scoreAt score_spec lowest_spec scan_spec at2_set flipped_spec lift_row_spec lift_spec tent_spec sumOf sumOf_le
  sumOf_zero sumOf_add total_spec tentAt add_tents_spec part_spec cut_spec vec_cut add_row_spec tentSum tents_spec tentSum_le floors_spec
  add_low_spec predicted_spec room hintTerm_eq or_zero add64 times64 hint_part_spec hint_row_spec hint_score_spec least_first FirstLeast
  least_take inside offsetScore sum_rows inside_eq ofFn_get best_of tent tent_le floor_le closer_le cellV cells_eq next_least Nearest
  nearest_eq fine hintTerm plainTerm plainTerm_eq hintScore choose_score hintTerm_mem closeness_spec squares_spec turned_spec row_score_spec
  byteAt rowScore wholeScore rowScore_le rows_le shift_score_spec base_row_spec bases_spec ph ph_val phase_spec co_spec phases_spec
  column_row_spec coarse_row_spec fine_spec low_row_spec vec_phases_spec monomial_spec)
end Steer
namespace Steer.Laid
export Rime.Mldsa87.MaskedForm.Tie.Steer.Laid (turn)
end Steer.Laid
namespace Steer.FirstLeast
export Rime.Mldsa87.MaskedForm.Tie.Steer.FirstLeast (least)
end Steer.FirstLeast
namespace Transform
export Rime.Mldsa87.MaskedForm.Tie.Transform (z z_256 z_512 order_z z_pow_eq_one brv_lt brv_brv brvPerm zeta_pow sum_zeta sum_zeta_of inv256
  intt_ntt rightInverse brv_eq ntt_intt)
end Transform
namespace IsTurns
export Rime.Mldsa87.MaskedForm.Tie.IsTurns (count_le times)
end IsTurns
namespace Combine
export Rime.Mldsa87.MaskedForm.Tie.Combine (toVec_polys polys_toVec toVec_inj toMat toPK_encode weight_toVec on_combine rej_out matrix_out
  ball_in least_mem w1Encode_polys assemble_on)
end Combine
namespace Sess
export Rime.Mldsa87.MaskedForm.Tie.Sess (big dig_bytes seed_bytes key_bytes dig_of dig_inj first_length of_bytes try_ok try_err spec_ite
  residual)
end Sess
end Rime.Mldsa87.StampedTie
