import Obstacles.ReshareLeak.Proof.Receive

/-! # The resharing step: top theorems -/

namespace ReshareLeak

theorem honest_runs_pass : HonestRunsPass := honest_runs_pass'

theorem view_hides_share : ViewHidesShare := view_hides_share'

theorem faulty_has_threshold : FaultyHasThreshold := faulty_has_threshold'

theorem faulty_shows_pad : VerdictShowsPad recvFaulty (P / 2) := faulty_shows_pad'

theorem late_refusal_shows_pad : VerdictShowsPad (recvLate 2) (2 * q - 1) := late_shows_pad'

theorem pad_shows_parity : PadShowsParity := pad_shows_parity'

theorem faulty_shows_parity : PassShowsParity recvFaulty (P / 2) := pass_shows_parity faulty_shows_pad'

theorem late_refusal_shows_parity : PassShowsParity (recvLate 2) (2 * q - 1) := pass_shows_parity late_shows_pad'

theorem faulty_parts_two_worlds : PartsSmallKeys recvFaulty := faulty_parts'

theorem late_refusal_parts_two_worlds : PartsSmallKeys (recvLate 2) := late_parts'

theorem affine_parts_no_worlds : AffinePartsNoWorlds := affine_parts_none'

theorem faulty_is_not_affine : ¬ Affine recvFaulty := not_affine_of_parts faulty_parts'

theorem late_refusal_is_not_affine : ¬ Affine (recvLate 2) := not_affine_of_parts late_parts'

theorem fixed_is_affine : FixedIsAffine := fixed_is_affine'

theorem fixed_is_simulated : FixedIsSimulated := fixed_is_simulated'

theorem fixed_parts_no_worlds : ¬ PartsTwoWorlds (recvFixed 2) := fixed_parts_none'

end ReshareLeak
