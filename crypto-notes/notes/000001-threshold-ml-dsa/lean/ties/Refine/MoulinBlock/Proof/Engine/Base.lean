import Refine.MoulinBlock.Statement.Engine
import Block.Engine.Proof.FactsMaps
import Refine.MoulinUnaided.Proof.Engine.Back
import Refine.MoulinUnaided.Proof.Engine.Bridge
import Refine.MoulinUnaided.Proof.Engine.Chains
import Refine.MoulinUnaided.Proof.Engine.Challenge
import Refine.MoulinUnaided.Proof.Engine.Draws
import Refine.MoulinUnaided.Proof.Engine.Expand
import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinUnaided.Proof.Engine.Interval
import Refine.MoulinUnaided.Proof.Engine.Lane
import Refine.MoulinUnaided.Proof.Engine.LinkMath
import Refine.MoulinUnaided.Proof.Engine.Reply
import Refine.MoulinUnaided.Proof.Engine.Sample
import Refine.MoulinUnaided.Proof.Engine.Sums
import Refine.MoulinUnaided.Proof.Engine.Toss
/-! # Names that the proofs on the engine of a block take from those on shorter sessions -/
namespace Refine.MoulinBlock.Facts
export Moulin.Engine (cell_uncell cong_iff co_cen co_pos_eq cong_cen cong_pos cen_congr cen_eq_zero_iff cen_self rnd_spec
  two_mul_size_le rounded_add size_strand_le co_Z_pow_mul_of co_strand In_iff In_strand In_poly strand_sum strand_smul In_all
  In_zero co_eq_zero ext_co co_zero co_sub co_smul co_sum co_poly co_onCo poly_congr size_le_iff natAbs_le_size size_eq_zero
  size_add_le size_sub_le nth_add Relation.stride Part.stride)
end Refine.MoulinBlock.Facts
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (pos_back shifted_back Short Holds Stride Stride.dvd Stride.split value_eq mod_eq coefs_one
  Holds.congr holds_one joined_spec residueBytes_congr Nominal FactorOf coefs_le factor_of room holds_times holds_read
  small_le chain_le sum_eq Written.start Written.set Written.all ChIs turns challenge_times times_residues_spec
  challenge_new kept_lt prime_zero draw_next Drawn.next uniform_spec residues_spec Stride.pos within_refl Residues.eq
  coefs_eq Holds.eq Short.eq in_any Holds.one coefs_small holds_add holds_sub holds_integers holds_of gapped_spec factor_one
  times_one zeros_spec put_spec put_spec' low_spec outside_spec interval_spec Lane.step lane Lane.done Lane.congr
  slice_length Link.turns Link.turns_at Link.turns_modEq Link.turns_le Link.inner_modEq Link.inner_le Link.h128 Link.in_lift
  Link.inner_lift senders_spec forms_spec entry_fits write_long_spec read_long_spec narrow_spec wide_chain residues_of_spec
  keyed small_spec coefs elem past after kept rest inTurn apart stream small chain interval secretsOf crsElem bit modOf
  linkWeights challengeOf forms field bt res single shifted lines residuesIn sumsIn slotted padOf coinOf Serves KeyOf stepOf
  Expanded)
export Refine.MoulinUnaided.Ring (Ints Words first n_val of_wide_spec)
end Refine.MoulinBlock.Engine
