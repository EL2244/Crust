import MoulinHelped.Counted.Proof.Programs.AlgAll
import MoulinHelped.Counted.Proof.Programs.AlgDot
import MoulinHelped.Counted.Proof.Programs.AlgField
import MoulinHelped.Counted.Proof.Programs.AlgMaj
import MoulinHelped.Counted.Proof.Programs.AlgQuad
import MoulinHelped.Counted.Proof.Programs.AlgShort
import MoulinHelped.Counted.Proof.Programs.AlgTab
import MoulinHelped.Counted.Proof.Programs.AlgThrough
import MoulinHelped.Counted.Proof.Programs.AlgTwin
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.AlgWide
import MoulinHelped.Counted.Proof.Programs.Base
import MoulinHelped.Counted.Proof.Programs.BoxBase
import MoulinHelped.Counted.Proof.Programs.BoxHash
import MoulinHelped.Counted.Proof.Programs.BoxLeast
import MoulinHelped.Counted.Proof.Programs.BoxPoly
import MoulinHelped.Counted.Proof.Programs.GameBill
import MoulinHelped.Counted.Proof.Programs.GameGate
import MoulinHelped.Counted.Proof.Programs.Plan
import MoulinHelped.Counted.Proof.Programs.Port
import MoulinHelped.Counted.Proof.Programs.ProgDot
import MoulinHelped.Counted.Proof.Programs.Rep
import MoulinHelped.Counted.Proof.Programs.SeatCode
import MoulinHelped.Counted.Proof.Programs.SimAdmit
import MoulinHelped.Counted.Proof.Programs.SimDith
import MoulinHelped.Counted.Proof.Programs.SimDraw
import MoulinHelped.Counted.Proof.Programs.SimMeets
import MoulinHelped.Counted.Proof.Programs.SimSparse
import MoulinHelped.Counted.Proof.Programs.SimTab
import MoulinHelped.Adaptive.Counted.Calls
/-! # Names of the static programs that read no type of the game -/
namespace MoulinHelped.Adaptive
/-- No party counts as corrupt. -/
@[reducible] def Bad.none : Bad := ⟨fun _ => False⟩
namespace Code
export Cost (Held Sized Has walk)
export Common (Alike)
export Cost.Val (pair num)
export MoulinMajority.Check (Sums)
export MoulinHelped.Counted.Programs (macs_le combo_at combo_made macs macs_cast ev_dotT macSums many_has dotCodeT combo mac_made reduce_made invQ_made invT_made
  val_sub' ev_halves ev_addMod negT_made oneQ addT_made natT_made mulQ_made invP_made mulT_made intT_made subT_made oneP addP_made
  val_add' inv_pow_card val_neg' mulP_made eq4 vals8_mul' vals4_mul' four add8 eight ev_eight map4 add4 smul8 eq8 mul8 mul4 sub8
  vals4_map smul4 ev_four sub4 Into.out short.le Short exact_vals ev_pass ev_short exact_made ev_upto ev_vals Short.out ev_into
  long_le pass ev_exact longer exact_inj Into ev_canon short_canon Index short read_cell ev_iter Yes Le.out canon_inj laid Yes.out
  call2 ev_table Bits ev_lower ev_at get_laid size_canon size_laid laid_succ onFin ev_lower_fits laid_congr call1 bits_of Le lower
  canon_eq Bits.out fill evTableFits ev_table_fits ev_fill size_laid' ev_loop ev_fin_fits Lists.length weight_made Lists.mem
  curveCode ev_curve Lists.sum apart_made node ev_weight weightOn Lists.nodup apart weighted Lists.prod weight_eq Lists apart_eq
  evProdList powT Lists.sort Lists.set Adds.sub size_fq Muls.one twin_code powRound size_fp evSumRange Adds Adds.zero ev_twin evPow
  evSumList powStep_iter size_twin Adds.add ev_fp evSumFin Muls powStep Muls.mul ev_sum ev_prod ev_fq Muls.sub nthC cut_zero
  Ends.out pickC ofPC counts ev_cutBy counts_of cellsT ev_pair Ends eqC catC Most cutC smulC addC subC cutCode ev_cells evCut ofQC
  skipC negC Most.out ev_eq step8 powers8 narrow_made fitSum_made wideSkip_made step4 widen_made eqB addB powers4 broad vecP cnt fp
  long stream Gauss.wide Gauss.near Gauss Gauss.excess pairs Gauss.full Gauss.slack twin canon drawn fq fits vals matrix exact
  Coefs.b₃ Coefs.b₆ Coefs.b₁ Coefs.on_le Coefs Bill.le Bill.ge Coefs.b₄ Coefs.on_add Coefs.on_scale Coefs.scale Coefs.b₂ billed
  Coefs.b₅ Coefs.Under Coefs.add Coefs.on Coefs.top Coefs.a Bill gateShown_made gateCut_made gateNums gateTest_made gateHolds_made
  gate_nums Price.at split headOf Price Prices4.ora marked Prices4.at OraPiece.a atop Prices4.«show» OraPiece.tie Price.sec marks
  OraPiece.h outOf Price.a Price.«show» written nothing Price.move Prices4.sec OraPiece twoShort side funPort Prices4.vault
  Prices4.move OraPiece.law Price.b heads Prices4 Sim.marks oraRoute hAt headReply Block askPort claimed oraPort OraPiece.Ans asking
  whole Price.ora Fees.ora big useValue port oraCall oraReply stepValue stepCall Fees.sec output Fees.move Fees.«show» funReply
  boxPort Fees parts useCall Answer.picks diths row Answer.mat rows chal Answer.wts Answer vecQ IsTry.out Answer.none thinRow thin
  sides gated auxOf answer IsTry ownAt pick tuple nonce Answer.mu bytes_ne size_split size_tuple size_num many_size placeCode evEnd
  place evTag range_size size_le_of_lt lt_of_size list_size Solid Solid.out run_place)
namespace Box
export MoulinHelped.Counted.Programs.Box (refitCode rowField hashPort refitBy asksHash rowCode evCap1 evSc1 evWhi evNear via_hash evCap0 evLift1 subFits subFq subFits'
  evRow fits_le evPickC evSc2 refit evLift2 evWlo via_verify via_digest loaded_made hashed evPicked exHash forges_made exForges
  recompute_eq le_short loadVec three recomputed_made exVerify verify_made via_forges via_steer wds steer_made steered_made
  signature exDigest recompute_made steered via_recompute exSteer digest_made loadSig_made signing exRecompute exDigest' szs shifts
  sorted evMoved least_made bucket_made evBucket sorted_val sorted_before pointsAt_made pointsAt firsts_made place_sorted Before
  evLeast place moved_made evPointsAt score_made evScore sorted_perm pick_made finds_made first_made evFilter evPick evSides
  filter_made evTake times_made conj_made evTimes picked_made conj_eq evConj evFinds evFirst)
end Box
namespace Early
export MoulinHelped.Counted.Programs.Early (castP_made sum_le ev_dot mulN_made dotCode)
end Early
namespace Simulator
export MoulinHelped.Counted.Programs.Simulator (admitted_made cellOf_made diths_proved chained ev_twin Ex.next tagsCode ev_tags size_chains wide_proved thinChains cast_made cell
  normal_made ev_casts upTill.vals dither_proved slight many_heavy Chained gas_made levelDraw_made engine_draw_eq heavy size_level
  alike_chain columnCode sofar_sized join_made engine_made chain_made ex_column sofar levels ex_halves levels_made levelDraw chain
  halvesCode leaves_any sim_meets ex_meets leaves_then sparseCode ex_sparse ex_fold ex_skip putCode ev_put atList alike_sparse
  mute_sparse unif_update tabCode Ev.tabulate upTill upTill.nat ev_cell ev_refit upTill.fin refitCode)
end Simulator
namespace Late
end Late
namespace Replay
end Replay
namespace Engine
end Engine
namespace PkDeal
end PkDeal
namespace Game
end Game
namespace Safe
end Safe
end Code
end MoulinHelped.Adaptive
