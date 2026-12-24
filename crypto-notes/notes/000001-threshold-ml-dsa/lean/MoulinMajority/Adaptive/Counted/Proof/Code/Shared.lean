import MoulinMajority.Counted.Proof.Programs.AlgBig
import MoulinMajority.Counted.Proof.Programs.AlgDot
import MoulinMajority.Counted.Proof.Programs.AlgField
import MoulinMajority.Counted.Proof.Programs.AlgQuad
import MoulinMajority.Counted.Proof.Programs.AlgShort
import MoulinMajority.Counted.Proof.Programs.AlgTab
import MoulinMajority.Counted.Proof.Programs.AlgThrough
import MoulinMajority.Counted.Proof.Programs.AlgTwin
import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Counted.Proof.Programs.AlgWide
import MoulinMajority.Counted.Proof.Programs.Base
import MoulinMajority.Counted.Proof.Programs.BoxBase
import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.BoxLeast
import MoulinMajority.Counted.Proof.Programs.BoxPoly
import MoulinMajority.Counted.Proof.Programs.GameBill
import MoulinMajority.Counted.Proof.Programs.Plan
import MoulinMajority.Counted.Proof.Programs.Port
import MoulinMajority.Counted.Proof.Programs.ProgDot
import MoulinMajority.Counted.Proof.Programs.Rep
import MoulinMajority.Counted.Proof.Programs.SeatCode
import MoulinMajority.Counted.Proof.Programs.SimAdmit
import MoulinMajority.Counted.Proof.Programs.SimDith
import MoulinMajority.Counted.Proof.Programs.SimDraw
import MoulinMajority.Counted.Proof.Programs.SimSparse
import MoulinMajority.Counted.Proof.Programs.SimTab
import MoulinMajority.Adaptive.Counted.Calls
/-! # Names of the static programs that read no type of the game -/
namespace MoulinMajority.Adaptive
/-- No party counts as corrupt. -/
@[reducible] def Bad.none : Bad := ⟨fun _ => False⟩
namespace Code
export Cost (Held Sized Has walk)
export Common (Alike)
export Cost.Val (pair num)
export MoulinMajority.Check (Sums)
export MoulinMajority.Counted.Programs (BigPowers4 addKP BigNarrow_made broader BigFitSum_made bigP BigStep8 bigq mulKP mulKq ev_bigq valsP_mul' BigStep4 valsq_mul'
  smulKP smulKq BigWideSkip_made addKq BigWiden_made BigPowers8 BigAddB ev_bigP macs_cast ev_dotT many_has combo mac_made macSums
  dotCodeT combo_at macs_le reduce_made combo_made macs natT_made intT_made mulT_made subT_made val_add' val_neg' inv_pow_card
  addP_made invQ_made invT_made mulP_made oneQ addT_made ev_halves val_sub' mulQ_made invP_made ev_addMod negT_made oneP smul8 add4
  mul8 ev_four smul4 vals4_map four sub4 eight vals4_mul' eq4 vals8_mul' add8 ev_eight map4 mul4 Into ev_into long_le Into.out pass
  longer short read_cell ev_canon Short.out short_canon Index ev_short Short exact_made ev_upto exact_vals ev_pass ev_vals ev_exact
  short.le exact_inj Yes.out Le lower laid_succ onFin ev_lower_fits Le.out canon_eq call1 ev_table_fits ev_loop canon_inj
  evTableFits fill call2 laid size_laid' ev_fill ev_at Bits ev_lower ev_fin_fits Yes ev_iter ev_table get_laid size_canon size_laid
  laid_congr Bits.out bits_of ev_weight apart weighted apart_eq Lists.sort weight_eq Lists Lists.set weight_made ev_curve curveCode
  evProdList powT Lists.prod Lists.length Lists.sum weightOn Lists.nodup apart_made node Lists.mem powStep_iter Adds.sub evSumRange
  ev_fp evSumFin Adds ev_twin evPow powStep ev_prod ev_sum size_twin Adds.zero Muls Muls.one ev_fq size_fq twin_code powRound
  size_fp Muls.mul Adds.add Muls.sub evSumList catC Ends.out Most cutC ev_cells evCut ofQC smulC negC addC cutCode subC cut_zero
  pickC counts ev_cutBy ofPC skipC ev_eq nthC cellsT ev_pair eqC Ends Most.out counts_of fitSum_made wideSkip_made powers4
  widen_made addB step8 powers8 broad narrow_made step4 canon fq vals matrix Gauss.excess drawn fits Gauss.wide Gauss.near exact
  stream vecP cnt fp Gauss long pairs Gauss.full Gauss.slack twin Coefs.scale Coefs.b₁ Bill.le Bill.ge Coefs.b₆ Coefs.b₄ Coefs.b₂
  Bill billed Coefs.on_le Coefs.b₅ Coefs.Under Coefs.add Coefs.on Coefs Coefs.b₃ Coefs.on_scale Coefs.on_add Coefs.a Coefs.top
  oraRoute Prices4.at OraPiece.a funPort Price.at OraPiece.h Block askPort heads oraPort Price.«show» Price.move Sim.marks whole
  Prices4.«show» hAt Price.sec headReply OraPiece.tie split headOf Price.a claimed asking atop Prices4.move OraPiece.law Price.b
  Price OraPiece.Ans Prices4.ora written nothing Prices4.sec marked side OraPiece Price.ora marks outOf Prices4 output Fees useCall
  boxPort funReply big parts port Fees.ora useValue Fees.move Fees.«show» stepCall oraCall oraReply Fees.sec stepValue Answer.mat
  pick answer IsTry Answer.mu Answer.picks sides nonce Answer.none tuple Answer.wts diths IsTry.out row rows thinRow chal Answer
  thin vecQ size_le_of_lt place range_size Solid lt_of_size list_size bytes_ne Solid.out size_split run_place size_tuple placeCode
  evEnd size_num evTag many_size)
namespace Box
export MoulinMajority.Counted.Programs.Box (subFits' evRow refit evCap0 fits_le refitCode rowField evSc1 evWhi evNear subFits evLift2 rowCode evLift1 evPickC hashPort refitBy
  asksHash via_hash subFq evWlo evCap1 evSc2 via_steer via_recompute exSteer three signature exDigest signing loadVec wds steer_made
  evPicked hashed recomputed_made exVerify verify_made exDigest' exRecompute digest_made exForges exHash forges_made recompute_eq
  le_short via_forges recompute_made steered szs loaded_made via_digest via_verify steered_made loadSig_made evScore sorted_val
  moved_made shifts evBucket place_sorted sorted_perm sorted evMoved least_made sorted_before evPointsAt Before evLeast place
  bucket_made firsts_made pointsAt pointsAt_made score_made evFilter first_made evPick times_made pick_made evTake conj_eq evConj
  picked_made conj_made evFinds evFirst evTimes finds_made evSides filter_made)
end Box
namespace Early
export MoulinMajority.Counted.Programs.Early (dotCode castP_made mulN_made sum_le ev_dot)
end Early
namespace Simulator
export MoulinMajority.Counted.Programs.Simulator (cellOf_made admitted_made dither_proved ev_twin upTill.vals chained size_chains tagsCode ev_tags normal_made ev_casts Ex.next
  thinChains cast_made cell wide_proved diths_proved levelDraw_made engine_draw_eq heavy chain halvesCode many_heavy slight Chained
  alike_chain size_level sofar_sized engine_made columnCode join_made ex_halves levels_made levelDraw chain_made ex_column levels
  sofar gas_made sparseCode ev_put atList ex_fold ex_skip putCode mute_sparse alike_sparse unif_update ex_sparse upTill.fin tabCode
  ev_cell upTill ev_refit Ev.tabulate upTill.nat refitCode)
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
end MoulinMajority.Adaptive
