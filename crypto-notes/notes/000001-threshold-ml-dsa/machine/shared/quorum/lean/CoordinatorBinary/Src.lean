import Small.TopDef
import CoordinatorProg.PhaseEntry
/-! The procedures of the program, by the keys of their names. -/
namespace Small
open Threshold Threshold.Processor
open Lang

def phaseCoordEntries : List Proc := JCode.phaseEntries.map JCode.phaseEntry
def srcPhaseCoord : Source where
  E := List.zip [
  125754217096558, 125754300001125, 125754199603316, 125754014788716, 32193027969739117, 114759100818798, 114759183723365,
  114759083325556, 114758898510956] phaseCoordEntries
  L := [
  (448276820843, JCode.h_ask), (114759168189808, JCode.h_step), (29378278254276212, JCode.h_count),
  (1962231994241357473124, JCode.j_printed), (116958307906159, JCode.j_zero), (7664955494677181555, JCode.j_digits),
  (116958072763493, JCode.j_late), (116958207242861, JCode.j_term), (1962232560511218709352, JCode.j_runhash),
  (116958241775975, JCode.j_vtag), (29941309576607077, JCode.j_value), (114759184840037, JCode.h_true), (114759166945636, JCode.h_said),
  (114759066281061, JCode.h_made), (456867670897, JCode.j_okq), (456867670896, JCode.j_okp), (456867670902, JCode.j_okv),
  (7664956568436172132, JCode.j_echoed), (29941228156053869, JCode.j_claim), (29378278202632557, JCode.h_claim),
  (116958241056119, JCode.j_view), (32193083804574052, JCode.r_plead), (32193100867857779, JCode.r_terms), (456867935283, JCode.j_st3),
  (116958139868011, JCode.j_pack), (491227866467, JCode.r_vec), (8241415173339705198, JCode.r_common), (125754048473199, JCode.r_echo),
  (32193096690136179, JCode.r_slots), (125754032087404, JCode.r_dial), (8241431623114912372, JCode.r_report),
  (32193028021382772, JCode.r_count), (491226690917, JCode.r_due), (32193096823433061, JCode.r_stage),
  (32193079409010034, JCode.r_offer), (125754266971751, JCode.r_ring), (32193027785911411, JCode.r_calls),
  (32193113685062771, JCode.r_waits), (32193062213608804, JCode.r_keyed), (125754182562411, JCode.r_mark),
  (125754048340840, JCode.r_each), (125753998009195, JCode.r_back), (125754350335589, JCode.r_wave), (7760238, Code.vin),
  (508524916589, Code.vfrom), (448445445235, Code.hints), (1987278178, Code.vsub), (1668117868, Code.cmul), (1650549611, Code.back),
  (129117192282987, Code.unpack), (495672977012, Code.shift), (7022083123464793189, Code.assemble), (422541290612, Code.ballt),
  (7664966455618858871, JCode.j_narrow), (8241428328707482996, JCode.r_offset), (491226493805, JCode.r_asm), (1918855534, JCode.r_in),
  (32193126787542373, JCode.r_zname), (32193126855571315, JCode.r_zrows), (8241419511373784434, JCode.r_gather),
  (32193101136293491, JCode.r_turns), (32193079576718963, JCode.r_opens), (456867471719, JCode.j_lag), (1918853492, JCode.r_at),
  (116958240531556, JCode.j_vadd), (116957889720441, JCode.j_axpy), (32193083855171188, JCode.r_point), (125754014789220, JCode.r_cand),
  (1918855023, JCode.r_go), (32193045100651891, JCode.r_gives), (8241429466923824243, JCode.r_points), (491227606903, JCode.r_row),
  (32193066508379500, JCode.r_level), (116958208420206, JCode.j_twin), (116958089540709, JCode.j_mate),
  (29941297027314545, JCode.j_sumsq), (116957889524847, JCode.j_auto), (7664957693785040242, JCode.j_filter),
  (121364810985335, Code.narrow), (1869505907, Code.ones), (123610792682867, Code.places), (1650551916, Code.ball),
  (502330523312404969710452, JCode.j_distinct), (1885430635, Code.pack), (116958006175592, JCode.j_high),
  (29941266693321588, JCode.j_least), (1952805485, Code.term), (1751215206, Code.half), (7664971961716598131, JCode.j_scores),
  (32193027786040435, JCode.r_cands), (125754232891762, JCode.r_pair), (1986094180, Code.vadd), (1634889591, Code.arow),
  (7238772, Code.ntt), (1853125747, Code.ntts), (1634563436, Code.amul), (1633837426, Code.abar), (456867472497, JCode.j_ldq),
  (1962232827671037109604, JCode.j_shifted), (125754284207988, JCode.r_spot), (1919168820, Code.rd14), (1937072753, Code.subq),
  (1633969265, Code.addq), (1768846452, Code.intt), (508474388601, Code.vcopy), (111568023285348, Code.extend),
  (31356312623608947, Code.offsets), (125779902887028, Code.rejntt), (28561396714071105, Code.expandA), (125754233414507, JCode.r_pick),
  (456866751588, JCode.j_add), (456866951028, JCode.j_dot), (116957922684258, JCode.j_comb), (491226492012, JCode.r_all),
  (125754149266800, JCode.r_keep), (116957922685049, JCode.j_copy), (125754284467568, JCode.r_step), (1918859106, JCode.r_wb),
  (116958173684849, JCode.j_redq), (456867865956, JCode.j_red), (116957939463217, JCode.j_dot1), (456867542380, JCode.j_mul),
  (116958107626867, JCode.j_nums), (456867737463, JCode.j_pow), (456867278454, JCode.j_inv), (116957905514102, JCode.j_binv),
  (1668511074, Code.csub), (1919247473, Code.redq), (1836412017, Code.mulq), (116958090456692, JCode.j_mont),
  (456867935586, JCode.j_sub), (116957922948450, JCode.j_csub), (116958191445360, JCode.j_step), (116958173684835, JCode.j_redc),
  (29941271156913264, JCode.j_montp), (1784640880, JCode.j_up), (116957938806387, JCode.j_dens), (125754183086963, JCode.r_miss),
  (125754283746932, JCode.r_sift), (491226947955, JCode.r_has), (32193036594471284, JCode.r_entat), (125754283752037, JCode.r_size),
  (32193096740271717, JCode.r_solve), (125754166309748, JCode.r_list), (125754233152876, JCode.r_peel),
  (32193100917599851, JCode.r_think), (456867932536, JCode.j_six), (116958190663028, JCode.j_shut), (1784638564, JCode.j_ld),
  (2109802284379376283252, JCode.r_content), (8241425068776449380, JCode.r_locked), (2109802276643855361380, JCode.r_checked),
  (8241429406945665396, JCode.r_partat), (8241425068776448372, JCode.r_lockat), (116958073024112, JCode.j_lenp),
  (125754232894068, JCode.r_part), (32193100917600868, JCode.r_third), (8241432722408435300, JCode.r_second),
  (456867935288, JCode.j_st8), (1784640372, JCode.j_st), (7664974208000156523, JCode.j_unpack), (29941224080434547, JCode.j_bytes),
  (1962233397248040070007, JCode.j_unpackw), (491227343212, JCode.r_nil), (8241434960237388651, JCode.r_unlock),
  (1935764837, Code.same), (8241415173490176627, JCode.r_covers), (125754350855269, JCode.r_wide),
  (8241426108410193252, JCode.r_marked), (540110681561771100890468, JCode.r_unsealed), (116958090458725, JCode.j_move),
  (8241412970122798450, JCode.r_answer), (125754283945844, JCode.r_slot), (456866818420, JCode.j_bit), (422960263791, Code.bzero),
  (125754284535157, JCode.r_sumu), (422575042681, Code.bcopy), (125754098934116, JCode.r_head), (119225631127092, Code.load64),
  (456867472435, JCode.j_ld3), (29941309576604004, JCode.j_valid), (119225631126322, Code.load32), (491226818932, JCode.r_fit),
  (116957922681957, JCode.j_code), (32193096622108773, JCode.r_shape), (32193096622368116, JCode.r_sheet)]
  H := [
  (545219998435105577201253, Kp.store_lane), (139557429845794664504189284, Kp.sponge_read),
  (2341385144927743778329071561570917, Kp.sponge_squeeze), (7738700813193404262, Kp.keccak_f),
  (545146210335135408615282, Kp.sponge_xor), (9146035722373999114242269082210, Kp.sponge_absorb),
  (35726702040523434117619085940, Kp.sponge_start), (120228653768577673791430452, hasher .cshake 4),
  (120228653768577673791430453, hasher .cshake 5), (120228653768577673791430450, hasher .cshake 2),
  (120228653768577673791430455, hasher .cshake 7), (544997626729385495519026, hasher .shake256 2),
  (544997626729385495519025, hasher .shake256 1), (544997626729381150351154, hasher .shake128 2),
  (120228653768577673791430454, hasher .cshake 6), (120228653768577673791430451, hasher .cshake 3)]

end Small
