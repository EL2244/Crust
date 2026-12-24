import CoordinatorProg.PhaseEntry
import MoulinProg.SKit
/-! Search trees of the procedures and tables of the coordinator by name, and their costs. -/
namespace Threshold.CoordinatorProg
open Threshold.Lang Threshold.Lang.Kit
def plainT : Tr Proc :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 7238772 Threshold.Code.ntt
  .nil) 7760238 Threshold.Code.vin
  (.node .nil 1633837426 Threshold.Code.abar
  .nil)) 1633969265 Threshold.Code.addq
  (.node (.node .nil 1634563436 Threshold.Code.amul
  .nil) 1634889591 Threshold.Code.arow
  .nil)) 1650549611 Threshold.Code.back
  (.node (.node (.node .nil 1650551916 Threshold.Code.ball
  .nil) 1668117868 Threshold.Code.cmul
  .nil) 1668511074 Threshold.Code.csub
  (.node (.node .nil 1751215206 Threshold.Code.half
  .nil) 1768846452 Threshold.Code.intt
  .nil))) 1784638564 Threshold.JCode.j_ld
  (.node (.node (.node (.node .nil 1784640372 Threshold.JCode.j_st
  .nil) 1784640880 Threshold.JCode.j_up
  .nil) 1836412017 Threshold.Code.mulq
  (.node (.node .nil 1853125747 Threshold.Code.ntts
  .nil) 1869505907 Threshold.Code.ones
  .nil)) 1885430635 Threshold.Code.pack
  (.node (.node (.node .nil 1918853492 Threshold.JCode.r_at
  .nil) 1918855023 Threshold.JCode.r_go
  .nil) 1918855534 Threshold.JCode.r_in
  (.node (.node .nil 1918859106 Threshold.JCode.r_wb
  .nil) 1919168820 Threshold.Code.rd14
  .nil)))) 1919247473 Threshold.Code.redq
  (.node (.node (.node (.node (.node .nil 1935764837 Threshold.Code.same
  .nil) 1937072753 Threshold.Code.subq
  .nil) 1952805485 Threshold.Code.term
  (.node (.node .nil 1986094180 Threshold.Code.vadd
  .nil) 1987278178 Threshold.Code.vsub
  .nil)) 422541290612 Threshold.Code.ballt
  (.node (.node (.node .nil 422575042681 Threshold.Code.bcopy
  .nil) 422960263791 Threshold.Code.bzero
  .nil) 448276820843 Threshold.JCode.h_ask
  (.node (.node .nil 448445445235 Threshold.Code.hints
  .nil) 456866751588 Threshold.JCode.j_add
  .nil))) 456866818420 Threshold.JCode.j_bit
  (.node (.node (.node (.node .nil 456866951028 Threshold.JCode.j_dot
  .nil) 456867278454 Threshold.JCode.j_inv
  .nil) 456867471719 Threshold.JCode.j_lag
  (.node (.node .nil 456867472435 Threshold.JCode.j_ld3
  .nil) 456867472497 Threshold.JCode.j_ldq
  .nil)) 456867542380 Threshold.JCode.j_mul
  (.node (.node (.node .nil 456867670896 Threshold.JCode.j_okp
  .nil) 456867670897 Threshold.JCode.j_okq
  .nil) 456867670902 Threshold.JCode.j_okv
  (.node (.node .nil 456867737463 Threshold.JCode.j_pow
  .nil) 456867865956 Threshold.JCode.j_red
  .nil))))) 456867932536 Threshold.JCode.j_six
  (.node (.node (.node (.node (.node (.node .nil 456867935283 Threshold.JCode.j_st3
  .nil) 456867935288 Threshold.JCode.j_st8
  .nil) 456867935586 Threshold.JCode.j_sub
  (.node (.node .nil 491226492012 Threshold.JCode.r_all
  .nil) 491226493805 Threshold.JCode.r_asm
  .nil)) 491226690917 Threshold.JCode.r_due
  (.node (.node (.node .nil 491226818932 Threshold.JCode.r_fit
  .nil) 491226947955 Threshold.JCode.r_has
  .nil) 491227343212 Threshold.JCode.r_nil
  (.node (.node .nil 491227606903 Threshold.JCode.r_row
  .nil) 491227866467 Threshold.JCode.r_vec
  .nil))) 495672977012 Threshold.Code.shift
  (.node (.node (.node (.node .nil 508474388601 Threshold.Code.vcopy
  .nil) 508524916589 Threshold.Code.vfrom
  .nil) 111568023285348 Threshold.Code.extend
  (.node (.node .nil 114759066281061 Threshold.JCode.h_made
  .nil) 114759166945636 Threshold.JCode.h_said
  .nil)) 114759168189808 Threshold.JCode.h_step
  (.node (.node (.node .nil 114759184840037 Threshold.JCode.h_true
  .nil) 116957889524847 Threshold.JCode.j_auto
  .nil) 116957889720441 Threshold.JCode.j_axpy
  (.node (.node .nil 116957905514102 Threshold.JCode.j_binv
  .nil) 116957922681957 Threshold.JCode.j_code
  .nil)))) 116957922684258 Threshold.JCode.j_comb
  (.node (.node (.node (.node (.node .nil 116957922685049 Threshold.JCode.j_copy
  .nil) 116957922948450 Threshold.JCode.j_csub
  .nil) 116957938806387 Threshold.JCode.j_dens
  (.node (.node .nil 116957939463217 Threshold.JCode.j_dot1
  .nil) 116958006175592 Threshold.JCode.j_high
  .nil)) 116958072763493 Threshold.JCode.j_late
  (.node (.node (.node .nil 116958073024112 Threshold.JCode.j_lenp
  .nil) 116958089540709 Threshold.JCode.j_mate
  .nil) 116958090456692 Threshold.JCode.j_mont
  (.node (.node .nil 116958090458725 Threshold.JCode.j_move
  .nil) 116958107626867 Threshold.JCode.j_nums
  .nil))) 116958139868011 Threshold.JCode.j_pack
  (.node (.node (.node (.node .nil 116958173684835 Threshold.JCode.j_redc
  .nil) 116958173684849 Threshold.JCode.j_redq
  .nil) 116958190663028 Threshold.JCode.j_shut
  (.node (.node .nil 116958191445360 Threshold.JCode.j_step
  .nil) 116958207242861 Threshold.JCode.j_term
  .nil)) 116958208420206 Threshold.JCode.j_twin
  (.node (.node (.node .nil 116958240531556 Threshold.JCode.j_vadd
  .nil) 116958241056119 Threshold.JCode.j_view
  .nil) 116958241775975 Threshold.JCode.j_vtag
  (.node (.node .nil 116958307906159 Threshold.JCode.j_zero
  .nil) 119225631126322 Threshold.Code.load32
  .nil)))))) 119225631127092 Threshold.Code.load64
  (.node (.node (.node (.node (.node (.node (.node .nil 121364810985335 Threshold.Code.narrow
  .nil) 123610792682867 Threshold.Code.places
  (.node .nil 125753998009195 Threshold.JCode.r_back
  .nil)) 125754014789220 Threshold.JCode.r_cand
  (.node (.node .nil 125754032087404 Threshold.JCode.r_dial
  .nil) 125754048340840 Threshold.JCode.r_each
  .nil)) 125754048473199 Threshold.JCode.r_echo
  (.node (.node (.node .nil 125754098934116 Threshold.JCode.r_head
  .nil) 125754149266800 Threshold.JCode.r_keep
  .nil) 125754166309748 Threshold.JCode.r_list
  (.node (.node .nil 125754182562411 Threshold.JCode.r_mark
  .nil) 125754183086963 Threshold.JCode.r_miss
  .nil))) 125754232891762 Threshold.JCode.r_pair
  (.node (.node (.node (.node .nil 125754232894068 Threshold.JCode.r_part
  .nil) 125754233152876 Threshold.JCode.r_peel
  .nil) 125754233414507 Threshold.JCode.r_pick
  (.node (.node .nil 125754266971751 Threshold.JCode.r_ring
  .nil) 125754283746932 Threshold.JCode.r_sift
  .nil)) 125754283752037 Threshold.JCode.r_size
  (.node (.node (.node .nil 125754283945844 Threshold.JCode.r_slot
  .nil) 125754284207988 Threshold.JCode.r_spot
  .nil) 125754284467568 Threshold.JCode.r_step
  (.node (.node .nil 125754284535157 Threshold.JCode.r_sumu
  .nil) 125754350335589 Threshold.JCode.r_wave
  .nil)))) 125754350855269 Threshold.JCode.r_wide
  (.node (.node (.node (.node (.node .nil 125779902887028 Threshold.Code.rejntt
  .nil) 129117192282987 Threshold.Code.unpack
  .nil) 28561396714071105 Threshold.Code.expandA
  (.node (.node .nil 29378278202632557 Threshold.JCode.h_claim
  .nil) 29378278254276212 Threshold.JCode.h_count
  .nil)) 29941224080434547 Threshold.JCode.j_bytes
  (.node (.node (.node .nil 29941228156053869 Threshold.JCode.j_claim
  .nil) 29941266693321588 Threshold.JCode.j_least
  .nil) 29941271156913264 Threshold.JCode.j_montp
  (.node (.node .nil 29941297027314545 Threshold.JCode.j_sumsq
  .nil) 29941309576604004 Threshold.JCode.j_valid
  .nil))) 29941309576607077 Threshold.JCode.j_value
  (.node (.node (.node (.node .nil 31356312623608947 Threshold.Code.offsets
  .nil) 32193027785911411 Threshold.JCode.r_calls
  .nil) 32193027786040435 Threshold.JCode.r_cands
  (.node (.node .nil 32193028021382772 Threshold.JCode.r_count
  .nil) 32193036594471284 Threshold.JCode.r_entat
  .nil)) 32193045100651891 Threshold.JCode.r_gives
  (.node (.node (.node .nil 32193062213608804 Threshold.JCode.r_keyed
  .nil) 32193066508379500 Threshold.JCode.r_level
  .nil) 32193079409010034 Threshold.JCode.r_offer
  (.node (.node .nil 32193079576718963 Threshold.JCode.r_opens
  .nil) 32193083804574052 Threshold.JCode.r_plead
  .nil))))) 32193083855171188 Threshold.JCode.r_point
  (.node (.node (.node (.node (.node (.node .nil 32193096622108773 Threshold.JCode.r_shape
  .nil) 32193096622368116 Threshold.JCode.r_sheet
  .nil) 32193096690136179 Threshold.JCode.r_slots
  (.node (.node .nil 32193096740271717 Threshold.JCode.r_solve
  .nil) 32193096823433061 Threshold.JCode.r_stage
  .nil)) 32193100867857779 Threshold.JCode.r_terms
  (.node (.node (.node .nil 32193100917599851 Threshold.JCode.r_think
  .nil) 32193100917600868 Threshold.JCode.r_third
  .nil) 32193101136293491 Threshold.JCode.r_turns
  (.node (.node .nil 32193113685062771 Threshold.JCode.r_waits
  .nil) 32193126787542373 Threshold.JCode.r_zname
  .nil))) 32193126855571315 Threshold.JCode.r_zrows
  (.node (.node (.node (.node .nil 7022083123464793189 Threshold.Code.assemble
  .nil) 7664955494677181555 Threshold.JCode.j_digits
  .nil) 7664956568436172132 Threshold.JCode.j_echoed
  (.node (.node .nil 7664957693785040242 Threshold.JCode.j_filter
  .nil) 7664966455618858871 Threshold.JCode.j_narrow
  .nil)) 7664971961716598131 Threshold.JCode.j_scores
  (.node (.node (.node .nil 7664974208000156523 Threshold.JCode.j_unpack
  .nil) 7738700813193404262 Threshold.Lang.Kp.keccak_f
  .nil) 8241412970122798450 Threshold.JCode.r_answer
  (.node (.node .nil 8241415173339705198 Threshold.JCode.r_common
  .nil) 8241415173490176627 Threshold.JCode.r_covers
  .nil)))) 8241419511373784434 Threshold.JCode.r_gather
  (.node (.node (.node (.node (.node .nil 8241425068776448372 Threshold.JCode.r_lockat
  .nil) 8241425068776449380 Threshold.JCode.r_locked
  .nil) 8241426108410193252 Threshold.JCode.r_marked
  (.node (.node .nil 8241428328707482996 Threshold.JCode.r_offset
  .nil) 8241429406945665396 Threshold.JCode.r_partat
  .nil)) 8241429466923824243 Threshold.JCode.r_points
  (.node (.node (.node .nil 8241431623114912372 Threshold.JCode.r_report
  .nil) 8241432722408435300 Threshold.JCode.r_second
  .nil) 8241434960237388651 Threshold.JCode.r_unlock
  (.node (.node .nil 1962231994241357473124 Threshold.JCode.j_printed
  .nil) 1962232560511218709352 Threshold.JCode.j_runhash
  .nil))) 1962232827671037109604 Threshold.JCode.j_shifted
  (.node (.node (.node (.node .nil 1962233397248040070007 Threshold.JCode.j_unpackw
  .nil) 2109802276643855361380 Threshold.JCode.r_checked
  .nil) 2109802284379376283252 Threshold.JCode.r_content
  (.node (.node .nil 502330523312404969710452 Threshold.JCode.j_distinct
  .nil) 540110681561771100890468 Threshold.JCode.r_unsealed
  .nil)) 545146210335135408615282 Threshold.Lang.Kp.sponge_xor
  (.node (.node (.node .nil 545219998435105577201253 Threshold.Lang.Kp.store_lane
  .nil) 139557429845794664504189284 Threshold.Lang.Kp.sponge_read
  .nil) 35726702040523434117619085940 Threshold.Lang.Kp.sponge_start
  (.node (.node .nil 9146035722373999114242269082210 Threshold.Lang.Kp.sponge_absorb
  .nil) 2341385144927743778329071561570917 Threshold.Lang.Kp.sponge_squeeze
  .nil)))))))
def linkT : Tr Proc :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 7238772 Threshold.Code.ntt.link
  .nil) 7760238 Threshold.Code.vin.link
  (.node .nil 1633837426 Threshold.Code.abar.link
  .nil)) 1633969265 Threshold.Code.addq.link
  (.node (.node .nil 1634563436 Threshold.Code.amul.link
  .nil) 1634889591 Threshold.Code.arow.link
  .nil)) 1650549611 Threshold.Code.back.link
  (.node (.node (.node .nil 1650551916 Threshold.Code.ball.link
  .nil) 1668117868 Threshold.Code.cmul.link
  .nil) 1668511074 Threshold.Code.csub.link
  (.node (.node .nil 1751215206 Threshold.Code.half.link
  .nil) 1768846452 Threshold.Code.intt.link
  .nil))) 1784638564 Threshold.JCode.j_ld.link
  (.node (.node (.node (.node .nil 1784640372 Threshold.JCode.j_st.link
  .nil) 1784640880 Threshold.JCode.j_up.link
  (.node .nil 1836412017 Threshold.Code.mulq.link
  .nil)) 1853125747 Threshold.Code.ntts.link
  (.node (.node .nil 1869505907 Threshold.Code.ones.link
  .nil) 1885430635 Threshold.Code.pack.link
  .nil)) 1918853492 Threshold.JCode.r_at.link
  (.node (.node (.node .nil 1918855023 Threshold.JCode.r_go.link
  .nil) 1918855534 Threshold.JCode.r_in.link
  .nil) 1918859106 Threshold.JCode.r_wb.link
  (.node (.node .nil 1919168820 Threshold.Code.rd14.link
  .nil) 1919247473 Threshold.Code.redq.link
  .nil)))) 1935764837 Threshold.Code.same.link
  (.node (.node (.node (.node (.node .nil 1937072753 Threshold.Code.subq.link
  .nil) 1952805485 Threshold.Code.term.link
  (.node .nil 1986094180 Threshold.Code.vadd.link
  .nil)) 1987278178 Threshold.Code.vsub.link
  (.node (.node .nil 422541290612 Threshold.Code.ballt.link
  .nil) 422575042681 Threshold.Code.bcopy.link
  .nil)) 422960263791 Threshold.Code.bzero.link
  (.node (.node (.node .nil 448276820843 Threshold.JCode.h_ask.link
  .nil) 448445445235 Threshold.Code.hints.link
  .nil) 456866751588 Threshold.JCode.j_add.link
  (.node (.node .nil 456866818420 Threshold.JCode.j_bit.link
  .nil) 456866951028 Threshold.JCode.j_dot.link
  .nil))) 456867278454 Threshold.JCode.j_inv.link
  (.node (.node (.node (.node .nil 456867471719 Threshold.JCode.j_lag.link
  .nil) 456867472435 Threshold.JCode.j_ld3.link
  .nil) 456867472497 Threshold.JCode.j_ldq.link
  (.node (.node .nil 456867542380 Threshold.JCode.j_mul.link
  .nil) 456867670896 Threshold.JCode.j_okp.link
  .nil)) 456867670897 Threshold.JCode.j_okq.link
  (.node (.node (.node .nil 456867670902 Threshold.JCode.j_okv.link
  .nil) 456867737463 Threshold.JCode.j_pow.link
  .nil) 456867865956 Threshold.JCode.j_red.link
  (.node (.node .nil 456867932536 Threshold.JCode.j_six.link
  .nil) 456867935283 Threshold.JCode.j_st3.link
  .nil))))) 456867935288 Threshold.JCode.j_st8.link
  (.node (.node (.node (.node (.node (.node .nil 456867935586 Threshold.JCode.j_sub.link
  .nil) 491226492012 Threshold.JCode.r_all.link
  (.node .nil 491226493805 Threshold.JCode.r_asm.link
  .nil)) 491226690917 Threshold.JCode.r_due.link
  (.node (.node .nil 491226818932 Threshold.JCode.r_fit.link
  .nil) 491226947955 Threshold.JCode.r_has.link
  .nil)) 491227343212 Threshold.JCode.r_nil.link
  (.node (.node (.node .nil 491227606903 Threshold.JCode.r_row.link
  .nil) 491227866467 Threshold.JCode.r_vec.link
  .nil) 495672977012 Threshold.Code.shift.link
  (.node (.node .nil 508474388601 Threshold.Code.vcopy.link
  .nil) 508524916589 Threshold.Code.vfrom.link
  .nil))) 111568023285348 Threshold.Code.extend.link
  (.node (.node (.node (.node .nil 114759066281061 Threshold.JCode.h_made.link
  .nil) 114759166945636 Threshold.JCode.h_said.link
  (.node .nil 114759168189808 Threshold.JCode.h_step.link
  .nil)) 114759184840037 Threshold.JCode.h_true.link
  (.node (.node .nil 116957889524847 Threshold.JCode.j_auto.link
  .nil) 116957889720441 Threshold.JCode.j_axpy.link
  .nil)) 116957905514102 Threshold.JCode.j_binv.link
  (.node (.node (.node .nil 116957922681957 Threshold.JCode.j_code.link
  .nil) 116957922684258 Threshold.JCode.j_comb.link
  .nil) 116957922685049 Threshold.JCode.j_copy.link
  (.node (.node .nil 116957922948450 Threshold.JCode.j_csub.link
  .nil) 116957938806387 Threshold.JCode.j_dens.link
  .nil)))) 116957939463217 Threshold.JCode.j_dot1.link
  (.node (.node (.node (.node (.node .nil 116958006175592 Threshold.JCode.j_high.link
  .nil) 116958072763493 Threshold.JCode.j_late.link
  (.node .nil 116958073024112 Threshold.JCode.j_lenp.link
  .nil)) 116958089540709 Threshold.JCode.j_mate.link
  (.node (.node .nil 116958090456692 Threshold.JCode.j_mont.link
  .nil) 116958090458725 Threshold.JCode.j_move.link
  .nil)) 116958107626867 Threshold.JCode.j_nums.link
  (.node (.node (.node .nil 116958139868011 Threshold.JCode.j_pack.link
  .nil) 116958173684835 Threshold.JCode.j_redc.link
  .nil) 116958173684849 Threshold.JCode.j_redq.link
  (.node (.node .nil 116958190663028 Threshold.JCode.j_shut.link
  .nil) 116958191445360 Threshold.JCode.j_step.link
  .nil))) 116958207242861 Threshold.JCode.j_term.link
  (.node (.node (.node (.node .nil 116958208420206 Threshold.JCode.j_twin.link
  .nil) 116958240531556 Threshold.JCode.j_vadd.link
  .nil) 116958241056119 Threshold.JCode.j_view.link
  (.node (.node .nil 116958241775975 Threshold.JCode.j_vtag.link
  .nil) 116958307906159 Threshold.JCode.j_zero.link
  .nil)) 119225631126322 Threshold.Code.load32.link
  (.node (.node (.node .nil 119225631127092 Threshold.Code.load64.link
  .nil) 121364810985335 Threshold.Code.narrow.link
  .nil) 123610792682867 Threshold.Code.places.link
  (.node (.node .nil 125753998009195 Threshold.JCode.r_back.link
  .nil) 125754014789220 Threshold.JCode.r_cand.link
  .nil)))))) 125754032087404 Threshold.JCode.r_dial.link
  (.node (.node (.node (.node (.node (.node (.node .nil 125754048340840 Threshold.JCode.r_each.link
  .nil) 125754048473199 Threshold.JCode.r_echo.link
  (.node .nil 125754098934116 Threshold.JCode.r_head.link
  .nil)) 125754149266800 Threshold.JCode.r_keep.link
  (.node (.node .nil 125754166309748 Threshold.JCode.r_list.link
  .nil) 125754182562411 Threshold.JCode.r_mark.link
  .nil)) 125754183086963 Threshold.JCode.r_miss.link
  (.node (.node (.node .nil 125754232891762 Threshold.JCode.r_pair.link
  .nil) 125754232894068 Threshold.JCode.r_part.link
  .nil) 125754233152876 Threshold.JCode.r_peel.link
  (.node (.node .nil 125754233414507 Threshold.JCode.r_pick.link
  .nil) 125754266971751 Threshold.JCode.r_ring.link
  .nil))) 125754283746932 Threshold.JCode.r_sift.link
  (.node (.node (.node (.node .nil 125754283752037 Threshold.JCode.r_size.link
  .nil) 125754283945844 Threshold.JCode.r_slot.link
  (.node .nil 125754284207988 Threshold.JCode.r_spot.link
  .nil)) 125754284467568 Threshold.JCode.r_step.link
  (.node (.node .nil 125754284535157 Threshold.JCode.r_sumu.link
  .nil) 125754350335589 Threshold.JCode.r_wave.link
  .nil)) 125754350855269 Threshold.JCode.r_wide.link
  (.node (.node (.node .nil 125779902887028 Threshold.Code.rejntt.link
  .nil) 129117192282987 Threshold.Code.unpack.link
  .nil) 28561396714071105 Threshold.Code.expandA.link
  (.node (.node .nil 29378278202632557 Threshold.JCode.h_claim.link
  .nil) 29378278254276212 Threshold.JCode.h_count.link
  .nil)))) 29941224080434547 Threshold.JCode.j_bytes.link
  (.node (.node (.node (.node (.node .nil 29941228156053869 Threshold.JCode.j_claim.link
  .nil) 29941266693321588 Threshold.JCode.j_least.link
  (.node .nil 29941271156913264 Threshold.JCode.j_montp.link
  .nil)) 29941297027314545 Threshold.JCode.j_sumsq.link
  (.node (.node .nil 29941309576604004 Threshold.JCode.j_valid.link
  .nil) 29941309576607077 Threshold.JCode.j_value.link
  .nil)) 31356312623608947 Threshold.Code.offsets.link
  (.node (.node (.node .nil 32193027785911411 Threshold.JCode.r_calls.link
  .nil) 32193027786040435 Threshold.JCode.r_cands.link
  .nil) 32193028021382772 Threshold.JCode.r_count.link
  (.node (.node .nil 32193036594471284 Threshold.JCode.r_entat.link
  .nil) 32193045100651891 Threshold.JCode.r_gives.link
  .nil))) 32193062213608804 Threshold.JCode.r_keyed.link
  (.node (.node (.node (.node .nil 32193066508379500 Threshold.JCode.r_level.link
  .nil) 32193079409010034 Threshold.JCode.r_offer.link
  .nil) 32193079576718963 Threshold.JCode.r_opens.link
  (.node (.node .nil 32193083804574052 Threshold.JCode.r_plead.link
  .nil) 32193083855171188 Threshold.JCode.r_point.link
  .nil)) 32193096622108773 Threshold.JCode.r_shape.link
  (.node (.node (.node .nil 32193096622368116 Threshold.JCode.r_sheet.link
  .nil) 32193096690136179 Threshold.JCode.r_slots.link
  .nil) 32193096740271717 Threshold.JCode.r_solve.link
  (.node (.node .nil 32193096823433061 Threshold.JCode.r_stage.link
  .nil) 32193100867857779 Threshold.JCode.r_terms.link
  .nil))))) 32193100917599851 Threshold.JCode.r_think.link
  (.node (.node (.node (.node (.node (.node .nil 32193100917600868 Threshold.JCode.r_third.link
  .nil) 32193101136293491 Threshold.JCode.r_turns.link
  (.node .nil 32193113685062771 Threshold.JCode.r_waits.link
  .nil)) 32193126787542373 Threshold.JCode.r_zname.link
  (.node (.node .nil 32193126855571315 Threshold.JCode.r_zrows.link
  .nil) 7022083123464793189 Threshold.Code.assemble.link
  .nil)) 7664955494677181555 Threshold.JCode.j_digits.link
  (.node (.node (.node .nil 7664956568436172132 Threshold.JCode.j_echoed.link
  .nil) 7664957693785040242 Threshold.JCode.j_filter.link
  .nil) 7664966455618858871 Threshold.JCode.j_narrow.link
  (.node (.node .nil 7664971961716598131 Threshold.JCode.j_scores.link
  .nil) 7664974208000156523 Threshold.JCode.j_unpack.link
  .nil))) 7738700813193404262 Threshold.Lang.Kp.keccak_f
  (.node (.node (.node (.node .nil 8241412970122798450 Threshold.JCode.r_answer.link
  .nil) 8241415173339705198 Threshold.JCode.r_common.link
  .nil) 8241415173490176627 Threshold.JCode.r_covers.link
  (.node (.node .nil 8241419511373784434 Threshold.JCode.r_gather.link
  .nil) 8241425068776448372 Threshold.JCode.r_lockat.link
  .nil)) 8241425068776449380 Threshold.JCode.r_locked.link
  (.node (.node (.node .nil 8241426108410193252 Threshold.JCode.r_marked.link
  .nil) 8241428328707482996 Threshold.JCode.r_offset.link
  .nil) 8241429406945665396 Threshold.JCode.r_partat.link
  (.node (.node .nil 8241429466923824243 Threshold.JCode.r_points.link
  .nil) 8241431623114912372 Threshold.JCode.r_report.link
  .nil)))) 8241432722408435300 Threshold.JCode.r_second.link
  (.node (.node (.node (.node (.node .nil 8241434960237388651 Threshold.JCode.r_unlock.link
  .nil) 1962231994241357473124 Threshold.JCode.j_printed.link
  (.node .nil 1962232560511218709352 Threshold.JCode.j_runhash.link
  .nil)) 1962232827671037109604 Threshold.JCode.j_shifted.link
  (.node (.node .nil 1962233397248040070007 Threshold.JCode.j_unpackw.link
  .nil) 2109802276643855361380 Threshold.JCode.r_checked.link
  .nil)) 2109802284379376283252 Threshold.JCode.r_content.link
  (.node (.node (.node .nil 502330523312404969710452 Threshold.JCode.j_distinct.link
  .nil) 540110681561771100890468 Threshold.JCode.r_unsealed.link
  .nil) 544997626729381150351154 (hasher .shake128 2)
  (.node (.node .nil 544997626729385495519025 (hasher .shake256 1)
  .nil) 544997626729385495519026 (hasher .shake256 2)
  .nil))) 545146210335135408615282 Threshold.Lang.Kp.sponge_xor
  (.node (.node (.node (.node .nil 545219998435105577201253 Threshold.Lang.Kp.store_lane
  .nil) 120228653768577673791430450 (hasher .cshake 2)
  .nil) 120228653768577673791430451 (hasher .cshake 3)
  (.node (.node .nil 120228653768577673791430452 (hasher .cshake 4)
  .nil) 120228653768577673791430453 (hasher .cshake 5)
  .nil)) 120228653768577673791430454 (hasher .cshake 6)
  (.node (.node (.node .nil 120228653768577673791430455 (hasher .cshake 7)
  .nil) 139557429845794664504189284 Threshold.Lang.Kp.sponge_read
  .nil) 35726702040523434117619085940 Threshold.Lang.Kp.sponge_start
  (.node (.node .nil 9146035722373999114242269082210 Threshold.Lang.Kp.sponge_absorb
  .nil) 2341385144927743778329071561570917 Threshold.Lang.Kp.sponge_squeeze
  .nil)))))))
def tableT : Tr Table :=
  (.node (.node .nil 525688136051 Threshold.Code.zetas
  .nil) 1981107408177511494243 Threshold.Lang.Kp.keccak_rc
  (.node .nil 30778535364755934235957752436 Threshold.Lang.Kp.cshake_start
  .nil))
def costT : Tr Nat :=
  (.node (.node (.node (.node (.node (.node .nil 1650551916 6
  .nil) 1918855023 536
  .nil) 422541290612 6
  (.node .nil 491226493805 1128
  .nil)) 491227606903 1072
  (.node (.node .nil 114759066281061 1
  .nil) 114759184840037 36
  (.node .nil 116958072763493 16
  .nil))) 116958190663028 268
  (.node (.node (.node .nil 116958207242861 16
  .nil) 116958241056119 1
  (.node .nil 116958241775975 1
  .nil)) 125754098934116 4
  (.node (.node .nil 125754232891762 224
  .nil) 125754233152876 66
  (.node .nil 125754233414507 1571
  .nil)))) 125754284207988 1
  (.node (.node (.node (.node (.node .nil 28561396714071105 896
  .nil) 29941309576607077 16
  .nil) 32193066508379500 137216
  (.node .nil 32193079576718963 268
  .nil)) 32193083804574052 1
  (.node (.node .nil 32193100917599851 422795
  .nil) 32193101136293491 536
  (.node .nil 8241412970122798450 268
  .nil))) 8241419511373784434 1128
  (.node (.node (.node .nil 8241425068776449380 268
  .nil) 8241428328707482996 224
  (.node .nil 8241434960237388651 66
  .nil)) 1962231994241357473124 4
  (.node (.node .nil 1962232560511218709352 4
  .nil) 2109802284379376283252 268
  (.node .nil 540110681561771100890468 66
  .nil)))))
end Threshold.CoordinatorProg
