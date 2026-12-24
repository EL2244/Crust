import MoulinProg.SEntry
import MoulinProg.SKit
/-! Search trees of the procedures and tables by name, the levels at which procedures are called, and their costs. -/
namespace Threshold.JPf
open Threshold.Lang Threshold.Lang.Kit
def plainT : Tr Proc :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 6971243 Threshold.JCode.j_k
  .nil) 7238772 Threshold.Code.ntt
  .nil) 7760238 Threshold.Code.vin
  (.node .nil 1633837426 Threshold.Code.abar
  .nil)) 1633969265 Threshold.Code.addq
  (.node (.node .nil 1634563436 Threshold.Code.amul
  .nil) 1634889591 Threshold.Code.arow
  (.node .nil 1650549611 Threshold.Code.back
  .nil))) 1650551916 Threshold.Code.ball
  (.node (.node (.node .nil 1668117868 Threshold.Code.cmul
  .nil) 1668511074 Threshold.Code.csub
  (.node .nil 1751215206 Threshold.Code.half
  .nil)) 1768846452 Threshold.Code.intt
  (.node (.node .nil 1784638258 Threshold.JCode.j_k2
  .nil) 1784638260 Threshold.JCode.j_k4
  (.node .nil 1784638262 Threshold.JCode.j_k6
  .nil)))) 1784638263 Threshold.JCode.j_k7
  (.node (.node (.node (.node .nil 1784638564 Threshold.JCode.j_ld
  .nil) 1784639093 Threshold.JCode.j_nu
  (.node .nil 1784639538 Threshold.JCode.j_p2
  .nil)) 1784639539 Threshold.JCode.j_p3
  (.node (.node .nil 1784639540 Threshold.JCode.j_p4
  .nil) 1784639542 Threshold.JCode.j_p6
  (.node .nil 1784639543 Threshold.JCode.j_p7
  .nil))) 1784639607 Threshold.JCode.j_pw
  (.node (.node (.node .nil 1784640372 Threshold.JCode.j_st
  .nil) 1784640631 Threshold.JCode.j_tw
  (.node .nil 1784640634 Threshold.JCode.j_tz
  .nil)) 1784640880 Threshold.JCode.j_up
  (.node (.node .nil 1784641396 Threshold.JCode.j_wt
  .nil) 1836412017 Threshold.Code.mulq
  (.node .nil 1853125747 Threshold.Code.ntts
  .nil))))) 1869505907 Threshold.Code.ones
  (.node (.node (.node (.node (.node .nil 1885430635 Threshold.Code.pack
  .nil) 1919168820 Threshold.Code.rd14
  (.node .nil 1919247473 Threshold.Code.redq
  .nil)) 1935764837 Threshold.Code.same
  (.node (.node .nil 1937072753 Threshold.Code.subq
  .nil) 1952805485 Threshold.Code.term
  (.node .nil 1986094180 Threshold.Code.vadd
  .nil))) 1987278178 Threshold.Code.vsub
  (.node (.node (.node .nil 422541290612 Threshold.Code.ballt
  .nil) 422575042681 Threshold.Code.bcopy
  (.node .nil 422960263791 Threshold.Code.bzero
  .nil)) 448445445235 Threshold.Code.hints
  (.node (.node .nil 456866751331 Threshold.JCode.j_acc
  .nil) 456866751588 Threshold.JCode.j_add
  (.node .nil 456866882926 Threshold.JCode.j_cen
  .nil)))) 456866884427 Threshold.JCode.j_ckK
  (.node (.node (.node (.node .nil 456866884432 Threshold.JCode.j_ckP
  .nil) 456866948724 Threshold.JCode.j_dft
  (.node .nil 456866951028 Threshold.JCode.j_dot
  .nil)) 456867013241 Threshold.JCode.j_eby
  (.node (.node .nil 456867015539 Threshold.JCode.j_eks
  .nil) 456867015796 Threshold.JCode.j_elt
  (.node .nil 456867078514 Threshold.JCode.j_far
  .nil))) 456867080564 Threshold.JCode.j_fit
  (.node (.node (.node .nil 456867209572 Threshold.JCode.j_had
  .nil) 456867275891 Threshold.JCode.j_ids
  (.node .nil 456867278454 Threshold.JCode.j_inv
  .nil)) 456867394098 Threshold.JCode.j_k22
  (.node (.node .nil 456867394099 Threshold.JCode.j_k23
  .nil) 456867394101 Threshold.JCode.j_k25
  (.node .nil 456867471719 Threshold.JCode.j_lag
  .nil)))))) 456867472435 Threshold.JCode.j_ld3
  (.node (.node (.node (.node (.node (.node .nil 456867472436 Threshold.JCode.j_ld4
  .nil) 456867472497 Threshold.JCode.j_ldq
  (.node .nil 456867476340 Threshold.JCode.j_lst
  .nil)) 456867537255 Threshold.JCode.j_mag
  (.node (.node .nil 456867537272 Threshold.JCode.j_max
  .nil) 456867542380 Threshold.JCode.j_mul
  (.node .nil 456867603815 Threshold.JCode.j_neg
  .nil))) 456867607917 Threshold.JCode.j_num
  (.node (.node (.node .nil 456867669092 Threshold.JCode.j_odd
  .nil) 456867669606 Threshold.JCode.j_off
  (.node .nil 456867670885 Threshold.JCode.j_oke
  .nil)) 456867670896 Threshold.JCode.j_okp
  (.node (.node .nil 456867670897 Threshold.JCode.j_okq
  .nil) 456867670900 Threshold.JCode.j_okt
  (.node .nil 456867670902 Threshold.JCode.j_okv
  .nil)))) 456867670903 Threshold.JCode.j_okw
  (.node (.node (.node (.node .nil 456867733860 Threshold.JCode.j_pad
  .nil) 456867736674 Threshold.JCode.j_plb
  (.node .nil 456867736676 Threshold.JCode.j_pld
  .nil)) 456867736930 Threshold.JCode.j_pmb
  (.node (.node .nil 456867736952 Threshold.JCode.j_pmx
  .nil) 456867737142 Threshold.JCode.j_pn6
  (.node .nil 456867737187 Threshold.JCode.j_pnc
  .nil))) 456867737200 Threshold.JCode.j_pnp
  (.node (.node (.node .nil 456867737448 Threshold.JCode.j_poh
  .nil) 456867737463 Threshold.JCode.j_pow
  (.node .nil 456867738471 Threshold.JCode.j_psg
  .nil)) 456867738481 Threshold.JCode.j_psq
  (.node (.node .nil 456867738484 Threshold.JCode.j_pst
  .nil) 456867738724 Threshold.JCode.j_ptd
  (.node .nil 456867738739 Threshold.JCode.j_pts
  .nil))))) 456867738990 Threshold.JCode.j_pun
  (.node (.node (.node (.node (.node .nil 456867738992 Threshold.JCode.j_pup
  .nil) 456867739746 Threshold.JCode.j_pxb
  (.node .nil 456867865956 Threshold.JCode.j_red
  .nil)) 456867866735 Threshold.JCode.j_rho
  (.node (.node .nil 456867868535 Threshold.JCode.j_row
  .nil) 456867870062 Threshold.JCode.j_run
  (.node .nil 456867930489 Threshold.JCode.j_say
  .nil))) 456867931508 Threshold.JCode.j_set
  (.node (.node (.node .nil 456867932014 Threshold.JCode.j_sgn
  .nil) 456867932536 Threshold.JCode.j_six
  (.node .nil 456867935283 Threshold.JCode.j_st3
  .nil)) 456867935284 Threshold.JCode.j_st4
  (.node (.node .nil 456867935288 Threshold.JCode.j_st8
  .nil) 456867935586 Threshold.JCode.j_sub
  (.node .nil 456867935597 Threshold.JCode.j_sum
  .nil)))) 456867936621 Threshold.JCode.j_sym
  (.node (.node (.node (.node .nil 456867996007 Threshold.JCode.j_tag
  .nil) 456867997029 Threshold.JCode.j_tee
  (.node .nil 456867998053 Threshold.JCode.j_tie
  .nil)) 456868065395 Threshold.JCode.j_ups
  (.node (.node .nil 456868132208 Threshold.JCode.j_vup
  .nil) 495672977012 Threshold.Code.shift
  (.node .nil 508474388601 Threshold.Code.vcopy
  .nil))) 508524916589 Threshold.Code.vfrom
  (.node (.node (.node .nil 512869295470 Threshold.Code.widen
  .nil) 111568023285348 Threshold.Code.extend
  (.node .nil 116957888340837 Threshold.JCode.j_acce
  .nil)) 116957888406579 Threshold.JCode.j_add3
  (.node (.node .nil 116957888406647 Threshold.JCode.j_addw
  .nil) 116957889524847 Threshold.JCode.j_auto
  (.node .nil 116957889720441 Threshold.JCode.j_axpy
  .nil))))))) 116957905514102 Threshold.JCode.j_binv
  (.node (.node (.node (.node (.node (.node (.node .nil 116957905515635 Threshold.JCode.j_bits
  .nil) 116957906301550 Threshold.JCode.j_burn
  (.node .nil 116957921767539 Threshold.JCode.j_caps
  .nil)) 116957921962358 Threshold.JCode.j_cdiv
  (.node (.node .nil 116957922157935 Threshold.JCode.j_cgeo
  .nil) 116957922413360 Threshold.JCode.j_ckK0
  (.node .nil 116957922414640 Threshold.JCode.j_ckP0
  .nil))) 116957922681957 Threshold.JCode.j_code
  (.node (.node (.node .nil 116957922683246 Threshold.JCode.j_coin
  .nil) 116957922684258 Threshold.JCode.j_comb
  (.node .nil 116957922684534 Threshold.JCode.j_conv
  .nil)) 116957922685049 Threshold.JCode.j_copy
  (.node (.node .nil 116957922685541 Threshold.JCode.j_core
  .nil) 116957922944359 Threshold.JCode.j_cseg
  (.node .nil 116957922948450 Threshold.JCode.j_csub
  .nil)))) 116957938806377 Threshold.JCode.j_deni
  (.node (.node (.node (.node .nil 116957938806387 Threshold.JCode.j_dens
  .nil) 116957939463217 Threshold.JCode.j_dot1
  (.node .nil 116957939463276 Threshold.JCode.j_dotl
  .nil)) 116957939655031 Threshold.JCode.j_draw
  (.node (.node .nil 116957955518324 Threshold.JCode.j_edot
  .nil) 116957955845750 Threshold.JCode.j_einv
  (.node .nil 116957955973492 Threshold.JCode.j_ekat
  .nil))) 116957956109676 Threshold.JCode.j_emul
  (.node (.node (.node .nil 116957956304759 Threshold.JCode.j_epow
  .nil) 116957956695406 Threshold.JCode.j_even
  (.node .nil 116957972622437 Threshold.JCode.j_file
  .nil)) 116957972624499 Threshold.JCode.j_fits
  (.node (.node .nil 116957972816244 Threshold.JCode.j_flat
  .nil) 116957973017197 Threshold.JCode.j_form
  (.node .nil 116957989658996 Threshold.JCode.j_gmat
  .nil))))) 116957989664108 Threshold.JCode.j_gmul
  (.node (.node (.node (.node (.node .nil 116958005650535 Threshold.JCode.j_hadg
  .nil) 116958005653092 Threshold.JCode.j_hand
  (.node .nil 116958006175592 Threshold.JCode.j_high
  .nil)) 116958006570084 Threshold.JCode.j_hold
  (.node (.node .nil 116958023349345 Threshold.JCode.j_iota
  .nil) 116958056249652 Threshold.JCode.j_key4
  (.node .nil 116958056249653 Threshold.JCode.j_key5
  .nil))) 116958056249654 Threshold.JCode.j_key6
  (.node (.node (.node .nil 116958056249683 Threshold.JCode.j_keyS
  .nil) 116958056249715 Threshold.JCode.j_keys
  (.node .nil 116958056375663 Threshold.JCode.j_kgeo
  .nil)) 116958057162087 Threshold.JCode.j_kseg
  (.node (.node .nil 116958072760169 Threshold.JCode.j_lagi
  .nil) 116958072760178 Threshold.JCode.j_lagr
  (.node .nil 116958072764722 Threshold.JCode.j_lay2
  .nil)))) 116958072764723 Threshold.JCode.j_lay3
  (.node (.node (.node (.node .nil 116958073022068 Threshold.JCode.j_left
  .nil) 116958073024112 Threshold.JCode.j_lenp
  (.node .nil 116958073287540 Threshold.JCode.j_list
  .nil)) 116958073676132 Threshold.JCode.j_load
  (.node (.node .nil 116958073679463 Threshold.JCode.j_long
  .nil) 116958073940327 Threshold.JCode.j_lsig
  (.node .nil 116958089540709 Threshold.JCode.j_mate
  .nil))) 116958090063461 Threshold.JCode.j_mine
  (.node (.node (.node .nil 116958090066034 Threshold.JCode.j_mixr
  .nil) 116958090066037 Threshold.JCode.j_mixu
  (.node .nil 116958090456692 Threshold.JCode.j_mont
  .nil)) 116958090458725 Threshold.JCode.j_move
  (.node (.node .nil 116958106316133 Threshold.JCode.j_name
  .nil) 116958107234925 Threshold.JCode.j_norm
  (.node .nil 116958107626867 Threshold.JCode.j_nums
  .nil)))))) 116958123287660 Threshold.JCode.j_oddl
  (.node (.node (.node (.node (.node (.node .nil 116958123419211 Threshold.JCode.j_offK
  .nil) 116958124074350 Threshold.JCode.j_open
  (.node .nil 116958139868011 Threshold.JCode.j_pack
  .nil)) 116958139868279 Threshold.JCode.j_padw
  (.node (.node .nil 116958139869554 Threshold.JCode.j_pair
  .nil) 116958139872115 Threshold.JCode.j_pass
  (.node .nil 116958140001648 Threshold.JCode.j_pcmp
  .nil))) 116958140001908 Threshold.JCode.j_pcnt
  (.node (.node (.node .nil 116958140002162 Threshold.JCode.j_pcor
  .nil) 116958140135540 Threshold.JCode.j_pext
  (.node .nil 116958140261748 Threshold.JCode.j_pget
  .nil)) 116958140326260 Threshold.JCode.j_phat
  (.node (.node .nil 116958140392299 Threshold.JCode.j_pick
  .nil) 116958140526438 Threshold.JCode.j_pkof
  (.node .nil 116958140588398 Threshold.JCode.j_plan
  .nil)))) 116958140593523 Threshold.JCode.j_plus
  (.node (.node (.node (.node .nil 116958140655992 Threshold.JCode.j_pmix
  .nil) 116958140786278 Threshold.JCode.j_poff
  (.node .nil 116958140789620 Threshold.JCode.j_post
  .nil)) 116958140790132 Threshold.JCode.j_pout
  (.node (.node .nil 116958140850546 Threshold.JCode.j_ppar
  .nil) 116958140855668 Threshold.JCode.j_pput
  (.node .nil 116958140982643 Threshold.JCode.j_pres
  .nil))) 116958140982644 Threshold.JCode.j_pret
  (.node (.node (.node .nil 116958141048167 Threshold.JCode.j_pseg
  .nil) 116958141051491 Threshold.JCode.j_psrc
  (.node .nil 116958141116275 Threshold.JCode.j_ptos
  .nil)) 116958173425259 Threshold.JCode.j_rank
  (.node (.node .nil 116958173684068 Threshold.JCode.j_read
  .nil) 116958173684835 Threshold.JCode.j_redc
  (.node .nil 116958173684848 Threshold.JCode.j_redp
  .nil))))) 116958173684849 Threshold.JCode.j_redq
  (.node (.node (.node (.node (.node .nil 116958173688692 Threshold.JCode.j_rest
  .nil) 116958174343021 Threshold.JCode.j_room
  (.node .nil 116958174345067 Threshold.JCode.j_rowk
  .nil)) 116958174345072 Threshold.JCode.j_rowp
  (.node (.node .nil 116958174345073 Threshold.JCode.j_rowq
  .nil) 116958174345075 Threshold.JCode.j_rows
  (.node .nil 116958190202213 Threshold.JCode.j_same
  .nil))) 116958190461292 Threshold.JCode.j_seal
  (.node (.node (.node .nil 116958190462308 Threshold.JCode.j_seed
  .nil) 116958190464612 Threshold.JCode.j_send
  (.node .nil 116958190729829 Threshold.JCode.j_size
  .nil)) 116958191445360 Threshold.JCode.j_step
  (.node (.node .nil 116958191447920 Threshold.JCode.j_stop
  .nil) 116958191448685 Threshold.JCode.j_strm
  (.node .nil 116958206976563 Threshold.JCode.j_tab3
  .nil)))) 116958206977907 Threshold.JCode.j_tags
  (.node (.node (.node (.node .nil 116958206978412 Threshold.JCode.j_tail
  .nil) 116958206980971 Threshold.JCode.j_task
  (.node .nil 116958207897451 Threshold.JCode.j_took
  .nil)) 116958208092525 Threshold.JCode.j_trim
  (.node (.node .nil 116958208291438 Threshold.JCode.j_turn
  .nil) 116958208420206 Threshold.JCode.j_twin
  (.node .nil 116958240531556 Threshold.JCode.j_vadd
  .nil))) 116958241056119 Threshold.JCode.j_view
  (.node (.node (.node .nil 116958241715554 Threshold.JCode.j_vsub
  .nil) 116958241775975 Threshold.JCode.j_vtag
  (.node .nil 116958257508212 Threshold.JCode.j_wdot
  .nil)) 116958257833061 Threshold.JCode.j_wide
  (.node (.node .nil 116958258094452 Threshold.JCode.j_wmat
  .nil) 116958258099564 Threshold.JCode.j_wmul
  (.node .nil 116958307906159 Threshold.JCode.j_zero
  .nil)))))))) 118083370839915 Threshold.KCode.kem_ok
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 119225631126322 Threshold.Code.load32
  .nil) 119225631127092 Threshold.Code.load64
  .nil) 121364810985335 Threshold.Code.narrow
  (.node .nil 123610792682867 Threshold.Code.places
  .nil)) 125779902887028 Threshold.Code.rejntt
  (.node (.node .nil 129117192282987 Threshold.Code.unpack
  .nil) 28561396714071105 Threshold.Code.expandA
  (.node .nil 29941219483346277 Threshold.JCode.j_agree
  .nil))) 29941219717310836 Threshold.JCode.j_audit
  (.node (.node (.node .nil 29941219750668660 Threshold.JCode.j_await
  .nil) 29941223744042350 Threshold.JCode.j_begun
  (.node .nil 29941223811605619 Threshold.JCode.j_binds
  .nil)) 29941223861612132 Threshold.JCode.j_blind
  (.node (.node .nil 29941223912730212 Threshold.JCode.j_bound
  .nil) 29941224080434547 Threshold.JCode.j_bytes
  (.node .nil 29941227972355187 Threshold.JCode.j_cands
  .nil)))) 29941228088945006 Threshold.JCode.j_chain
  (.node (.node (.node (.node .nil 29941228173751909 Threshold.JCode.j_cmove
  .nil) 29941228206646899 Threshold.JCode.j_coefs
  (.node .nil 29941228207170167 Threshold.JCode.j_combw
  .nil)) 29941228207173483 Threshold.JCode.j_comok
  (.node (.node .nil 29941228207697524 Threshold.JCode.j_count
  .nil) 29941228207760754 Threshold.JCode.j_cover
  (.node .nil 29941232333581428 Threshold.JCode.j_dealt
  .nil))) 29941232551688046 Threshold.JCode.j_drawn
  (.node (.node (.node .nil 29941236763684468 Threshold.JCode.j_emont
  .nil) 29941236779808884 Threshold.JCode.j_enext
  (.node .nil 29941236780790393 Threshold.JCode.j_entry
  .nil)) 29941236846654309 Threshold.JCode.j_erase
  (.node (.node .nil 29941236913761329 Threshold.JCode.j_eval1
  .nil) 29941236948558196 Threshold.JCode.j_extat
  (.node .nil 29941241092006961 Threshold.JCode.j_fold1
  .nil))))) 29941241092006962 Threshold.JCode.j_fold2
  (.node (.node (.node (.node (.node .nil 29941241092402481 Threshold.JCode.j_form1
  .nil) 29941241092402483 Threshold.JCode.j_form3
  (.node .nil 29941241092402550 Threshold.JCode.j_formv
  .nil)) 29941241092402551 Threshold.JCode.j_formw
  (.node (.node .nil 29941241141883752 Threshold.JCode.j_fresh
  .nil) 29941245152686963 Threshold.JCode.j_gauss
  (.node .nil 29941258372015973 Threshold.JCode.j_judge
  .nil))) 29941262399910193 Threshold.JCode.j_key11
  (.node (.node (.node .nil 29941262399910194 Threshold.JCode.j_key12
  .nil) 29941262399910198 Threshold.JCode.j_key16
  (.node .nil 29941262399923556 Threshold.JCode.j_keyed
  .nil)) 29941262399924590 Threshold.JCode.j_keyin
  (.node (.node .nil 29941262466703732 Threshold.JCode.j_kitat
  .nil) 29941262533490277 Threshold.JCode.j_kmove
  (.node .nil 29941266627061107 Threshold.JCode.j_lanes
  .nil)))) 29941266693321588 Threshold.JCode.j_least
  (.node (.node (.node (.node .nil 29941266694501200 Threshold.JCode.j_lessP
  .nil) 29941266694501206 Threshold.JCode.j_lessV
  (.node .nil 29941266861942641 Threshold.JCode.j_longq
  .nil)) 29941271056901476 Threshold.JCode.j_mixed
  (.node (.node .nil 29941271156913264 Threshold.JCode.j_montp
  .nil) 29941271156913271 Threshold.JCode.j_montw
  (.node .nil 29941271157433716 Threshold.JCode.j_movet
  .nil))) 29941275284763723 Threshold.JCode.j_nextK
  (.node (.node (.node .nil 29941275284763730 Threshold.JCode.j_nextR
  .nil) 29941275552478053 Threshold.JCode.j_numse
  (.node .nil 29941279746975086 Threshold.JCode.j_oopen
  .nil)) 29941279829878643 Threshold.JCode.j_otags
  (.node (.node .nil 29941283806210935 Threshold.JCode.j_packw
  .nil) 29941283806605939 Threshold.JCode.j_pairs
  (.node .nil 29941283807196275 Threshold.JCode.j_parts
  .nil)))))) 29941283822855019 Threshold.JCode.j_pback
  (.node (.node (.node (.node (.node (.node .nil 29941283823383667 Threshold.JCode.j_pbits
  .nil) 29941283839896684 Threshold.JCode.j_pcell
  (.node .nil 29941283840553586 Threshold.JCode.j_pcorr
  .nil)) 29941283856671084 Threshold.JCode.j_pdeal
  (.node (.node .nil 29941283856936307 Threshold.JCode.j_pdims
  .nil) 29941283857329765 Threshold.JCode.j_pdone
  (.node .nil 29941283873452659 Threshold.JCode.j_peers
  .nil))) 29941283890490476 Threshold.JCode.j_pfill
  (.node (.node (.node .nil 29941283890885229 Threshold.JCode.j_pform
  .nil) 29941283940428659 Threshold.JCode.j_picks
  (.node .nil 29941283940557669 Threshold.JCode.j_piece
  .nil)) 29941283990629963 Threshold.JCode.j_planK
  (.node (.node .nil 29941283990631284 Threshold.JCode.j_plast
  .nil) 29941283991545652 Threshold.JCode.j_plog4
  (.node .nil 29941283991545653 Threshold.JCode.j_plog5
  .nil)))) 29941283991545654 Threshold.JCode.j_plog6
  (.node (.node (.node (.node .nil 29941283991545717 Threshold.JCode.j_plogu
  .nil) 29941284007408491 Threshold.JCode.j_pmask
  (.node .nil 29941284007934069 Threshold.JCode.j_pmixu
  .nil)) 29941284008326757 Threshold.JCode.j_pmove
  (.node (.node .nil 29941284024449140 Threshold.JCode.j_pnext
  .nil) 29941284024708709 Threshold.JCode.j_pnine
  (.node .nil 29941284025296244 Threshold.JCode.j_pnret
  .nil))) 29941284025365869 Threshold.JCode.j_pnsum
  (.node (.node (.node .nil 29941284041942382 Threshold.JCode.j_popen
  .nil) 29941284058456430 Threshold.JCode.j_pplan
  (.node .nil 29941284058655865 Threshold.JCode.j_ppoly
  .nil)) 29941284091553651 Threshold.JCode.j_pregs
  (.node (.node .nil 29941284092213107 Threshold.JCode.j_prows
  .nil) 29941284108198260 Threshold.JCode.j_pscat
  (.node .nil 29941284108592229 Threshold.JCode.j_pside
  .nil))))) 29941284108597861 Threshold.JCode.j_psize
  (.node (.node (.node (.node (.node .nil 29941284109380979 Threshold.JCode.j_psums
  .nil) 29941284109380981 Threshold.JCode.j_psumu
  (.node .nil 29941284142855732 Threshold.JCode.j_put64
  .nil)) 29941284176164194 Threshold.JCode.j_pwpub
  (.node (.node .nil 29941284176360813 Threshold.JCode.j_pwsum
  .nil) 29941292463121529 Threshold.JCode.j_ready
  (.node .nil 29941292463777145 Threshold.JCode.j_rekey
  .nil))) 29941292464302132 Threshold.JCode.j_resh4
  (.node (.node (.node .nil 29941292464302134 Threshold.JCode.j_resh6
  .nil) 29941292464302135 Threshold.JCode.j_resh7
  (.node .nil 29941292530624628 Threshold.JCode.j_right
  .nil)) 29941292631815283 Threshold.JCode.j_roots
  (.node (.node .nil 29941292632206948 Threshold.JCode.j_round
  .nil) 29941296758940787 Threshold.JCode.j_sends
  (.node .nil 29941296808945268 Threshold.JCode.j_shift
  .nil)))) 29941296809342839 Threshold.JCode.j_showw
  (.node (.node (.node (.node .nil 29941296825593459 Threshold.JCode.j_signs
  .nil) 29941296826836299 Threshold.JCode.j_sizeK
  (.node .nil 29941296876450865 Threshold.JCode.j_slot1
  .nil)) 29941296876450931 Threshold.JCode.j_slots
  (.node (.node .nil 29941296942902900 Threshold.JCode.j_spent
  .nil) 29941296943360372 Threshold.JCode.j_split
  (.node .nil 29941297010012211 Threshold.JCode.j_step3
  .nil))) 29941297010012240 Threshold.JCode.j_stepP
  (.node (.node (.node .nil 29941297010012246 Threshold.JCode.j_stepV
  .nil) 29941297027314545 Threshold.JCode.j_sumsq
  (.node .nil 29941301054172513 Threshold.JCode.j_terma
  .nil)) 29941301054172514 Threshold.JCode.j_termb
  (.node (.node .nil 29941301054239859 Threshold.JCode.j_tests
  .nil) 29941309778128500 Threshold.JCode.j_vmont
  (.node .nil 29941314005263726 Threshold.JCode.j_widen
  .nil))))))) 29941314089220212 Threshold.JCode.j_wnext
  (.node (.node (.node (.node (.node (.node (.node .nil 29941314156590181 Threshold.JCode.j_write
  .nil) 30229342934099044 Threshold.KCode.kem_add
  (.node .nil 30229342934295907 Threshold.KCode.kem_dec
  .nil)) 30229342934298484 Threshold.KCode.kem_dot
  (.node (.node .nil 30229342934363747 Threshold.KCode.kem_enc
  .nil) 30229342934492526 Threshold.KCode.kem_gen
  (.node .nil 30229342934955124 Threshold.KCode.kem_ntt
  .nil))) 30229342935213412 Threshold.KCode.kem_red
  (.node (.node (.node .nil 30229342935279713 Threshold.KCode.kem_sha
  .nil) 30229342935283042 Threshold.KCode.kem_sub
  (.node .nil 31356312623608947 Threshold.Code.offsets
  .nil)) 32497644331152178 Threshold.Code.store32
  (.node (.node .nil 7022083123464793189 Threshold.Code.assemble
  .nil) 7664952166279246434 Threshold.JCode.j_absorb
  (.node .nil 7664952174768125043 Threshold.JCode.j_admits
  .nil)))) 7664952247632159095 Threshold.JCode.j_audraw
  (.node (.node (.node (.node .nil 7664954390770108792 Threshold.JCode.j_chalIx
  .nil) 7664954390836636531 Threshold.JCode.j_checks
  (.node .nil 7664954407949790513 Threshold.JCode.j_claim1
  .nil)) 7664954407949790514 Threshold.JCode.j_claim2
  (.node (.node .nil 7664954421020028270 Threshold.JCode.j_column
  .nil) 7664955477396834670 Threshold.JCode.j_dealIn
  (.node .nil 7664955494677181555 Threshold.JCode.j_digits
  .nil))) 7664955494895215986 Threshold.JCode.j_dither
  (.node (.node (.node .nil 7664956581338051444 Threshold.JCode.j_efirst
  .nil) 7664957693785040242 Threshold.JCode.j_filter
  (.node .nil 7664957693885641803 Threshold.JCode.j_firstK
  .nil)) 7664958759070360946 Threshold.JCode.j_gather
  (.node (.node .nil 7664963174378201456 Threshold.JCode.j_keyCap
  .nil) 7664963174378463597 Threshold.JCode.j_keyGam
  (.node .nil 7664963174378993012 Threshold.JCode.j_keyOut
  .nil))))) 7664963174379251047 Threshold.JCode.j_keySeg
  (.node (.node (.node (.node (.node .nil 7664963174381414757 Threshold.JCode.j_keytie
  .nil) 7664964290972247396 Threshold.JCode.j_listed
  (.node .nil 7664964316439012708 Threshold.JCode.j_loaded
  .nil)) 7664965356123546980 Threshold.JCode.j_masked
  (.node (.node .nil 7664966455618858871 Threshold.JCode.j_narrow
  .nil) 7664966472899523688 Threshold.JCode.j_nextth
  (.node .nil 7664966532709311603 Threshold.JCode.j_nseeds
  .nil))) 7664967567780634978 Threshold.JCode.j_oddtab
  (.node (.node (.node .nil 7664967619336627556 Threshold.JCode.j_opened
  .nil) 7664968654640999795 Threshold.JCode.j_params
  (.node .nil 7664968654658954611 Threshold.JCode.j_passes
  .nil)) 7664968663181127283 Threshold.JCode.j_pcoins
  (.node (.node .nil 7664968675965956980 Threshold.JCode.j_pfirst
  .nil) 7664968701600556403 Threshold.JCode.j_places
  (.node .nil 7664968714620400755 Threshold.JCode.j_points
  .nil)))) 7664968714854691443 Threshold.JCode.j_powers
  (.node (.node (.node (.node .nil 7664968719015901560 Threshold.JCode.j_ppolyx
  .nil) 7664968731984228400 Threshold.JCode.j_pstep0
  (.node .nil 7664968731984228401 Threshold.JCode.j_pstep1
  .nil)) 7664968731984228462 Threshold.JCode.j_pstepn
  (.node (.node .nil 7664968748979479863 Threshold.JCode.j_pwide7
  .nil) 7664968748979479864 Threshold.JCode.j_pwide8
  (.node .nil 7664970870878990958 Threshold.JCode.j_return
  .nil))) 7664970870911492460 Threshold.JCode.j_reveal
  (.node (.node (.node .nil 7664970913744712561 Threshold.JCode.j_rootsq
  .nil) 7664970913844978737 Threshold.JCode.j_round1
  (.node .nil 7664970913878865261 Threshold.JCode.j_rowsum
  .nil)) 7664971961716598131 Threshold.JCode.j_scores
  (.node (.node .nil 7664971970105011812 Threshold.JCode.j_second
  .nil) 7664971970137843044 Threshold.JCode.j_seeded
  (.node .nil 7664971982956553587 Threshold.JCode.j_shares
  .nil)))))) 7664972000371437684 Threshold.JCode.j_slotpt
  (.node (.node (.node (.node (.node (.node .nil 7664972017600651620 Threshold.JCode.j_spread
  .nil) 7664972034496164979 Threshold.JCode.j_starts
  (.node .nil 7664973052687902068 Threshold.JCode.j_target
  .nil)) 7664974207933964644 Threshold.JCode.j_unload
  (.node (.node .nil 7664974208000156523 Threshold.JCode.j_unpack
  .nil) 7664975328768519269 Threshold.JCode.j_vscale
  (.node .nil 7738700813193404262 Threshold.Lang.Kp.keccak_f
  .nil))) 7738711791163897186 Threshold.KCode.kem_csub
  (.node (.node (.node .nil 7738711791264232564 Threshold.KCode.kem_intt
  .nil) 1962228320785860359533 Threshold.JCode.j_cellsum
  (.node .nil 1962228602213590066790 Threshold.JCode.j_dealOff
  .nil)) 1962228602213590070644 Threshold.JCode.j_dealOut
  (.node (.node .nil 1962228602213591511667 Threshold.JCode.j_dealers
  .nil) 1962228893592326599536 Threshold.JCode.j_encResp
  (.node .nil 1962230572640870822509 Threshold.JCode.j_keyForm
  .nil)))) 1962230572640904375396 Threshold.JCode.j_keyHold
  (.node (.node (.node (.node .nil 1962230572640970830707 Threshold.JCode.j_keyLess
  .nil) 1962230572641038197611 Threshold.JCode.j_keyPick
  (.node .nil 1962230572641089250672 Threshold.JCode.j_keyStep
  .nil)) 1962230572641105897840 Threshold.JCode.j_keyTrip
  (.node (.node .nil 1962230572641138338931 Threshold.JCode.j_keyVals
  .nil) 1962231699559439234163 Threshold.JCode.j_offsets
  (.node .nil 1962231975549726319993 Threshold.JCode.j_pairkey
  .nil))) 1962231988709522894447 Threshold.JCode.j_pmaskno
  (.node (.node (.node .nil 1962231995340868250725 Threshold.JCode.j_psingle
  .nil) 1962232542871738218085 Threshold.JCode.j_receive
  (.node .nil 1962232560511186072173 Threshold.JCode.j_runform
  .nil)) 1962232560511269304691 Threshold.JCode.j_runkeys
  (.node (.node .nil 1962232824355288544371 Threshold.JCode.j_seedpts
  .nil) 1962232824363962231156 Threshold.JCode.j_seginit
  (.node .nil 1962232827671037109604 Threshold.JCode.j_shifted
  .nil))))) 1962232832095088304482 Threshold.JCode.j_slottab
  (.node (.node (.node (.node (.node .nil 1962232837618097350003 Threshold.JCode.j_squares
  .nil) 1962232841934739698539 Threshold.JCode.j_submask
  (.node .nil 1962232846379847216243 Threshold.JCode.j_symbols
  .nil)) 1962233397248040070007 Threshold.JCode.j_unpackw
  (.node (.node .nil 1962233397261110310003 Threshold.JCode.j_unslots
  .nil) 1962233668836052788084 Threshold.JCode.j_verdict
  (.node .nil 1962233950272425063539 Threshold.JCode.j_weights
  .nil))) 1981110218585134429029 Threshold.KCode.kem_noise
  (.node (.node (.node .nil 502330522166679108024179 Threshold.JCode.j_dealRows
  .nil) 502330523312404969710452 Threshold.JCode.j_distinct
  (.node .nil 502330596759635609481331 Threshold.JCode.j_encResps
  .nil)) 502331026596050095797107 Threshold.JCode.j_keyCross
  (.node (.node .nil 502331026596105644765811 Threshold.JCode.j_keyPairs
  .nil) 502331389692383234847341 Threshold.JCode.j_postform
  (.node .nil 502331533809744530206311 Threshold.JCode.j_rounding
  .nil)))) 502331603034953900586867 Threshold.JCode.j_seedrows
  (.node (.node (.node (.node .nil 507164215946756246955109 Threshold.KCode.kem_decode
  .nil) 507164215963231909342309 Threshold.KCode.kem_sample
  (.node .nil 507164215963248921568628 Threshold.KCode.kem_secret
  .nil)) 545146210335135408615282 Threshold.Lang.Kp.sponge_xor
  (.node (.node .nil 545219998435105577201253 Threshold.Lang.Kp.store_lane
  .nil) 128596798934750866247610995 Threshold.JCode.j_npartners
  (.node .nil 128596834752162397747441524 Threshold.JCode.j_partySlot
  .nil))) 129834039282369599272218740 Threshold.KCode.kem_decrypt
  (.node (.node (.node .nil 129834039282660969853579380 Threshold.KCode.kem_encrypt
  .nil) 139557429845794664504189284 Threshold.Lang.Kp.sponge_read
  (.node .nil 33237514056217385555825357683 Threshold.KCode.kem_compress
  .nil)) 35726702040523434117619085940 Threshold.Lang.Kp.sponge_start
  (.node (.node .nil 9146035722373999114242269082210 Threshold.Lang.Kp.sponge_absorb
  .nil) 2178253721192799757965837503656819 Threshold.KCode.kem_decompress
  (.node .nil 2341385144927743778329071561570917 Threshold.Lang.Kp.sponge_squeeze
  .nil)))))))))
def linkT : Tr Proc :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 6971243 Threshold.JCode.j_k.link
  .nil) 7238772 Threshold.Code.ntt.link
  .nil) 7760238 Threshold.Code.vin.link
  (.node .nil 1633837426 Threshold.Code.abar.link
  .nil)) 1633969265 Threshold.Code.addq.link
  (.node (.node .nil 1634563436 Threshold.Code.amul.link
  .nil) 1634889591 Threshold.Code.arow.link
  (.node .nil 1650549611 Threshold.Code.back.link
  .nil))) 1650551916 Threshold.Code.ball.link
  (.node (.node (.node .nil 1668117868 Threshold.Code.cmul.link
  .nil) 1668511074 Threshold.Code.csub.link
  (.node .nil 1751215206 Threshold.Code.half.link
  .nil)) 1768846452 Threshold.Code.intt.link
  (.node (.node .nil 1784638258 Threshold.JCode.j_k2.link
  .nil) 1784638260 Threshold.JCode.j_k4.link
  (.node .nil 1784638262 Threshold.JCode.j_k6.link
  .nil)))) 1784638263 Threshold.JCode.j_k7.link
  (.node (.node (.node (.node .nil 1784638564 Threshold.JCode.j_ld.link
  .nil) 1784639093 Threshold.JCode.j_nu.link
  (.node .nil 1784639538 Threshold.JCode.j_p2.link
  .nil)) 1784639539 Threshold.JCode.j_p3.link
  (.node (.node .nil 1784639540 Threshold.JCode.j_p4.link
  .nil) 1784639542 Threshold.JCode.j_p6.link
  (.node .nil 1784639543 Threshold.JCode.j_p7.link
  .nil))) 1784639607 Threshold.JCode.j_pw.link
  (.node (.node (.node .nil 1784640372 Threshold.JCode.j_st.link
  .nil) 1784640631 Threshold.JCode.j_tw.link
  (.node .nil 1784640634 Threshold.JCode.j_tz.link
  .nil)) 1784640880 Threshold.JCode.j_up.link
  (.node (.node .nil 1784641396 Threshold.JCode.j_wt.link
  .nil) 1836412017 Threshold.Code.mulq.link
  (.node .nil 1853125747 Threshold.Code.ntts.link
  .nil))))) 1869505907 Threshold.Code.ones.link
  (.node (.node (.node (.node (.node (.node .nil 1885430635 Threshold.Code.pack.link
  .nil) 1919168820 Threshold.Code.rd14.link
  .nil) 1919247473 Threshold.Code.redq.link
  (.node .nil 1935764837 Threshold.Code.same.link
  .nil)) 1937072753 Threshold.Code.subq.link
  (.node (.node .nil 1952805485 Threshold.Code.term.link
  .nil) 1986094180 Threshold.Code.vadd.link
  (.node .nil 1987278178 Threshold.Code.vsub.link
  .nil))) 422541290612 Threshold.Code.ballt.link
  (.node (.node (.node .nil 422575042681 Threshold.Code.bcopy.link
  .nil) 422960263791 Threshold.Code.bzero.link
  (.node .nil 448445445235 Threshold.Code.hints.link
  .nil)) 456866751331 Threshold.JCode.j_acc.link
  (.node (.node .nil 456866751588 Threshold.JCode.j_add.link
  .nil) 456866882926 Threshold.JCode.j_cen.link
  (.node .nil 456866884427 Threshold.JCode.j_ckK.link
  .nil)))) 456866884432 Threshold.JCode.j_ckP.link
  (.node (.node (.node (.node .nil 456866948724 Threshold.JCode.j_dft.link
  .nil) 456866951028 Threshold.JCode.j_dot.link
  (.node .nil 456867013241 Threshold.JCode.j_eby.link
  .nil)) 456867015539 Threshold.JCode.j_eks.link
  (.node (.node .nil 456867015796 Threshold.JCode.j_elt.link
  .nil) 456867078514 Threshold.JCode.j_far.link
  (.node .nil 456867080564 Threshold.JCode.j_fit.link
  .nil))) 456867209572 Threshold.JCode.j_had.link
  (.node (.node (.node .nil 456867275891 Threshold.JCode.j_ids.link
  .nil) 456867278454 Threshold.JCode.j_inv.link
  (.node .nil 456867394098 Threshold.JCode.j_k22.link
  .nil)) 456867394099 Threshold.JCode.j_k23.link
  (.node (.node .nil 456867394101 Threshold.JCode.j_k25.link
  .nil) 456867471719 Threshold.JCode.j_lag.link
  (.node .nil 456867472435 Threshold.JCode.j_ld3.link
  .nil)))))) 456867472436 Threshold.JCode.j_ld4.link
  (.node (.node (.node (.node (.node (.node (.node .nil 456867472497 Threshold.JCode.j_ldq.link
  .nil) 456867476340 Threshold.JCode.j_lst.link
  .nil) 456867537255 Threshold.JCode.j_mag.link
  (.node .nil 456867537272 Threshold.JCode.j_max.link
  .nil)) 456867542380 Threshold.JCode.j_mul.link
  (.node (.node .nil 456867603815 Threshold.JCode.j_neg.link
  .nil) 456867607917 Threshold.JCode.j_num.link
  (.node .nil 456867669092 Threshold.JCode.j_odd.link
  .nil))) 456867669606 Threshold.JCode.j_off.link
  (.node (.node (.node .nil 456867670885 Threshold.JCode.j_oke.link
  .nil) 456867670896 Threshold.JCode.j_okp.link
  (.node .nil 456867670897 Threshold.JCode.j_okq.link
  .nil)) 456867670900 Threshold.JCode.j_okt.link
  (.node (.node .nil 456867670902 Threshold.JCode.j_okv.link
  .nil) 456867670903 Threshold.JCode.j_okw.link
  (.node .nil 456867733860 Threshold.JCode.j_pad.link
  .nil)))) 456867736674 Threshold.JCode.j_plb.link
  (.node (.node (.node (.node .nil 456867736676 Threshold.JCode.j_pld.link
  .nil) 456867736930 Threshold.JCode.j_pmb.link
  (.node .nil 456867736952 Threshold.JCode.j_pmx.link
  .nil)) 456867737142 Threshold.JCode.j_pn6.link
  (.node (.node .nil 456867737187 Threshold.JCode.j_pnc.link
  .nil) 456867737200 Threshold.JCode.j_pnp.link
  (.node .nil 456867737448 Threshold.JCode.j_poh.link
  .nil))) 456867737463 Threshold.JCode.j_pow.link
  (.node (.node (.node .nil 456867738471 Threshold.JCode.j_psg.link
  .nil) 456867738481 Threshold.JCode.j_psq.link
  (.node .nil 456867738484 Threshold.JCode.j_pst.link
  .nil)) 456867738724 Threshold.JCode.j_ptd.link
  (.node (.node .nil 456867738739 Threshold.JCode.j_pts.link
  .nil) 456867738990 Threshold.JCode.j_pun.link
  (.node .nil 456867738992 Threshold.JCode.j_pup.link
  .nil))))) 456867739746 Threshold.JCode.j_pxb.link
  (.node (.node (.node (.node (.node .nil 456867865956 Threshold.JCode.j_red.link
  .nil) 456867866735 Threshold.JCode.j_rho.link
  (.node .nil 456867868535 Threshold.JCode.j_row.link
  .nil)) 456867870062 Threshold.JCode.j_run.link
  (.node (.node .nil 456867930489 Threshold.JCode.j_say.link
  .nil) 456867931508 Threshold.JCode.j_set.link
  (.node .nil 456867932014 Threshold.JCode.j_sgn.link
  .nil))) 456867932536 Threshold.JCode.j_six.link
  (.node (.node (.node .nil 456867935283 Threshold.JCode.j_st3.link
  .nil) 456867935284 Threshold.JCode.j_st4.link
  (.node .nil 456867935288 Threshold.JCode.j_st8.link
  .nil)) 456867935586 Threshold.JCode.j_sub.link
  (.node (.node .nil 456867935597 Threshold.JCode.j_sum.link
  .nil) 456867936621 Threshold.JCode.j_sym.link
  (.node .nil 456867996007 Threshold.JCode.j_tag.link
  .nil)))) 456867997029 Threshold.JCode.j_tee.link
  (.node (.node (.node (.node .nil 456867998053 Threshold.JCode.j_tie.link
  .nil) 456868065395 Threshold.JCode.j_ups.link
  (.node .nil 456868132208 Threshold.JCode.j_vup.link
  .nil)) 495672977012 Threshold.Code.shift.link
  (.node (.node .nil 508474388601 Threshold.Code.vcopy.link
  .nil) 508524916589 Threshold.Code.vfrom.link
  (.node .nil 512869295470 Threshold.Code.widen.link
  .nil))) 111568023285348 Threshold.Code.extend.link
  (.node (.node (.node .nil 116957888340837 Threshold.JCode.j_acce.link
  .nil) 116957888406579 Threshold.JCode.j_add3.link
  (.node .nil 116957888406647 Threshold.JCode.j_addw.link
  .nil)) 116957889524847 Threshold.JCode.j_auto.link
  (.node (.node .nil 116957889720441 Threshold.JCode.j_axpy.link
  .nil) 116957905514102 Threshold.JCode.j_binv.link
  (.node .nil 116957905515635 Threshold.JCode.j_bits.link
  .nil))))))) 116957906301550 Threshold.JCode.j_burn.link
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 116957921767539 Threshold.JCode.j_caps.link
  .nil) 116957921962358 Threshold.JCode.j_cdiv.link
  .nil) 116957922157935 Threshold.JCode.j_cgeo.link
  (.node .nil 116957922413360 Threshold.JCode.j_ckK0.link
  .nil)) 116957922414640 Threshold.JCode.j_ckP0.link
  (.node (.node .nil 116957922681957 Threshold.JCode.j_code.link
  .nil) 116957922683246 Threshold.JCode.j_coin.link
  (.node .nil 116957922684258 Threshold.JCode.j_comb.link
  .nil))) 116957922684534 Threshold.JCode.j_conv.link
  (.node (.node (.node .nil 116957922685049 Threshold.JCode.j_copy.link
  .nil) 116957922685541 Threshold.JCode.j_core.link
  (.node .nil 116957922944359 Threshold.JCode.j_cseg.link
  .nil)) 116957922948450 Threshold.JCode.j_csub.link
  (.node (.node .nil 116957938806377 Threshold.JCode.j_deni.link
  .nil) 116957938806387 Threshold.JCode.j_dens.link
  (.node .nil 116957939463217 Threshold.JCode.j_dot1.link
  .nil)))) 116957939463276 Threshold.JCode.j_dotl.link
  (.node (.node (.node (.node .nil 116957939655031 Threshold.JCode.j_draw.link
  .nil) 116957955518324 Threshold.JCode.j_edot.link
  (.node .nil 116957955845750 Threshold.JCode.j_einv.link
  .nil)) 116957955973492 Threshold.JCode.j_ekat.link
  (.node (.node .nil 116957956109676 Threshold.JCode.j_emul.link
  .nil) 116957956304759 Threshold.JCode.j_epow.link
  (.node .nil 116957956695406 Threshold.JCode.j_even.link
  .nil))) 116957972622437 Threshold.JCode.j_file.link
  (.node (.node (.node .nil 116957972624499 Threshold.JCode.j_fits.link
  .nil) 116957972816244 Threshold.JCode.j_flat.link
  (.node .nil 116957973017197 Threshold.JCode.j_form.link
  .nil)) 116957989658996 Threshold.JCode.j_gmat.link
  (.node (.node .nil 116957989664108 Threshold.JCode.j_gmul.link
  .nil) 116958005650535 Threshold.JCode.j_hadg.link
  (.node .nil 116958005653092 Threshold.JCode.j_hand.link
  .nil))))) 116958006175592 Threshold.JCode.j_high.link
  (.node (.node (.node (.node (.node (.node .nil 116958006570084 Threshold.JCode.j_hold.link
  .nil) 116958023349345 Threshold.JCode.j_iota.link
  .nil) 116958056249652 Threshold.JCode.j_key4.link
  (.node .nil 116958056249653 Threshold.JCode.j_key5.link
  .nil)) 116958056249654 Threshold.JCode.j_key6.link
  (.node (.node .nil 116958056249683 Threshold.JCode.j_keyS.link
  .nil) 116958056249715 Threshold.JCode.j_keys.link
  (.node .nil 116958056375663 Threshold.JCode.j_kgeo.link
  .nil))) 116958057162087 Threshold.JCode.j_kseg.link
  (.node (.node (.node .nil 116958072760169 Threshold.JCode.j_lagi.link
  .nil) 116958072760178 Threshold.JCode.j_lagr.link
  (.node .nil 116958072764722 Threshold.JCode.j_lay2.link
  .nil)) 116958072764723 Threshold.JCode.j_lay3.link
  (.node (.node .nil 116958073022068 Threshold.JCode.j_left.link
  .nil) 116958073024112 Threshold.JCode.j_lenp.link
  (.node .nil 116958073287540 Threshold.JCode.j_list.link
  .nil)))) 116958073676132 Threshold.JCode.j_load.link
  (.node (.node (.node (.node .nil 116958073679463 Threshold.JCode.j_long.link
  .nil) 116958073940327 Threshold.JCode.j_lsig.link
  (.node .nil 116958089540709 Threshold.JCode.j_mate.link
  .nil)) 116958090063461 Threshold.JCode.j_mine.link
  (.node (.node .nil 116958090066034 Threshold.JCode.j_mixr.link
  .nil) 116958090066037 Threshold.JCode.j_mixu.link
  (.node .nil 116958090456692 Threshold.JCode.j_mont.link
  .nil))) 116958090458725 Threshold.JCode.j_move.link
  (.node (.node (.node .nil 116958106316133 Threshold.JCode.j_name.link
  .nil) 116958107234925 Threshold.JCode.j_norm.link
  (.node .nil 116958107626867 Threshold.JCode.j_nums.link
  .nil)) 116958123287660 Threshold.JCode.j_oddl.link
  (.node (.node .nil 116958123419211 Threshold.JCode.j_offK.link
  .nil) 116958124074350 Threshold.JCode.j_open.link
  (.node .nil 116958139868011 Threshold.JCode.j_pack.link
  .nil)))))) 116958139868279 Threshold.JCode.j_padw.link
  (.node (.node (.node (.node (.node (.node (.node .nil 116958139869554 Threshold.JCode.j_pair.link
  .nil) 116958139872115 Threshold.JCode.j_pass.link
  .nil) 116958140001648 Threshold.JCode.j_pcmp.link
  (.node .nil 116958140001908 Threshold.JCode.j_pcnt.link
  .nil)) 116958140002162 Threshold.JCode.j_pcor.link
  (.node (.node .nil 116958140135540 Threshold.JCode.j_pext.link
  .nil) 116958140261748 Threshold.JCode.j_pget.link
  (.node .nil 116958140326260 Threshold.JCode.j_phat.link
  .nil))) 116958140392299 Threshold.JCode.j_pick.link
  (.node (.node (.node .nil 116958140526438 Threshold.JCode.j_pkof.link
  .nil) 116958140588398 Threshold.JCode.j_plan.link
  (.node .nil 116958140593523 Threshold.JCode.j_plus.link
  .nil)) 116958140655992 Threshold.JCode.j_pmix.link
  (.node (.node .nil 116958140786278 Threshold.JCode.j_poff.link
  .nil) 116958140789620 Threshold.JCode.j_post.link
  (.node .nil 116958140790132 Threshold.JCode.j_pout.link
  .nil)))) 116958140850546 Threshold.JCode.j_ppar.link
  (.node (.node (.node (.node .nil 116958140855668 Threshold.JCode.j_pput.link
  .nil) 116958140982643 Threshold.JCode.j_pres.link
  (.node .nil 116958140982644 Threshold.JCode.j_pret.link
  .nil)) 116958141048167 Threshold.JCode.j_pseg.link
  (.node (.node .nil 116958141051491 Threshold.JCode.j_psrc.link
  .nil) 116958141116275 Threshold.JCode.j_ptos.link
  (.node .nil 116958173425259 Threshold.JCode.j_rank.link
  .nil))) 116958173684068 Threshold.JCode.j_read.link
  (.node (.node (.node .nil 116958173684835 Threshold.JCode.j_redc.link
  .nil) 116958173684848 Threshold.JCode.j_redp.link
  (.node .nil 116958173684849 Threshold.JCode.j_redq.link
  .nil)) 116958173688692 Threshold.JCode.j_rest.link
  (.node (.node .nil 116958174343021 Threshold.JCode.j_room.link
  .nil) 116958174345067 Threshold.JCode.j_rowk.link
  (.node .nil 116958174345072 Threshold.JCode.j_rowp.link
  .nil))))) 116958174345073 Threshold.JCode.j_rowq.link
  (.node (.node (.node (.node (.node .nil 116958174345075 Threshold.JCode.j_rows.link
  .nil) 116958190202213 Threshold.JCode.j_same.link
  (.node .nil 116958190461292 Threshold.JCode.j_seal.link
  .nil)) 116958190462308 Threshold.JCode.j_seed.link
  (.node (.node .nil 116958190464612 Threshold.JCode.j_send.link
  .nil) 116958190729829 Threshold.JCode.j_size.link
  (.node .nil 116958191445360 Threshold.JCode.j_step.link
  .nil))) 116958191447920 Threshold.JCode.j_stop.link
  (.node (.node (.node .nil 116958191448685 Threshold.JCode.j_strm.link
  .nil) 116958206976563 Threshold.JCode.j_tab3.link
  (.node .nil 116958206977907 Threshold.JCode.j_tags.link
  .nil)) 116958206978412 Threshold.JCode.j_tail.link
  (.node (.node .nil 116958206980971 Threshold.JCode.j_task.link
  .nil) 116958207897451 Threshold.JCode.j_took.link
  (.node .nil 116958208092525 Threshold.JCode.j_trim.link
  .nil)))) 116958208291438 Threshold.JCode.j_turn.link
  (.node (.node (.node (.node .nil 116958208420206 Threshold.JCode.j_twin.link
  .nil) 116958240531556 Threshold.JCode.j_vadd.link
  (.node .nil 116958241056119 Threshold.JCode.j_view.link
  .nil)) 116958241715554 Threshold.JCode.j_vsub.link
  (.node (.node .nil 116958241775975 Threshold.JCode.j_vtag.link
  .nil) 116958257508212 Threshold.JCode.j_wdot.link
  (.node .nil 116958257833061 Threshold.JCode.j_wide.link
  .nil))) 116958258094452 Threshold.JCode.j_wmat.link
  (.node (.node (.node .nil 116958258099564 Threshold.JCode.j_wmul.link
  .nil) 116958307906159 Threshold.JCode.j_zero.link
  (.node .nil 118083370839915 Threshold.KCode.kem_ok.link
  .nil)) 119225631126322 Threshold.Code.load32.link
  (.node (.node .nil 119225631127092 Threshold.Code.load64.link
  .nil) 121364810985335 Threshold.Code.narrow.link
  (.node .nil 123610792682867 Threshold.Code.places.link
  .nil)))))))) 125779902887028 Threshold.Code.rejntt.link
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 129117192282987 Threshold.Code.unpack.link
  .nil) 28561396714071105 Threshold.Code.expandA.link
  .nil) 29941219483346277 Threshold.JCode.j_agree.link
  (.node .nil 29941219717310836 Threshold.JCode.j_audit.link
  .nil)) 29941219750668660 Threshold.JCode.j_await.link
  (.node (.node .nil 29941223744042350 Threshold.JCode.j_begun.link
  .nil) 29941223811605619 Threshold.JCode.j_binds.link
  (.node .nil 29941223861612132 Threshold.JCode.j_blind.link
  .nil))) 29941223912730212 Threshold.JCode.j_bound.link
  (.node (.node (.node .nil 29941224080434547 Threshold.JCode.j_bytes.link
  .nil) 29941227972355187 Threshold.JCode.j_cands.link
  (.node .nil 29941228088945006 Threshold.JCode.j_chain.link
  .nil)) 29941228173751909 Threshold.JCode.j_cmove.link
  (.node (.node .nil 29941228206646899 Threshold.JCode.j_coefs.link
  .nil) 29941228207170167 Threshold.JCode.j_combw.link
  (.node .nil 29941228207173483 Threshold.JCode.j_comok.link
  .nil)))) 29941228207697524 Threshold.JCode.j_count.link
  (.node (.node (.node (.node .nil 29941228207760754 Threshold.JCode.j_cover.link
  .nil) 29941232333581428 Threshold.JCode.j_dealt.link
  (.node .nil 29941232551688046 Threshold.JCode.j_drawn.link
  .nil)) 29941236763684468 Threshold.JCode.j_emont.link
  (.node (.node .nil 29941236779808884 Threshold.JCode.j_enext.link
  .nil) 29941236780790393 Threshold.JCode.j_entry.link
  (.node .nil 29941236846654309 Threshold.JCode.j_erase.link
  .nil))) 29941236913761329 Threshold.JCode.j_eval1.link
  (.node (.node (.node .nil 29941236948558196 Threshold.JCode.j_extat.link
  .nil) 29941241092006961 Threshold.JCode.j_fold1.link
  (.node .nil 29941241092006962 Threshold.JCode.j_fold2.link
  .nil)) 29941241092402481 Threshold.JCode.j_form1.link
  (.node (.node .nil 29941241092402483 Threshold.JCode.j_form3.link
  .nil) 29941241092402550 Threshold.JCode.j_formv.link
  (.node .nil 29941241092402551 Threshold.JCode.j_formw.link
  .nil))))) 29941241141883752 Threshold.JCode.j_fresh.link
  (.node (.node (.node (.node (.node (.node .nil 29941245152686963 Threshold.JCode.j_gauss.link
  .nil) 29941258372015973 Threshold.JCode.j_judge.link
  .nil) 29941262399910193 Threshold.JCode.j_key11.link
  (.node .nil 29941262399910194 Threshold.JCode.j_key12.link
  .nil)) 29941262399910198 Threshold.JCode.j_key16.link
  (.node (.node .nil 29941262399923556 Threshold.JCode.j_keyed.link
  .nil) 29941262399924590 Threshold.JCode.j_keyin.link
  (.node .nil 29941262466703732 Threshold.JCode.j_kitat.link
  .nil))) 29941262533490277 Threshold.JCode.j_kmove.link
  (.node (.node (.node .nil 29941266627061107 Threshold.JCode.j_lanes.link
  .nil) 29941266693321588 Threshold.JCode.j_least.link
  (.node .nil 29941266694501200 Threshold.JCode.j_lessP.link
  .nil)) 29941266694501206 Threshold.JCode.j_lessV.link
  (.node (.node .nil 29941266861942641 Threshold.JCode.j_longq.link
  .nil) 29941271056901476 Threshold.JCode.j_mixed.link
  (.node .nil 29941271156913264 Threshold.JCode.j_montp.link
  .nil)))) 29941271156913271 Threshold.JCode.j_montw.link
  (.node (.node (.node (.node .nil 29941271157433716 Threshold.JCode.j_movet.link
  .nil) 29941275284763723 Threshold.JCode.j_nextK.link
  (.node .nil 29941275284763730 Threshold.JCode.j_nextR.link
  .nil)) 29941275552478053 Threshold.JCode.j_numse.link
  (.node (.node .nil 29941279746975086 Threshold.JCode.j_oopen.link
  .nil) 29941279829878643 Threshold.JCode.j_otags.link
  (.node .nil 29941283806210935 Threshold.JCode.j_packw.link
  .nil))) 29941283806605939 Threshold.JCode.j_pairs.link
  (.node (.node (.node .nil 29941283807196275 Threshold.JCode.j_parts.link
  .nil) 29941283822855019 Threshold.JCode.j_pback.link
  (.node .nil 29941283823383667 Threshold.JCode.j_pbits.link
  .nil)) 29941283839896684 Threshold.JCode.j_pcell.link
  (.node (.node .nil 29941283840553586 Threshold.JCode.j_pcorr.link
  .nil) 29941283856671084 Threshold.JCode.j_pdeal.link
  (.node .nil 29941283856936307 Threshold.JCode.j_pdims.link
  .nil)))))) 29941283857329765 Threshold.JCode.j_pdone.link
  (.node (.node (.node (.node (.node (.node (.node .nil 29941283873452659 Threshold.JCode.j_peers.link
  .nil) 29941283890490476 Threshold.JCode.j_pfill.link
  .nil) 29941283890885229 Threshold.JCode.j_pform.link
  (.node .nil 29941283940428659 Threshold.JCode.j_picks.link
  .nil)) 29941283940557669 Threshold.JCode.j_piece.link
  (.node (.node .nil 29941283990629963 Threshold.JCode.j_planK.link
  .nil) 29941283990631284 Threshold.JCode.j_plast.link
  (.node .nil 29941283991545652 Threshold.JCode.j_plog4.link
  .nil))) 29941283991545653 Threshold.JCode.j_plog5.link
  (.node (.node (.node .nil 29941283991545654 Threshold.JCode.j_plog6.link
  .nil) 29941283991545717 Threshold.JCode.j_plogu.link
  (.node .nil 29941284007408491 Threshold.JCode.j_pmask.link
  .nil)) 29941284007934069 Threshold.JCode.j_pmixu.link
  (.node (.node .nil 29941284008326757 Threshold.JCode.j_pmove.link
  .nil) 29941284024449140 Threshold.JCode.j_pnext.link
  (.node .nil 29941284024708709 Threshold.JCode.j_pnine.link
  .nil)))) 29941284025296244 Threshold.JCode.j_pnret.link
  (.node (.node (.node (.node .nil 29941284025365869 Threshold.JCode.j_pnsum.link
  .nil) 29941284041942382 Threshold.JCode.j_popen.link
  (.node .nil 29941284058456430 Threshold.JCode.j_pplan.link
  .nil)) 29941284058655865 Threshold.JCode.j_ppoly.link
  (.node (.node .nil 29941284091553651 Threshold.JCode.j_pregs.link
  .nil) 29941284092213107 Threshold.JCode.j_prows.link
  (.node .nil 29941284108198260 Threshold.JCode.j_pscat.link
  .nil))) 29941284108592229 Threshold.JCode.j_pside.link
  (.node (.node (.node .nil 29941284108597861 Threshold.JCode.j_psize.link
  .nil) 29941284109380979 Threshold.JCode.j_psums.link
  (.node .nil 29941284109380981 Threshold.JCode.j_psumu.link
  .nil)) 29941284142855732 Threshold.JCode.j_put64.link
  (.node (.node .nil 29941284176164194 Threshold.JCode.j_pwpub.link
  .nil) 29941284176360813 Threshold.JCode.j_pwsum.link
  (.node .nil 29941292463121529 Threshold.JCode.j_ready.link
  .nil))))) 29941292463777145 Threshold.JCode.j_rekey.link
  (.node (.node (.node (.node (.node .nil 29941292464302132 Threshold.JCode.j_resh4.link
  .nil) 29941292464302134 Threshold.JCode.j_resh6.link
  (.node .nil 29941292464302135 Threshold.JCode.j_resh7.link
  .nil)) 29941292530624628 Threshold.JCode.j_right.link
  (.node (.node .nil 29941292631815283 Threshold.JCode.j_roots.link
  .nil) 29941292632206948 Threshold.JCode.j_round.link
  (.node .nil 29941296758940787 Threshold.JCode.j_sends.link
  .nil))) 29941296808945268 Threshold.JCode.j_shift.link
  (.node (.node (.node .nil 29941296809342839 Threshold.JCode.j_showw.link
  .nil) 29941296825593459 Threshold.JCode.j_signs.link
  (.node .nil 29941296826836299 Threshold.JCode.j_sizeK.link
  .nil)) 29941296876450865 Threshold.JCode.j_slot1.link
  (.node (.node .nil 29941296876450931 Threshold.JCode.j_slots.link
  .nil) 29941296942902900 Threshold.JCode.j_spent.link
  (.node .nil 29941296943360372 Threshold.JCode.j_split.link
  .nil)))) 29941297010012211 Threshold.JCode.j_step3.link
  (.node (.node (.node (.node .nil 29941297010012240 Threshold.JCode.j_stepP.link
  .nil) 29941297010012246 Threshold.JCode.j_stepV.link
  (.node .nil 29941297027314545 Threshold.JCode.j_sumsq.link
  .nil)) 29941301054172513 Threshold.JCode.j_terma.link
  (.node (.node .nil 29941301054172514 Threshold.JCode.j_termb.link
  .nil) 29941301054239859 Threshold.JCode.j_tests.link
  (.node .nil 29941309778128500 Threshold.JCode.j_vmont.link
  .nil))) 29941314005263726 Threshold.JCode.j_widen.link
  (.node (.node (.node .nil 29941314089220212 Threshold.JCode.j_wnext.link
  .nil) 29941314156590181 Threshold.JCode.j_write.link
  (.node .nil 30229342934099044 Threshold.KCode.kem_add.link
  .nil)) 30229342934295907 Threshold.KCode.kem_dec.link
  (.node (.node .nil 30229342934298484 Threshold.KCode.kem_dot.link
  .nil) 30229342934363747 Threshold.KCode.kem_enc.link
  (.node .nil 30229342934492526 Threshold.KCode.kem_gen.link
  .nil))))))) 30229342934955124 Threshold.KCode.kem_ntt.link
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 30229342935213412 Threshold.KCode.kem_red.link
  .nil) 30229342935279713 Threshold.KCode.kem_sha.link
  .nil) 30229342935283042 Threshold.KCode.kem_sub.link
  (.node .nil 31356312623608947 Threshold.Code.offsets.link
  .nil)) 32497644331152178 Threshold.Code.store32.link
  (.node (.node .nil 7022083123464793189 Threshold.Code.assemble.link
  .nil) 7664952166279246434 Threshold.JCode.j_absorb.link
  (.node .nil 7664952174768125043 Threshold.JCode.j_admits.link
  .nil))) 7664952247632159095 Threshold.JCode.j_audraw.link
  (.node (.node (.node .nil 7664954390770108792 Threshold.JCode.j_chalIx.link
  .nil) 7664954390836636531 Threshold.JCode.j_checks.link
  (.node .nil 7664954407949790513 Threshold.JCode.j_claim1.link
  .nil)) 7664954407949790514 Threshold.JCode.j_claim2.link
  (.node (.node .nil 7664954421020028270 Threshold.JCode.j_column.link
  .nil) 7664955477396834670 Threshold.JCode.j_dealIn.link
  (.node .nil 7664955494677181555 Threshold.JCode.j_digits.link
  .nil)))) 7664955494895215986 Threshold.JCode.j_dither.link
  (.node (.node (.node (.node .nil 7664956581338051444 Threshold.JCode.j_efirst.link
  .nil) 7664957693785040242 Threshold.JCode.j_filter.link
  (.node .nil 7664957693885641803 Threshold.JCode.j_firstK.link
  .nil)) 7664958759070360946 Threshold.JCode.j_gather.link
  (.node (.node .nil 7664963174378201456 Threshold.JCode.j_keyCap.link
  .nil) 7664963174378463597 Threshold.JCode.j_keyGam.link
  (.node .nil 7664963174378993012 Threshold.JCode.j_keyOut.link
  .nil))) 7664963174379251047 Threshold.JCode.j_keySeg.link
  (.node (.node (.node .nil 7664963174381414757 Threshold.JCode.j_keytie.link
  .nil) 7664964290972247396 Threshold.JCode.j_listed.link
  (.node .nil 7664964316439012708 Threshold.JCode.j_loaded.link
  .nil)) 7664965356123546980 Threshold.JCode.j_masked.link
  (.node (.node .nil 7664966455618858871 Threshold.JCode.j_narrow.link
  .nil) 7664966472899523688 Threshold.JCode.j_nextth.link
  (.node .nil 7664966532709311603 Threshold.JCode.j_nseeds.link
  .nil))))) 7664967567780634978 Threshold.JCode.j_oddtab.link
  (.node (.node (.node (.node (.node .nil 7664967619336627556 Threshold.JCode.j_opened.link
  .nil) 7664968654640999795 Threshold.JCode.j_params.link
  (.node .nil 7664968654658954611 Threshold.JCode.j_passes.link
  .nil)) 7664968663181127283 Threshold.JCode.j_pcoins.link
  (.node (.node .nil 7664968675965956980 Threshold.JCode.j_pfirst.link
  .nil) 7664968701600556403 Threshold.JCode.j_places.link
  (.node .nil 7664968714620400755 Threshold.JCode.j_points.link
  .nil))) 7664968714854691443 Threshold.JCode.j_powers.link
  (.node (.node (.node .nil 7664968719015901560 Threshold.JCode.j_ppolyx.link
  .nil) 7664968731984228400 Threshold.JCode.j_pstep0.link
  (.node .nil 7664968731984228401 Threshold.JCode.j_pstep1.link
  .nil)) 7664968731984228462 Threshold.JCode.j_pstepn.link
  (.node (.node .nil 7664968748979479863 Threshold.JCode.j_pwide7.link
  .nil) 7664968748979479864 Threshold.JCode.j_pwide8.link
  (.node .nil 7664970870878990958 Threshold.JCode.j_return.link
  .nil)))) 7664970870911492460 Threshold.JCode.j_reveal.link
  (.node (.node (.node (.node .nil 7664970913744712561 Threshold.JCode.j_rootsq.link
  .nil) 7664970913844978737 Threshold.JCode.j_round1.link
  (.node .nil 7664970913878865261 Threshold.JCode.j_rowsum.link
  .nil)) 7664971961716598131 Threshold.JCode.j_scores.link
  (.node (.node .nil 7664971970105011812 Threshold.JCode.j_second.link
  .nil) 7664971970137843044 Threshold.JCode.j_seeded.link
  (.node .nil 7664971982956553587 Threshold.JCode.j_shares.link
  .nil))) 7664972000371437684 Threshold.JCode.j_slotpt.link
  (.node (.node (.node .nil 7664972017600651620 Threshold.JCode.j_spread.link
  .nil) 7664972034496164979 Threshold.JCode.j_starts.link
  (.node .nil 7664973052687902068 Threshold.JCode.j_target.link
  .nil)) 7664974207933964644 Threshold.JCode.j_unload.link
  (.node (.node .nil 7664974208000156523 Threshold.JCode.j_unpack.link
  .nil) 7664975328768519269 Threshold.JCode.j_vscale.link
  (.node .nil 7738700813193404262 Threshold.Lang.Kp.keccak_f
  .nil)))))) 7738711791163897186 Threshold.KCode.kem_csub.link
  (.node (.node (.node (.node (.node (.node (.node .nil 7738711791264232564 Threshold.KCode.kem_intt.link
  .nil) 1962228320785860359533 Threshold.JCode.j_cellsum.link
  .nil) 1962228602213590066790 Threshold.JCode.j_dealOff.link
  (.node .nil 1962228602213590070644 Threshold.JCode.j_dealOut.link
  .nil)) 1962228602213591511667 Threshold.JCode.j_dealers.link
  (.node (.node .nil 1962228893592326599536 Threshold.JCode.j_encResp.link
  .nil) 1962230572640870822509 Threshold.JCode.j_keyForm.link
  (.node .nil 1962230572640904375396 Threshold.JCode.j_keyHold.link
  .nil))) 1962230572640970830707 Threshold.JCode.j_keyLess.link
  (.node (.node (.node .nil 1962230572641038197611 Threshold.JCode.j_keyPick.link
  .nil) 1962230572641089250672 Threshold.JCode.j_keyStep.link
  (.node .nil 1962230572641105897840 Threshold.JCode.j_keyTrip.link
  .nil)) 1962230572641138338931 Threshold.JCode.j_keyVals.link
  (.node (.node .nil 1962231699559439234163 Threshold.JCode.j_offsets.link
  .nil) 1962231975549726319993 Threshold.JCode.j_pairkey.link
  (.node .nil 1962231988709522894447 Threshold.JCode.j_pmaskno.link
  .nil)))) 1962231995340868250725 Threshold.JCode.j_psingle.link
  (.node (.node (.node (.node .nil 1962232542871738218085 Threshold.JCode.j_receive.link
  .nil) 1962232560511186072173 Threshold.JCode.j_runform.link
  (.node .nil 1962232560511269304691 Threshold.JCode.j_runkeys.link
  .nil)) 1962232824355288544371 Threshold.JCode.j_seedpts.link
  (.node (.node .nil 1962232824363962231156 Threshold.JCode.j_seginit.link
  .nil) 1962232827671037109604 Threshold.JCode.j_shifted.link
  (.node .nil 1962232832095088304482 Threshold.JCode.j_slottab.link
  .nil))) 1962232837618097350003 Threshold.JCode.j_squares.link
  (.node (.node (.node .nil 1962232841934739698539 Threshold.JCode.j_submask.link
  .nil) 1962232846379847216243 Threshold.JCode.j_symbols.link
  (.node .nil 1962233397248040070007 Threshold.JCode.j_unpackw.link
  .nil)) 1962233397261110310003 Threshold.JCode.j_unslots.link
  (.node (.node .nil 1962233668836052788084 Threshold.JCode.j_verdict.link
  .nil) 1962233950272425063539 Threshold.JCode.j_weights.link
  (.node .nil 1981110218585134429029 Threshold.KCode.kem_noise.link
  .nil))))) 502330522166679108024179 Threshold.JCode.j_dealRows.link
  (.node (.node (.node (.node (.node .nil 502330523312404969710452 Threshold.JCode.j_distinct.link
  .nil) 502330596759635609481331 Threshold.JCode.j_encResps.link
  (.node .nil 502331026596050095797107 Threshold.JCode.j_keyCross.link
  .nil)) 502331026596105644765811 Threshold.JCode.j_keyPairs.link
  (.node (.node .nil 502331389692383234847341 Threshold.JCode.j_postform.link
  .nil) 502331533809744530206311 Threshold.JCode.j_rounding.link
  (.node .nil 502331603034953900586867 Threshold.JCode.j_seedrows.link
  .nil))) 507164215946756246955109 Threshold.KCode.kem_decode.link
  (.node (.node (.node .nil 507164215963231909342309 Threshold.KCode.kem_sample.link
  .nil) 507164215963248921568628 Threshold.KCode.kem_secret.link
  (.node .nil 544997626729381150351154 (hasher .shake128 2)
  .nil)) 544997626729385495519025 (hasher .shake256 1)
  (.node (.node .nil 544997626729385495519026 (hasher .shake256 2)
  .nil) 545146210335135408615282 Threshold.Lang.Kp.sponge_xor
  (.node .nil 545219998435105577201253 Threshold.Lang.Kp.store_lane
  .nil)))) 120228653768577673791430450 (hasher .cshake 2)
  (.node (.node (.node (.node .nil 120228653768577673791430451 (hasher .cshake 3)
  .nil) 120228653768577673791430452 (hasher .cshake 4)
  (.node .nil 120228653768577673791430453 (hasher .cshake 5)
  .nil)) 120228653768577673791430454 (hasher .cshake 6)
  (.node (.node .nil 120228653768577673791430455 (hasher .cshake 7)
  .nil) 128596798934750866247610995 Threshold.JCode.j_npartners.link
  (.node .nil 128596834752162397747441524 Threshold.JCode.j_partySlot.link
  .nil))) 129834039282369599272218740 Threshold.KCode.kem_decrypt.link
  (.node (.node (.node .nil 129834039282660969853579380 Threshold.KCode.kem_encrypt.link
  .nil) 139557429845794664504189284 Threshold.Lang.Kp.sponge_read
  (.node .nil 33237514056217385555825357683 Threshold.KCode.kem_compress.link
  .nil)) 35726702040523434117619085940 Threshold.Lang.Kp.sponge_start
  (.node (.node .nil 9146035722373999114242269082210 Threshold.Lang.Kp.sponge_absorb
  .nil) 2178253721192799757965837503656819 Threshold.KCode.kem_decompress.link
  (.node .nil 2341385144927743778329071561570917 Threshold.Lang.Kp.sponge_squeeze
  .nil)))))))))
def tableT : Tr Table :=
  (.node (.node (.node (.node (.node .nil 525688136051 Threshold.Code.zetas
  .nil) 116958023284293 Threshold.JCode.j_invE
  .nil) 116958056249684 Threshold.JCode.j_keyT
  (.node (.node .nil 116958141314132 Threshold.JCode.j_pwtT
  .nil) 116958174345044 Threshold.JCode.j_rowT
  .nil)) 29941228207498580 Threshold.JCode.j_coreT
  (.node (.node (.node .nil 29941283840947284 Threshold.JCode.j_pcutT
  .nil) 29941284008324692 Threshold.JCode.j_pmonT
  .nil) 29941284042388052 Threshold.JCode.j_pow2T
  (.node .nil 29941292732278081 Threshold.JCode.j_ruleA
  .nil))) 29941292732278094 Threshold.JCode.j_ruleN
  (.node (.node (.node (.node .nil 7664954390769921601 Threshold.JCode.j_chainA
  .nil) 7664968658651931988 Threshold.JCode.j_pbaseT
  .nil) 7664968663181127252 Threshold.JCode.j_pcoinT
  (.node .nil 7664973052537227369 Threshold.JCode.j_tailHi
  .nil)) 7664973052537228399 Threshold.JCode.j_tailLo
  (.node (.node (.node .nil 1981107408177511494243 Threshold.Lang.Kp.keccak_rc
  .nil) 1981110218636506980723 Threshold.KCode.kem_zetas
  .nil) 507164215950037769609587 Threshold.KCode.kem_gammas
  (.node .nil 30778535364755934235957752436 Threshold.Lang.Kp.cshake_start
  .nil))))
def costT : Tr Nat :=
  (.node (.node (.node (.node (.node (.node (.node .nil 1650551916 4
  .nil) 1784638258 134217728
  .nil) 1784638260 134217728
  (.node (.node .nil 1784639538 134217728
  .nil) 1784639540 134217728
  .nil)) 1784640634 256
  (.node (.node (.node .nil 422541290612 4
  .nil) 456866884427 134217728
  .nil) 456866884432 134217728
  (.node (.node .nil 456867275891 4
  .nil) 456867394098 128
  .nil))) 456867394099 384
  (.node (.node (.node (.node .nil 456867394101 2080
  .nil) 456867733860 16384
  .nil) 456867870062 178959489
  (.node (.node .nil 456867930489 128
  .nil) 456867935597 134217728
  .nil)) 456867996007 1
  (.node (.node (.node .nil 456867997029 1568
  .nil) 456867998053 32
  .nil) 116957921767539 256
  (.node (.node .nil 116957922684534 177281
  .nil) 116957939655031 64
  .nil)))) 116958005653092 110592
  (.node (.node (.node (.node (.node .nil 116958056249715 8192
  .nil) 116958124074350 259
  .nil) 116958139868279 134217728
  (.node (.node .nil 116958139872115 177281
  .nil) 116958140392299 160
  .nil)) 116958140789620 2080
  (.node (.node (.node .nil 116958190461292 525056
  .nil) 116958190464612 525056
  .nil) 116958191448685 64
  (.node (.node .nil 116958206977907 256
  .nil) 116958241056119 1
  .nil))) 116958241775975 1
  (.node (.node (.node (.node .nil 116958257833061 1344
  .nil) 28561396714071105 256
  .nil) 29941223811605619 960
  (.node (.node .nil 29941223912730212 1
  .nil) 29941228088945006 1344
  .nil)) 29941228207760754 524288
  (.node (.node (.node .nil 29941232333581428 113247168
  .nil) 29941232551688046 3
  .nil) 29941236779808884 178782208
  (.node (.node .nil 29941241092402481 525184
  .nil) 29941241092402483 254246
  .nil))))) 29941241092402551 256
  (.node (.node (.node (.node (.node (.node .nil 29941258372015973 178959747
  .nil) 29941271157433716 256
  .nil) 29941275284763723 178782208
  (.node (.node .nil 29941275284763730 113246208
  .nil) 29941279829878643 128
  .nil)) 29941283806605939 512
  (.node (.node (.node .nil 29941283807196275 12288
  .nil) 29941283856671084 16777216
  .nil) 29941283890490476 8388608
  (.node (.node .nil 29941283940428659 739
  .nil) 29941284024449140 134217728
  .nil))) 29941284109380981 134217728
  (.node (.node (.node (.node .nil 29941292463777145 832
  .nil) 29941292464302132 221184
  .nil) 29941296809342839 3932160
  (.node (.node .nil 29941297010012211 178782208
  .nil) 29941301054239859 739
  .nil)) 29941314156590181 256
  (.node (.node (.node .nil 7664952247632159095 5696
  .nil) 7664954390770108792 245760
  .nil) 7664954390836636531 256
  (.node (.node .nil 7664955477396834670 28311552
  .nil) 7664955494895215986 1344
  .nil)))) 7664956581338051444 113246208
  (.node (.node (.node (.node (.node .nil 7664957693885641803 113246208
  .nil) 7664963174381414757 1568
  .nil) 7664966472899523688 1
  (.node (.node .nil 7664968675965956980 67108864
  .nil) 7664968731984228400 9076736
  .nil)) 7664968731984228401 5696
  (.node (.node (.node .nil 7664968731984228462 134217728
  .nil) 7664970870911492460 3932160
  .nil) 7664971982956553587 113246208
  (.node (.node .nil 7664972017600651620 1696
  .nil) 7664974207933964644 128
  .nil))) 1962228602213590070644 28311552
  (.node (.node (.node (.node .nil 1962228893592326599536 49
  .nil) 1962230572641089250672 3932160
  .nil) 1962231975549726319993 2
  (.node (.node .nil 1962232542871738218085 1
  .nil) 1962232560511269304691 320
  .nil)) 1962232837618097350003 65536000
  (.node (.node (.node .nil 502330522166679108024179 8192
  .nil) 502330596759635609481331 294
  .nil) 502331533809744530206311 9076736
  (.node .nil 502331603034953900586867 4096
  .nil))))))
def levelMod : Nat := 20087
def levelBits : Nat := 49030483696534705304497811253620717350635098440296067707951621995264651882152916590755929907616051324526650065346657413001141671945960768007332196383039768505508701599107143736640199223809394178521057988239574818800271352714008446191166756813398161857485752276660294746613190302183325687299351130774989698502612637434882875831796309637509643895493990547670720265731586644245972727241363574863632902945515807071296556924153264487516310173152465357025597376689070624296367901893017730822350042021274930226261400525052774362642870174251751295377978460055132765201614924831385293742950915634752071869947859438339269138247916247341308190727653051483578550385246724054317314515947612547107797518724172974899887710246815097033400855483865363513909020191152013229467148929881457662458301606819763501129124452840692305504142269134228743076130790458498876077399552480675979021173860631801840943846622193089621313932860526815906323723251522552079342636377683544056176485363999879185113166119139439325977070563404587860062018809616850428514864269633707293853465189074734759077795653103239168519357304005620204240850172381682389145233562900320128993849958679763838502979477085084322778781357002558525426727543497671694085026528009089132841737372374805311659188026561805195596545468892006133763823731424892148814575192767445487801906532536041215065304062071616265642219059593665457724616684592518150870778636099889430318307324886933506787267284141017440765298954571086489463813480477172821707129960464583044864591026914945397274454422882872995964882515583409314923533772829097018678447738568526501881197751868938891304199378587635019329678908326775225951757623193677185993034542860270373962997244973814740704005478478727153011109893193488010680376471692607713921547521544921706026483139890722076476238289606720238848574316425177762315365025438500542333858366787038505459957835943988593185395687415815186773074649429469057879168000737221226551601497613962716731505287549866089334662069655260663920895954519724204632973458935989612258156946211915468800094255855721486335967963846119229108322876477221713078265139167248236175441708282103999356084479169153439839663298735997815360874349656918980805922725076968774159388389139140803472531392067147757285887337559869752510403601824152000393812986834389406156731813025435963137667200801583352496985835264558802605129940031411332162994077378039741586235198856093140128372265680351098257607761539163896440461689993769144787714390076447502363798793883451451405074059750727256263442069263923581028772794995278541997136053917238750497830286031129926365344563841537047611855494877030978643357766454218193762813319763269744555391632163587590409938137217168516040840817946679259503506225231623297528775926787781147720451701703655115329480516426458922803663541871776460590440858453716427037494168972161707604628473456416384401328807833951170465831760385535285503757977703976297515353975845127840187960871055847022763313667808538052209354713197718009527935862898569953119083101155272434648233736107364857685658845038259710303690836759336965343845100803361607270172329828871096860452595133273182314088375265983117464286312054329440736727442756537959606737574341833234568306861779205287914293959908361650624530835062297185244257861567835834847508266067048017084993598358587233221674733040390445953933600990636580213768607866896236748411248173344034636893246867931741198187967736636606351807166080280909004551917923867689754511239726747730149063163489831403868434608796519865323607912382152159479535561752248520257540218371618195604340619185168320083530056572970414122915916943500325055130898273535124758984071897693725333974589286955351657944581125582874084730265682018991077916461849289699716990192633968695303784764496956074023030152256999869365407066504791506235128735396100591750406813361795607495333456391336803390497348872567322284553840970207049521178023472190904596710229184307663073737177743744710252348421204944691970617100792144291053122335063141806157067602728866868377691669462095753601246400223223061922088549926710632183883910504685477787704204175234988930677887428027719597352569439290394413806328889821631043114155586307440346671331607136620858242039985211120271732675543005615533307975320334103486155244361720756893841052029946728677210543900824085742049573106182865626601260140793813612020937976554772884243227390213285158627992084196359069889673541255440704178020032813986344248884418252396091185158200272731644423200149113818330953245962813120579602464506210602335251183940336794729050360659737600755258868087692329626080301527152707288501158359190786169992087341818314082145601552651177633885935838542329208559300346795968963788792333582902612370845314772327173990364529094783925882652068025664011443428631649778635306175226559530525421755564793389669013175714613899245354899461467275634966393919876504559369962404134960557926232639827803639455637642224409083820908212329571324878494527419795728944160415565594726303188361703948666666570054391692184854655299248379553371056550606201729167230378299694117392316314803422191180178095580666824978643151261427319341791098353388667476241651098578948095277063170270582534853767111446902093451942556640528845774652933339974535806549385873645508773830998870052993887436916623130126967831122721386941970250503726570018895156532980133013505208089182857448721783162159330551688360562950773114292021592163289407138407919567167384076959061509855353597988056667270796462639265598699985201210568720815145660741125631661746395675364455308415305605813030374720379128645586924497985102551490381505965741976212234204103392770618028808679874852869643195514414960960579734136789327399071621177458914542360939941132867815926561305500457752117942776364889504837352052681286764045303168634666286789294293854474874271718571966417594029055685143803807402906850456618633709339455795547457361521503600991913256377454363172706153747649789641095140140711248215269243299986431982821886248751256185656826595139808127382385739096223954327663303416874527007948170025770367716036114130776936322653482031841697202043626967543938603261679656623803295773823886410776593815957208198831693000768586217242457466773602509089218208112136204371213042761493239955099219753296764088091484551183352610719471178455147717596984965665277480836928696808456487148003040194906897832132600432935596345320307969814928395708853510040694703237508692215226018290802941869042613764005034774680090667947801710100538472000975110160226941089223433519340688354016307104372101348571477525561572805183325932821117524695950371733236162482587782277127470733296751317695459260433344666217402012639617837065432286550057582883435499894078641527982706816987476321940850586266127460908040844538222062938647673029400763564122981190760893767905337286077166796866945706386824736269314892843511653525432190707656963725016224425794273406733898283168738210745487695256896720079324807886592482207908879950044292436660638050430423457111930259028172268891592107913882064179087722574979195877354399611041221761910951828236282744840136131155104884177103272366721234313657316288744190834340918112082367175799253679925853316958767165156473432812435615070524503487865981758893018156813613767877363334949100531463636049066861835527807964502879414472971874216069794638365507948345860832331728744585164359832264864166842632011619613877918129387259710280032901623372517717215650912332689727772090144339806883782935983980566789389426453366339574128568752389931680252039978719843282792103182637651595442441925721883704765885008282243780289499758965922339155536359292928014819831420861360752251681086626182007637042498073860871067503683313531768762114730715581443860706904572923236599344101541626647432844990155056919317706564861929661947141023029760077778860829585729726414703215136769814868876471544404684484609536621011140387216944345983802996522377068353078858854855954497350478378736732519002035680596016016619290664986350563629066755424032102938325615400762510625375076390743390100940385158949956842007095168923710842741991726211675499789824780233538385087395545892526645281003951757545314325172604096082778042337127215103433702560240369277023011884471412941446004979964957050810760369860458084087499876512043281370350944728730782535824864948318208623111713300300838184272723101097601427431962311305071956161877673356815349015038236412606086287343636769509508609606992944881656541521402982802610232217637981876913163672393178277983224573311843845793995556076024371759953856354093347781049038534392464998571195423235081382003021994324976155319250211992668501510868569751482557615203141961020053305118955859573697982057155106761324015717734463428670924078402795226909245273420627091578901329343283458112231046833039390015108063831319693275865764591349812003170785306658611147728672672116173855416831167764933017131424166886692893916250925585379042861667431851173375374877505708532125691940446749138515611979678814152108884164641139461710896834562075341461108746366512463522885908094471171447990731736413509285445501951606488474251321475667132943470767469495771881416876088711477603103195913397080567146847361581239098853018912209921795766218493093290497749174725180398723218636701226085234524787050176957821666838687790525958571708641355968883504318465091344500163643185251121715932404537236367508294310412745773980702073265337034869305561280531972177721353646543329419235389453055283804682994830435786688167578440610644371340623595929811397645523314332039669256979685562909570149586844537322329883240588528573834554414881514627757847777436029592720495187198641582917193944453780410438075506285941394090358878031042572337271977673017195805662836310684725870671068125465558418835202480891749165582111318778365356801615536999500426114802265150762267412002094879072548723416310948660868407888560491556148143426661371701418574165768593219744821115316769878599762696169241448653533048148670162918027265474617726949190483735581452611819894098138997577138195496912972306293049335374710068905837136319962935095320371817340551506117891005130338023898038701892195353193146411273269974144969196589684260789691794945310062992872600820359916726498309954116167620205283225908854162505914066127189940130227084773658681419240188124754935599182601678198016168721769561906079081826026068648394028065748270624763624937681925028991100004098808054777456003020567445687770612323107092859150881044369309196238639501140925323381047739449309785136569293548782167803787782846118939225810291691208317720177300166369418076240782365432732783977923857509154941394096073734245064163575082450677041812936315303050781971304450048916541020520807001026632545437613623272127357437871332839921264080598381855152015347023682706156206054354304217870894215736331150762197758064221281866416369488558633509274275961922777738456953388655584954299443616895443256848680618496927931205179475549949425433415078366627012324586132343180724450704656475530600233294653303858687915770852974599256854345864347393522186087473015776025461540128857941151630888846512941472828924617058320985295722179567905288825211275004626766209687833780114938185633632371858490374354123706321382234808088169667232100241795671679163366512051144122606235341343428990265609215291523371593990276339555405293838733712867762431670372821184307155295875237031972935799243432489183826972516929947937633166718725582294488068903400776856212513430119943956751694769683893219385125614781801579930955797452643001271406536377300491728447423339451566115172148129014592396219791025672861011827901616996257359356564709031576061006953209313796741905945652672319535600293148890303368417511737850559923942238991992255276934126916110234943214845224254643444374339991003210352562699756905061764519587390787839710700229030904402251725822302873328155804478665647938951161064525684139738445772501877489221527419674602256041560578211137550765608108700240745351828509209275657482706708152516348338921540057327767675569919635258435400092367304075695091219933981468751520999429414515449916066866323998064638584599131631180417484661331976143793823173819975686565453103104
end Threshold.JPf
