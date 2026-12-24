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
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 119225631126322 Threshold.Code.load32
  .nil) 119225631127092 Threshold.Code.load64
  (.node .nil 121364810985335 Threshold.Code.narrow
  .nil)) 123610792682867 Threshold.Code.places
  (.node (.node .nil 125779902887028 Threshold.Code.rejntt
  .nil) 129117192282987 Threshold.Code.unpack
  (.node .nil 28561396714071105 Threshold.Code.expandA
  .nil))) 29941219483346277 Threshold.JCode.j_agree
  (.node (.node (.node .nil 29941219717310836 Threshold.JCode.j_audit
  .nil) 29941219750668660 Threshold.JCode.j_await
  (.node .nil 29941223744042350 Threshold.JCode.j_begun
  .nil)) 29941223811605619 Threshold.JCode.j_binds
  (.node (.node .nil 29941223861612132 Threshold.JCode.j_blind
  .nil) 29941223912730212 Threshold.JCode.j_bound
  (.node .nil 29941224080434547 Threshold.JCode.j_bytes
  .nil)))) 29941227972355187 Threshold.JCode.j_cands
  (.node (.node (.node (.node .nil 29941228088945006 Threshold.JCode.j_chain
  .nil) 29941228173751909 Threshold.JCode.j_cmove
  (.node .nil 29941228206646899 Threshold.JCode.j_coefs
  .nil)) 29941228207170167 Threshold.JCode.j_combw
  (.node (.node .nil 29941228207173483 Threshold.JCode.j_comok
  .nil) 29941228207697524 Threshold.JCode.j_count
  (.node .nil 29941228207760754 Threshold.JCode.j_cover
  .nil))) 29941232333581428 Threshold.JCode.j_dealt
  (.node (.node (.node .nil 29941232551688046 Threshold.JCode.j_drawn
  .nil) 29941236763684468 Threshold.JCode.j_emont
  (.node .nil 29941236779808884 Threshold.JCode.j_enext
  .nil)) 29941236780790393 Threshold.JCode.j_entry
  (.node (.node .nil 29941236846654309 Threshold.JCode.j_erase
  .nil) 29941236913761329 Threshold.JCode.j_eval1
  (.node .nil 29941236948558196 Threshold.JCode.j_extat
  .nil))))) 29941241092006961 Threshold.JCode.j_fold1
  (.node (.node (.node (.node (.node .nil 29941241092006962 Threshold.JCode.j_fold2
  .nil) 29941241092402481 Threshold.JCode.j_form1
  (.node .nil 29941241092402483 Threshold.JCode.j_form3
  .nil)) 29941241092402550 Threshold.JCode.j_formv
  (.node (.node .nil 29941241092402551 Threshold.JCode.j_formw
  .nil) 29941241141883752 Threshold.JCode.j_fresh
  (.node .nil 29941245152686963 Threshold.JCode.j_gauss
  .nil))) 29941258372015973 Threshold.JCode.j_judge
  (.node (.node (.node .nil 29941262399910193 Threshold.JCode.j_key11
  .nil) 29941262399910194 Threshold.JCode.j_key12
  (.node .nil 29941262399910198 Threshold.JCode.j_key16
  .nil)) 29941262399923556 Threshold.JCode.j_keyed
  (.node (.node .nil 29941262399924590 Threshold.JCode.j_keyin
  .nil) 29941262466703732 Threshold.JCode.j_kitat
  (.node .nil 29941262533490277 Threshold.JCode.j_kmove
  .nil)))) 29941266627061107 Threshold.JCode.j_lanes
  (.node (.node (.node (.node .nil 29941266693321588 Threshold.JCode.j_least
  .nil) 29941266694501200 Threshold.JCode.j_lessP
  (.node .nil 29941266694501206 Threshold.JCode.j_lessV
  .nil)) 29941266861942641 Threshold.JCode.j_longq
  (.node (.node .nil 29941271056901476 Threshold.JCode.j_mixed
  .nil) 29941271156913264 Threshold.JCode.j_montp
  (.node .nil 29941271156913271 Threshold.JCode.j_montw
  .nil))) 29941271157433716 Threshold.JCode.j_movet
  (.node (.node (.node .nil 29941275284763723 Threshold.JCode.j_nextK
  .nil) 29941275284763730 Threshold.JCode.j_nextR
  (.node .nil 29941275552478053 Threshold.JCode.j_numse
  .nil)) 29941279746975086 Threshold.JCode.j_oopen
  (.node (.node .nil 29941279829878643 Threshold.JCode.j_otags
  .nil) 29941283806210935 Threshold.JCode.j_packw
  (.node .nil 29941283806605939 Threshold.JCode.j_pairs
  .nil)))))) 29941283807196275 Threshold.JCode.j_parts
  (.node (.node (.node (.node (.node (.node .nil 29941283822855019 Threshold.JCode.j_pback
  .nil) 29941283823383667 Threshold.JCode.j_pbits
  (.node .nil 29941283839896684 Threshold.JCode.j_pcell
  .nil)) 29941283840553586 Threshold.JCode.j_pcorr
  (.node (.node .nil 29941283856671084 Threshold.JCode.j_pdeal
  .nil) 29941283856936307 Threshold.JCode.j_pdims
  (.node .nil 29941283857329765 Threshold.JCode.j_pdone
  .nil))) 29941283873452659 Threshold.JCode.j_peers
  (.node (.node (.node .nil 29941283890490476 Threshold.JCode.j_pfill
  .nil) 29941283890885229 Threshold.JCode.j_pform
  (.node .nil 29941283940428659 Threshold.JCode.j_picks
  .nil)) 29941283940557669 Threshold.JCode.j_piece
  (.node (.node .nil 29941283990629963 Threshold.JCode.j_planK
  .nil) 29941283990631284 Threshold.JCode.j_plast
  (.node .nil 29941283991545652 Threshold.JCode.j_plog4
  .nil)))) 29941283991545653 Threshold.JCode.j_plog5
  (.node (.node (.node (.node .nil 29941283991545654 Threshold.JCode.j_plog6
  .nil) 29941283991545717 Threshold.JCode.j_plogu
  (.node .nil 29941284007408491 Threshold.JCode.j_pmask
  .nil)) 29941284007934069 Threshold.JCode.j_pmixu
  (.node (.node .nil 29941284008326757 Threshold.JCode.j_pmove
  .nil) 29941284024449140 Threshold.JCode.j_pnext
  (.node .nil 29941284024708709 Threshold.JCode.j_pnine
  .nil))) 29941284025296244 Threshold.JCode.j_pnret
  (.node (.node (.node .nil 29941284025365869 Threshold.JCode.j_pnsum
  .nil) 29941284041942382 Threshold.JCode.j_popen
  (.node .nil 29941284058456430 Threshold.JCode.j_pplan
  .nil)) 29941284058655865 Threshold.JCode.j_ppoly
  (.node (.node .nil 29941284091553651 Threshold.JCode.j_pregs
  .nil) 29941284092213107 Threshold.JCode.j_prows
  (.node .nil 29941284108198260 Threshold.JCode.j_pscat
  .nil))))) 29941284108592229 Threshold.JCode.j_pside
  (.node (.node (.node (.node (.node .nil 29941284108597861 Threshold.JCode.j_psize
  .nil) 29941284109380979 Threshold.JCode.j_psums
  (.node .nil 29941284109380981 Threshold.JCode.j_psumu
  .nil)) 29941284142855732 Threshold.JCode.j_put64
  (.node (.node .nil 29941284176164194 Threshold.JCode.j_pwpub
  .nil) 29941284176360813 Threshold.JCode.j_pwsum
  (.node .nil 29941292463121529 Threshold.JCode.j_ready
  .nil))) 29941292463777145 Threshold.JCode.j_rekey
  (.node (.node (.node .nil 29941292464302132 Threshold.JCode.j_resh4
  .nil) 29941292464302134 Threshold.JCode.j_resh6
  (.node .nil 29941292464302135 Threshold.JCode.j_resh7
  .nil)) 29941292530624628 Threshold.JCode.j_right
  (.node (.node .nil 29941292631815283 Threshold.JCode.j_roots
  .nil) 29941292632206948 Threshold.JCode.j_round
  (.node .nil 29941296758940787 Threshold.JCode.j_sends
  .nil)))) 29941296808945268 Threshold.JCode.j_shift
  (.node (.node (.node (.node .nil 29941296809342839 Threshold.JCode.j_showw
  .nil) 29941296825593459 Threshold.JCode.j_signs
  (.node .nil 29941296826836299 Threshold.JCode.j_sizeK
  .nil)) 29941296876450865 Threshold.JCode.j_slot1
  (.node (.node .nil 29941296876450931 Threshold.JCode.j_slots
  .nil) 29941296942902900 Threshold.JCode.j_spent
  (.node .nil 29941296943360372 Threshold.JCode.j_split
  .nil))) 29941297010012211 Threshold.JCode.j_step3
  (.node (.node (.node .nil 29941297010012240 Threshold.JCode.j_stepP
  .nil) 29941297010012246 Threshold.JCode.j_stepV
  (.node .nil 29941297027314545 Threshold.JCode.j_sumsq
  .nil)) 29941301054172513 Threshold.JCode.j_terma
  (.node (.node .nil 29941301054172514 Threshold.JCode.j_termb
  .nil) 29941301054239859 Threshold.JCode.j_tests
  (.node .nil 29941309778128500 Threshold.JCode.j_vmont
  .nil))))))) 29941314005263726 Threshold.JCode.j_widen
  (.node (.node (.node (.node (.node (.node (.node .nil 29941314089220212 Threshold.JCode.j_wnext
  .nil) 29941314156590181 Threshold.JCode.j_write
  (.node .nil 30229342934099044 Threshold.KCode.kem_add
  .nil)) 30229342934295907 Threshold.KCode.kem_dec
  (.node (.node .nil 30229342934298484 Threshold.KCode.kem_dot
  .nil) 30229342934363747 Threshold.KCode.kem_enc
  (.node .nil 30229342934492526 Threshold.KCode.kem_gen
  .nil))) 30229342934955124 Threshold.KCode.kem_ntt
  (.node (.node (.node .nil 30229342935213412 Threshold.KCode.kem_red
  .nil) 30229342935279713 Threshold.KCode.kem_sha
  (.node .nil 30229342935283042 Threshold.KCode.kem_sub
  .nil)) 31356312623608947 Threshold.Code.offsets
  (.node (.node .nil 32497644331152178 Threshold.Code.store32
  .nil) 7022083123464793189 Threshold.Code.assemble
  (.node .nil 7664952166279246434 Threshold.JCode.j_absorb
  .nil)))) 7664952174768125043 Threshold.JCode.j_admits
  (.node (.node (.node (.node .nil 7664952247632159095 Threshold.JCode.j_audraw
  .nil) 7664954390770108792 Threshold.JCode.j_chalIx
  (.node .nil 7664954390836636531 Threshold.JCode.j_checks
  .nil)) 7664954407949790513 Threshold.JCode.j_claim1
  (.node (.node .nil 7664954407949790514 Threshold.JCode.j_claim2
  .nil) 7664954421020028270 Threshold.JCode.j_column
  (.node .nil 7664955477396834670 Threshold.JCode.j_dealIn
  .nil))) 7664955494677181555 Threshold.JCode.j_digits
  (.node (.node (.node .nil 7664955494895215986 Threshold.JCode.j_dither
  .nil) 7664956581338051444 Threshold.JCode.j_efirst
  (.node .nil 7664957693785040242 Threshold.JCode.j_filter
  .nil)) 7664957693885641803 Threshold.JCode.j_firstK
  (.node (.node .nil 7664958759070360946 Threshold.JCode.j_gather
  .nil) 7664963174378201456 Threshold.JCode.j_keyCap
  (.node .nil 7664963174378463597 Threshold.JCode.j_keyGam
  .nil))))) 7664963174378993012 Threshold.JCode.j_keyOut
  (.node (.node (.node (.node (.node .nil 7664963174379251047 Threshold.JCode.j_keySeg
  .nil) 7664963174381414757 Threshold.JCode.j_keytie
  (.node .nil 7664964290972247396 Threshold.JCode.j_listed
  .nil)) 7664964316439012708 Threshold.JCode.j_loaded
  (.node (.node .nil 7664965356123546980 Threshold.JCode.j_masked
  .nil) 7664966455618858871 Threshold.JCode.j_narrow
  (.node .nil 7664966472899523688 Threshold.JCode.j_nextth
  .nil))) 7664966532709311603 Threshold.JCode.j_nseeds
  (.node (.node (.node .nil 7664967567780634978 Threshold.JCode.j_oddtab
  .nil) 7664967619336627556 Threshold.JCode.j_opened
  (.node .nil 7664968654640999795 Threshold.JCode.j_params
  .nil)) 7664968654658954611 Threshold.JCode.j_passes
  (.node (.node .nil 7664968663181127283 Threshold.JCode.j_pcoins
  .nil) 7664968675965956980 Threshold.JCode.j_pfirst
  (.node .nil 7664968701600556403 Threshold.JCode.j_places
  .nil)))) 7664968714620400755 Threshold.JCode.j_points
  (.node (.node (.node (.node .nil 7664968714854691443 Threshold.JCode.j_powers
  .nil) 7664968719015901560 Threshold.JCode.j_ppolyx
  (.node .nil 7664968731984228400 Threshold.JCode.j_pstep0
  .nil)) 7664968731984228401 Threshold.JCode.j_pstep1
  (.node (.node .nil 7664968731984228462 Threshold.JCode.j_pstepn
  .nil) 7664968748979479863 Threshold.JCode.j_pwide7
  (.node .nil 7664968748979479864 Threshold.JCode.j_pwide8
  .nil))) 7664970870878990958 Threshold.JCode.j_return
  (.node (.node (.node .nil 7664970870911492460 Threshold.JCode.j_reveal
  .nil) 7664970913744712561 Threshold.JCode.j_rootsq
  (.node .nil 7664970913844978737 Threshold.JCode.j_round1
  .nil)) 7664970913878865261 Threshold.JCode.j_rowsum
  (.node (.node .nil 7664971961716598131 Threshold.JCode.j_scores
  .nil) 7664971970105011812 Threshold.JCode.j_second
  (.node .nil 7664971970137843044 Threshold.JCode.j_seeded
  .nil)))))) 7664971982956553587 Threshold.JCode.j_shares
  (.node (.node (.node (.node (.node (.node .nil 7664972000371437684 Threshold.JCode.j_slotpt
  .nil) 7664972017600651620 Threshold.JCode.j_spread
  (.node .nil 7664972034496164979 Threshold.JCode.j_starts
  .nil)) 7664973052687902068 Threshold.JCode.j_target
  (.node (.node .nil 7664974207933964644 Threshold.JCode.j_unload
  .nil) 7664974208000156523 Threshold.JCode.j_unpack
  (.node .nil 7664975328768519269 Threshold.JCode.j_vscale
  .nil))) 7738700813193404262 Threshold.Lang.Kp.keccak_f
  (.node (.node (.node .nil 7738711791163897186 Threshold.KCode.kem_csub
  .nil) 7738711791264232564 Threshold.KCode.kem_intt
  (.node .nil 1962228320785860359533 Threshold.JCode.j_cellsum
  .nil)) 1962228602213590066790 Threshold.JCode.j_dealOff
  (.node (.node .nil 1962228602213590070644 Threshold.JCode.j_dealOut
  .nil) 1962228602213591511667 Threshold.JCode.j_dealers
  (.node .nil 1962228893592326599536 Threshold.JCode.j_encResp
  .nil)))) 1962230572640870822509 Threshold.JCode.j_keyForm
  (.node (.node (.node (.node .nil 1962230572640904375396 Threshold.JCode.j_keyHold
  .nil) 1962230572640970830707 Threshold.JCode.j_keyLess
  (.node .nil 1962230572641038197611 Threshold.JCode.j_keyPick
  .nil)) 1962230572641089250672 Threshold.JCode.j_keyStep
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
  (.node (.node (.node (.node (.node .nil 116958006570084 Threshold.JCode.j_hold.link
  .nil) 116958023349345 Threshold.JCode.j_iota.link
  (.node .nil 116958056249652 Threshold.JCode.j_key4.link
  .nil)) 116958056249653 Threshold.JCode.j_key5.link
  (.node (.node .nil 116958056249654 Threshold.JCode.j_key6.link
  .nil) 116958056249683 Threshold.JCode.j_keyS.link
  (.node .nil 116958056249715 Threshold.JCode.j_keys.link
  .nil))) 116958056375663 Threshold.JCode.j_kgeo.link
  (.node (.node (.node .nil 116958057162087 Threshold.JCode.j_kseg.link
  .nil) 116958072760169 Threshold.JCode.j_lagi.link
  (.node .nil 116958072760178 Threshold.JCode.j_lagr.link
  .nil)) 116958072764722 Threshold.JCode.j_lay2.link
  (.node (.node .nil 116958072764723 Threshold.JCode.j_lay3.link
  .nil) 116958073022068 Threshold.JCode.j_left.link
  (.node .nil 116958073024112 Threshold.JCode.j_lenp.link
  .nil)))) 116958073287540 Threshold.JCode.j_list.link
  (.node (.node (.node (.node .nil 116958073676132 Threshold.JCode.j_load.link
  .nil) 116958073679463 Threshold.JCode.j_long.link
  (.node .nil 116958073940327 Threshold.JCode.j_lsig.link
  .nil)) 116958089540709 Threshold.JCode.j_mate.link
  (.node (.node .nil 116958090063461 Threshold.JCode.j_mine.link
  .nil) 116958090066034 Threshold.JCode.j_mixr.link
  (.node .nil 116958090066037 Threshold.JCode.j_mixu.link
  .nil))) 116958090456692 Threshold.JCode.j_mont.link
  (.node (.node (.node .nil 116958090458725 Threshold.JCode.j_move.link
  .nil) 116958106316133 Threshold.JCode.j_name.link
  (.node .nil 116958107234925 Threshold.JCode.j_norm.link
  .nil)) 116958107626867 Threshold.JCode.j_nums.link
  (.node (.node .nil 116958123287660 Threshold.JCode.j_oddl.link
  .nil) 116958123419211 Threshold.JCode.j_offK.link
  (.node .nil 116958124074350 Threshold.JCode.j_open.link
  .nil)))))) 116958139868011 Threshold.JCode.j_pack.link
  (.node (.node (.node (.node (.node (.node (.node .nil 116958139868279 Threshold.JCode.j_padw.link
  .nil) 116958139869554 Threshold.JCode.j_pair.link
  .nil) 116958139872115 Threshold.JCode.j_pass.link
  (.node .nil 116958140001648 Threshold.JCode.j_pcmp.link
  .nil)) 116958140001908 Threshold.JCode.j_pcnt.link
  (.node (.node .nil 116958140002162 Threshold.JCode.j_pcor.link
  .nil) 116958140135540 Threshold.JCode.j_pext.link
  (.node .nil 116958140261748 Threshold.JCode.j_pget.link
  .nil))) 116958140326260 Threshold.JCode.j_phat.link
  (.node (.node (.node .nil 116958140392299 Threshold.JCode.j_pick.link
  .nil) 116958140526438 Threshold.JCode.j_pkof.link
  (.node .nil 116958140588398 Threshold.JCode.j_plan.link
  .nil)) 116958140593523 Threshold.JCode.j_plus.link
  (.node (.node .nil 116958140655992 Threshold.JCode.j_pmix.link
  .nil) 116958140786278 Threshold.JCode.j_poff.link
  (.node .nil 116958140789620 Threshold.JCode.j_post.link
  .nil)))) 116958140790132 Threshold.JCode.j_pout.link
  (.node (.node (.node (.node .nil 116958140850546 Threshold.JCode.j_ppar.link
  .nil) 116958140855668 Threshold.JCode.j_pput.link
  (.node .nil 116958140982643 Threshold.JCode.j_pres.link
  .nil)) 116958140982644 Threshold.JCode.j_pret.link
  (.node (.node .nil 116958141048167 Threshold.JCode.j_pseg.link
  .nil) 116958141051491 Threshold.JCode.j_psrc.link
  (.node .nil 116958141116275 Threshold.JCode.j_ptos.link
  .nil))) 116958173425259 Threshold.JCode.j_rank.link
  (.node (.node (.node .nil 116958173684068 Threshold.JCode.j_read.link
  .nil) 116958173684835 Threshold.JCode.j_redc.link
  (.node .nil 116958173684848 Threshold.JCode.j_redp.link
  .nil)) 116958173684849 Threshold.JCode.j_redq.link
  (.node (.node .nil 116958173688692 Threshold.JCode.j_rest.link
  .nil) 116958174343021 Threshold.JCode.j_room.link
  (.node .nil 116958174345067 Threshold.JCode.j_rowk.link
  .nil))))) 116958174345072 Threshold.JCode.j_rowp.link
  (.node (.node (.node (.node (.node .nil 116958174345073 Threshold.JCode.j_rowq.link
  .nil) 116958174345075 Threshold.JCode.j_rows.link
  (.node .nil 116958190202213 Threshold.JCode.j_same.link
  .nil)) 116958190461292 Threshold.JCode.j_seal.link
  (.node (.node .nil 116958190462308 Threshold.JCode.j_seed.link
  .nil) 116958190464612 Threshold.JCode.j_send.link
  (.node .nil 116958190729829 Threshold.JCode.j_size.link
  .nil))) 116958191445360 Threshold.JCode.j_step.link
  (.node (.node (.node .nil 116958191447920 Threshold.JCode.j_stop.link
  .nil) 116958191448685 Threshold.JCode.j_strm.link
  (.node .nil 116958206976563 Threshold.JCode.j_tab3.link
  .nil)) 116958206977907 Threshold.JCode.j_tags.link
  (.node (.node .nil 116958206978412 Threshold.JCode.j_tail.link
  .nil) 116958206980971 Threshold.JCode.j_task.link
  (.node .nil 116958207897451 Threshold.JCode.j_took.link
  .nil)))) 116958208092525 Threshold.JCode.j_trim.link
  (.node (.node (.node (.node .nil 116958208291438 Threshold.JCode.j_turn.link
  .nil) 116958208420206 Threshold.JCode.j_twin.link
  (.node .nil 116958240531556 Threshold.JCode.j_vadd.link
  .nil)) 116958241056119 Threshold.JCode.j_view.link
  (.node (.node .nil 116958241715554 Threshold.JCode.j_vsub.link
  .nil) 116958241775975 Threshold.JCode.j_vtag.link
  (.node .nil 116958257508212 Threshold.JCode.j_wdot.link
  .nil))) 116958257833061 Threshold.JCode.j_wide.link
  (.node (.node (.node .nil 116958258094452 Threshold.JCode.j_wmat.link
  .nil) 116958258099564 Threshold.JCode.j_wmul.link
  (.node .nil 116958307906159 Threshold.JCode.j_zero.link
  .nil)) 118083370839915 Threshold.KCode.kem_ok.link
  (.node (.node .nil 119225631126322 Threshold.Code.load32.link
  .nil) 119225631127092 Threshold.Code.load64.link
  (.node .nil 121364810985335 Threshold.Code.narrow.link
  .nil)))))))) 123610792682867 Threshold.Code.places.link
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 125779902887028 Threshold.Code.rejntt.link
  .nil) 129117192282987 Threshold.Code.unpack.link
  .nil) 28561396714071105 Threshold.Code.expandA.link
  (.node .nil 29941219483346277 Threshold.JCode.j_agree.link
  .nil)) 29941219717310836 Threshold.JCode.j_audit.link
  (.node (.node .nil 29941219750668660 Threshold.JCode.j_await.link
  .nil) 29941223744042350 Threshold.JCode.j_begun.link
  (.node .nil 29941223811605619 Threshold.JCode.j_binds.link
  .nil))) 29941223861612132 Threshold.JCode.j_blind.link
  (.node (.node (.node .nil 29941223912730212 Threshold.JCode.j_bound.link
  .nil) 29941224080434547 Threshold.JCode.j_bytes.link
  (.node .nil 29941227972355187 Threshold.JCode.j_cands.link
  .nil)) 29941228088945006 Threshold.JCode.j_chain.link
  (.node (.node .nil 29941228173751909 Threshold.JCode.j_cmove.link
  .nil) 29941228206646899 Threshold.JCode.j_coefs.link
  (.node .nil 29941228207170167 Threshold.JCode.j_combw.link
  .nil)))) 29941228207173483 Threshold.JCode.j_comok.link
  (.node (.node (.node (.node .nil 29941228207697524 Threshold.JCode.j_count.link
  .nil) 29941228207760754 Threshold.JCode.j_cover.link
  (.node .nil 29941232333581428 Threshold.JCode.j_dealt.link
  .nil)) 29941232551688046 Threshold.JCode.j_drawn.link
  (.node (.node .nil 29941236763684468 Threshold.JCode.j_emont.link
  .nil) 29941236779808884 Threshold.JCode.j_enext.link
  (.node .nil 29941236780790393 Threshold.JCode.j_entry.link
  .nil))) 29941236846654309 Threshold.JCode.j_erase.link
  (.node (.node (.node .nil 29941236913761329 Threshold.JCode.j_eval1.link
  .nil) 29941236948558196 Threshold.JCode.j_extat.link
  (.node .nil 29941241092006961 Threshold.JCode.j_fold1.link
  .nil)) 29941241092006962 Threshold.JCode.j_fold2.link
  (.node (.node .nil 29941241092402481 Threshold.JCode.j_form1.link
  .nil) 29941241092402483 Threshold.JCode.j_form3.link
  (.node .nil 29941241092402550 Threshold.JCode.j_formv.link
  .nil))))) 29941241092402551 Threshold.JCode.j_formw.link
  (.node (.node (.node (.node (.node (.node .nil 29941241141883752 Threshold.JCode.j_fresh.link
  .nil) 29941245152686963 Threshold.JCode.j_gauss.link
  .nil) 29941258372015973 Threshold.JCode.j_judge.link
  (.node .nil 29941262399910193 Threshold.JCode.j_key11.link
  .nil)) 29941262399910194 Threshold.JCode.j_key12.link
  (.node (.node .nil 29941262399910198 Threshold.JCode.j_key16.link
  .nil) 29941262399923556 Threshold.JCode.j_keyed.link
  (.node .nil 29941262399924590 Threshold.JCode.j_keyin.link
  .nil))) 29941262466703732 Threshold.JCode.j_kitat.link
  (.node (.node (.node .nil 29941262533490277 Threshold.JCode.j_kmove.link
  .nil) 29941266627061107 Threshold.JCode.j_lanes.link
  (.node .nil 29941266693321588 Threshold.JCode.j_least.link
  .nil)) 29941266694501200 Threshold.JCode.j_lessP.link
  (.node (.node .nil 29941266694501206 Threshold.JCode.j_lessV.link
  .nil) 29941266861942641 Threshold.JCode.j_longq.link
  (.node .nil 29941271056901476 Threshold.JCode.j_mixed.link
  .nil)))) 29941271156913264 Threshold.JCode.j_montp.link
  (.node (.node (.node (.node .nil 29941271156913271 Threshold.JCode.j_montw.link
  .nil) 29941271157433716 Threshold.JCode.j_movet.link
  (.node .nil 29941275284763723 Threshold.JCode.j_nextK.link
  .nil)) 29941275284763730 Threshold.JCode.j_nextR.link
  (.node (.node .nil 29941275552478053 Threshold.JCode.j_numse.link
  .nil) 29941279746975086 Threshold.JCode.j_oopen.link
  (.node .nil 29941279829878643 Threshold.JCode.j_otags.link
  .nil))) 29941283806210935 Threshold.JCode.j_packw.link
  (.node (.node (.node .nil 29941283806605939 Threshold.JCode.j_pairs.link
  .nil) 29941283807196275 Threshold.JCode.j_parts.link
  (.node .nil 29941283822855019 Threshold.JCode.j_pback.link
  .nil)) 29941283823383667 Threshold.JCode.j_pbits.link
  (.node (.node .nil 29941283839896684 Threshold.JCode.j_pcell.link
  .nil) 29941283840553586 Threshold.JCode.j_pcorr.link
  (.node .nil 29941283856671084 Threshold.JCode.j_pdeal.link
  .nil)))))) 29941283856936307 Threshold.JCode.j_pdims.link
  (.node (.node (.node (.node (.node (.node (.node .nil 29941283857329765 Threshold.JCode.j_pdone.link
  .nil) 29941283873452659 Threshold.JCode.j_peers.link
  .nil) 29941283890490476 Threshold.JCode.j_pfill.link
  (.node .nil 29941283890885229 Threshold.JCode.j_pform.link
  .nil)) 29941283940428659 Threshold.JCode.j_picks.link
  (.node (.node .nil 29941283940557669 Threshold.JCode.j_piece.link
  .nil) 29941283990629963 Threshold.JCode.j_planK.link
  (.node .nil 29941283990631284 Threshold.JCode.j_plast.link
  .nil))) 29941283991545652 Threshold.JCode.j_plog4.link
  (.node (.node (.node .nil 29941283991545653 Threshold.JCode.j_plog5.link
  .nil) 29941283991545654 Threshold.JCode.j_plog6.link
  (.node .nil 29941283991545717 Threshold.JCode.j_plogu.link
  .nil)) 29941284007408491 Threshold.JCode.j_pmask.link
  (.node (.node .nil 29941284007934069 Threshold.JCode.j_pmixu.link
  .nil) 29941284008326757 Threshold.JCode.j_pmove.link
  (.node .nil 29941284024449140 Threshold.JCode.j_pnext.link
  .nil)))) 29941284024708709 Threshold.JCode.j_pnine.link
  (.node (.node (.node (.node .nil 29941284025296244 Threshold.JCode.j_pnret.link
  .nil) 29941284025365869 Threshold.JCode.j_pnsum.link
  (.node .nil 29941284041942382 Threshold.JCode.j_popen.link
  .nil)) 29941284058456430 Threshold.JCode.j_pplan.link
  (.node (.node .nil 29941284058655865 Threshold.JCode.j_ppoly.link
  .nil) 29941284091553651 Threshold.JCode.j_pregs.link
  (.node .nil 29941284092213107 Threshold.JCode.j_prows.link
  .nil))) 29941284108198260 Threshold.JCode.j_pscat.link
  (.node (.node (.node .nil 29941284108592229 Threshold.JCode.j_pside.link
  .nil) 29941284108597861 Threshold.JCode.j_psize.link
  (.node .nil 29941284109380979 Threshold.JCode.j_psums.link
  .nil)) 29941284109380981 Threshold.JCode.j_psumu.link
  (.node (.node .nil 29941284142855732 Threshold.JCode.j_put64.link
  .nil) 29941284176164194 Threshold.JCode.j_pwpub.link
  (.node .nil 29941284176360813 Threshold.JCode.j_pwsum.link
  .nil))))) 29941292463121529 Threshold.JCode.j_ready.link
  (.node (.node (.node (.node (.node .nil 29941292463777145 Threshold.JCode.j_rekey.link
  .nil) 29941292464302132 Threshold.JCode.j_resh4.link
  (.node .nil 29941292464302134 Threshold.JCode.j_resh6.link
  .nil)) 29941292464302135 Threshold.JCode.j_resh7.link
  (.node (.node .nil 29941292530624628 Threshold.JCode.j_right.link
  .nil) 29941292631815283 Threshold.JCode.j_roots.link
  (.node .nil 29941292632206948 Threshold.JCode.j_round.link
  .nil))) 29941296758940787 Threshold.JCode.j_sends.link
  (.node (.node (.node .nil 29941296808945268 Threshold.JCode.j_shift.link
  .nil) 29941296809342839 Threshold.JCode.j_showw.link
  (.node .nil 29941296825593459 Threshold.JCode.j_signs.link
  .nil)) 29941296826836299 Threshold.JCode.j_sizeK.link
  (.node (.node .nil 29941296876450865 Threshold.JCode.j_slot1.link
  .nil) 29941296876450931 Threshold.JCode.j_slots.link
  (.node .nil 29941296942902900 Threshold.JCode.j_spent.link
  .nil)))) 29941296943360372 Threshold.JCode.j_split.link
  (.node (.node (.node (.node .nil 29941297010012211 Threshold.JCode.j_step3.link
  .nil) 29941297010012240 Threshold.JCode.j_stepP.link
  (.node .nil 29941297010012246 Threshold.JCode.j_stepV.link
  .nil)) 29941297027314545 Threshold.JCode.j_sumsq.link
  (.node (.node .nil 29941301054172513 Threshold.JCode.j_terma.link
  .nil) 29941301054172514 Threshold.JCode.j_termb.link
  (.node .nil 29941301054239859 Threshold.JCode.j_tests.link
  .nil))) 29941309778128500 Threshold.JCode.j_vmont.link
  (.node (.node (.node .nil 29941314005263726 Threshold.JCode.j_widen.link
  .nil) 29941314089220212 Threshold.JCode.j_wnext.link
  (.node .nil 29941314156590181 Threshold.JCode.j_write.link
  .nil)) 30229342934099044 Threshold.KCode.kem_add.link
  (.node (.node .nil 30229342934295907 Threshold.KCode.kem_dec.link
  .nil) 30229342934298484 Threshold.KCode.kem_dot.link
  (.node .nil 30229342934363747 Threshold.KCode.kem_enc.link
  .nil))))))) 30229342934492526 Threshold.KCode.kem_gen.link
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 30229342934955124 Threshold.KCode.kem_ntt.link
  .nil) 30229342935213412 Threshold.KCode.kem_red.link
  .nil) 30229342935279713 Threshold.KCode.kem_sha.link
  (.node .nil 30229342935283042 Threshold.KCode.kem_sub.link
  .nil)) 31356312623608947 Threshold.Code.offsets.link
  (.node (.node .nil 32497644331152178 Threshold.Code.store32.link
  .nil) 7022083123464793189 Threshold.Code.assemble.link
  (.node .nil 7664952166279246434 Threshold.JCode.j_absorb.link
  .nil))) 7664952174768125043 Threshold.JCode.j_admits.link
  (.node (.node (.node .nil 7664952247632159095 Threshold.JCode.j_audraw.link
  .nil) 7664954390770108792 Threshold.JCode.j_chalIx.link
  (.node .nil 7664954390836636531 Threshold.JCode.j_checks.link
  .nil)) 7664954407949790513 Threshold.JCode.j_claim1.link
  (.node (.node .nil 7664954407949790514 Threshold.JCode.j_claim2.link
  .nil) 7664954421020028270 Threshold.JCode.j_column.link
  (.node .nil 7664955477396834670 Threshold.JCode.j_dealIn.link
  .nil)))) 7664955494677181555 Threshold.JCode.j_digits.link
  (.node (.node (.node (.node .nil 7664955494895215986 Threshold.JCode.j_dither.link
  .nil) 7664956581338051444 Threshold.JCode.j_efirst.link
  (.node .nil 7664957693785040242 Threshold.JCode.j_filter.link
  .nil)) 7664957693885641803 Threshold.JCode.j_firstK.link
  (.node (.node .nil 7664958759070360946 Threshold.JCode.j_gather.link
  .nil) 7664963174378201456 Threshold.JCode.j_keyCap.link
  (.node .nil 7664963174378463597 Threshold.JCode.j_keyGam.link
  .nil))) 7664963174378993012 Threshold.JCode.j_keyOut.link
  (.node (.node (.node .nil 7664963174379251047 Threshold.JCode.j_keySeg.link
  .nil) 7664963174381414757 Threshold.JCode.j_keytie.link
  (.node .nil 7664964290972247396 Threshold.JCode.j_listed.link
  .nil)) 7664964316439012708 Threshold.JCode.j_loaded.link
  (.node (.node .nil 7664965356123546980 Threshold.JCode.j_masked.link
  .nil) 7664966455618858871 Threshold.JCode.j_narrow.link
  (.node .nil 7664966472899523688 Threshold.JCode.j_nextth.link
  .nil))))) 7664966532709311603 Threshold.JCode.j_nseeds.link
  (.node (.node (.node (.node (.node .nil 7664967567780634978 Threshold.JCode.j_oddtab.link
  .nil) 7664967619336627556 Threshold.JCode.j_opened.link
  (.node .nil 7664968654640999795 Threshold.JCode.j_params.link
  .nil)) 7664968654658954611 Threshold.JCode.j_passes.link
  (.node (.node .nil 7664968663181127283 Threshold.JCode.j_pcoins.link
  .nil) 7664968675965956980 Threshold.JCode.j_pfirst.link
  (.node .nil 7664968701600556403 Threshold.JCode.j_places.link
  .nil))) 7664968714620400755 Threshold.JCode.j_points.link
  (.node (.node (.node .nil 7664968714854691443 Threshold.JCode.j_powers.link
  .nil) 7664968719015901560 Threshold.JCode.j_ppolyx.link
  (.node .nil 7664968731984228400 Threshold.JCode.j_pstep0.link
  .nil)) 7664968731984228401 Threshold.JCode.j_pstep1.link
  (.node (.node .nil 7664968731984228462 Threshold.JCode.j_pstepn.link
  .nil) 7664968748979479863 Threshold.JCode.j_pwide7.link
  (.node .nil 7664968748979479864 Threshold.JCode.j_pwide8.link
  .nil)))) 7664970870878990958 Threshold.JCode.j_return.link
  (.node (.node (.node (.node .nil 7664970870911492460 Threshold.JCode.j_reveal.link
  .nil) 7664970913744712561 Threshold.JCode.j_rootsq.link
  (.node .nil 7664970913844978737 Threshold.JCode.j_round1.link
  .nil)) 7664970913878865261 Threshold.JCode.j_rowsum.link
  (.node (.node .nil 7664971961716598131 Threshold.JCode.j_scores.link
  .nil) 7664971970105011812 Threshold.JCode.j_second.link
  (.node .nil 7664971970137843044 Threshold.JCode.j_seeded.link
  .nil))) 7664971982956553587 Threshold.JCode.j_shares.link
  (.node (.node (.node .nil 7664972000371437684 Threshold.JCode.j_slotpt.link
  .nil) 7664972017600651620 Threshold.JCode.j_spread.link
  (.node .nil 7664972034496164979 Threshold.JCode.j_starts.link
  .nil)) 7664973052687902068 Threshold.JCode.j_target.link
  (.node (.node .nil 7664974207933964644 Threshold.JCode.j_unload.link
  .nil) 7664974208000156523 Threshold.JCode.j_unpack.link
  (.node .nil 7664975328768519269 Threshold.JCode.j_vscale.link
  .nil)))))) 7738700813193404262 Threshold.Lang.Kp.keccak_f
  (.node (.node (.node (.node (.node (.node (.node .nil 7738711791163897186 Threshold.KCode.kem_csub.link
  .nil) 7738711791264232564 Threshold.KCode.kem_intt.link
  .nil) 1962228320785860359533 Threshold.JCode.j_cellsum.link
  (.node .nil 1962228602213590066790 Threshold.JCode.j_dealOff.link
  .nil)) 1962228602213590070644 Threshold.JCode.j_dealOut.link
  (.node (.node .nil 1962228602213591511667 Threshold.JCode.j_dealers.link
  .nil) 1962228893592326599536 Threshold.JCode.j_encResp.link
  (.node .nil 1962230572640870822509 Threshold.JCode.j_keyForm.link
  .nil))) 1962230572640904375396 Threshold.JCode.j_keyHold.link
  (.node (.node (.node .nil 1962230572640970830707 Threshold.JCode.j_keyLess.link
  .nil) 1962230572641038197611 Threshold.JCode.j_keyPick.link
  (.node .nil 1962230572641089250672 Threshold.JCode.j_keyStep.link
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
  .nil)) 1784640634 480
  (.node (.node (.node .nil 422541290612 4
  .nil) 456866884427 134217728
  .nil) 456866884432 134217728
  (.node (.node .nil 456867275891 4
  .nil) 456867394098 128
  .nil))) 456867394099 608
  (.node (.node (.node (.node .nil 456867394101 2892
  .nil) 456867733860 16384
  .nil) 456867870062 178994945
  (.node (.node .nil 456867930489 128
  .nil) 456867935597 134217728
  .nil)) 456867996007 1
  (.node (.node (.node .nil 456867997029 2156
  .nil) 456867998053 44
  .nil) 116957921767539 256
  (.node (.node .nil 116957922684534 212737
  .nil) 116957939655031 64
  .nil)))) 116958005653092 110592
  (.node (.node (.node (.node (.node .nil 116958056249715 8192
  .nil) 116958124074350 259
  .nil) 116958139868279 134217728
  (.node (.node .nil 116958139872115 212737
  .nil) 116958140392299 160
  .nil)) 116958140789620 2892
  (.node (.node (.node .nil 116958190461292 525056
  .nil) 116958190464612 525056
  .nil) 116958191448685 64
  (.node (.node .nil 116958206977907 256
  .nil) 116958241056119 1
  .nil))) 116958241775975 1
  (.node (.node (.node (.node .nil 116958257833061 1344
  .nil) 28561396714071105 480
  .nil) 29941223811605619 960
  (.node (.node .nil 29941223912730212 1
  .nil) 29941228088945006 1344
  .nil)) 29941228207760754 524288
  (.node (.node (.node .nil 29941232333581428 113247168
  .nil) 29941232551688046 3
  .nil) 29941236779808884 178782208
  (.node (.node .nil 29941241092402481 525184
  .nil) 29941241092402483 254318
  .nil))))) 29941241092402551 480
  (.node (.node (.node (.node (.node (.node .nil 29941258372015973 178995203
  .nil) 29941271157433716 480
  .nil) 29941275284763723 178782208
  (.node (.node .nil 29941275284763730 113246208
  .nil) 29941279829878643 128
  .nil)) 29941283806605939 512
  (.node (.node (.node .nil 29941283807196275 12288
  .nil) 29941283856671084 16777216
  .nil) 29941283890490476 8388608
  (.node (.node .nil 29941283940428659 963
  .nil) 29941284024449140 134217728
  .nil))) 29941284109380981 134217728
  (.node (.node (.node (.node .nil 29941292463777145 832
  .nil) 29941292464302132 221184
  .nil) 29941296809342839 3932160
  (.node (.node .nil 29941297010012211 178782208
  .nil) 29941301054239859 963
  .nil)) 29941314156590181 256
  (.node (.node (.node .nil 7664952247632159095 7616
  .nil) 7664954390770108792 245760
  .nil) 7664954390836636531 256
  (.node (.node .nil 7664955477396834670 28311552
  .nil) 7664955494895215986 1344
  .nil)))) 7664956581338051444 113246208
  (.node (.node (.node (.node (.node .nil 7664957693885641803 113246208
  .nil) 7664963174381414757 2156
  .nil) 7664966472899523688 1
  (.node (.node .nil 7664968675965956980 67108864
  .nil) 7664968731984228400 12480512
  .nil)) 7664968731984228401 7616
  (.node (.node (.node .nil 7664968731984228462 134217728
  .nil) 7664970870911492460 3932160
  .nil) 7664971982956553587 113246208
  (.node (.node .nil 7664972017600651620 2284
  .nil) 7664974207933964644 128
  .nil))) 1962228602213590070644 28311552
  (.node (.node (.node (.node .nil 1962228893592326599536 61
  .nil) 1962230572641089250672 3932160
  .nil) 1962231975549726319993 2
  (.node (.node .nil 1962232542871738218085 1
  .nil) 1962232560511269304691 320
  .nil)) 1962232837618097350003 65536000
  (.node (.node (.node .nil 502330522166679108024179 8192
  .nil) 502330596759635609481331 366
  .nil) 502331533809744530206311 12480512
  (.node .nil 502331603034953900586867 4096
  .nil))))))
def levelMod : Nat := 20087
def levelBits : Nat := 49030483696534705304497811253620717350635098440296067707951621995264651882152916590755929907616051324526650065346657413001141671945960768007332196383039768505508701599107143736640199223809394178521057988239574818800271352714008446191166756813398161857485752276660294746613190302183325687299351130774989698502612637434882875831796309637509643895493990547670720265731586644245972727241363574863632902945515807071296556924153264487516310173152465357025597376689070624296367901893017730822350042021274930226261400525052774362642870174251751295377978460055132765201614924831385293742950915634752071869947859438339269138247916247341308190727653051483578550385246724054317314515947612547107797518724172974899887710246815097033400855483865363513909020191152013229467148929881457662458301606819763501129124452840692305504142269134228743076130790458498876077399552480675979021173860631801840943846622193089621313932860526815906323723251522552079342636377683544056176485363999879185113166119139439325977070563404587860062018809616850428514864269633707293853465189074734759077795653103239168519357304005620204240850172381682389145233562900320128993849958679763838502979477085084322778781357002558525426727543497671694085026528009089132841737372374805311659188026561805195596545468892006133763823731424892148814575192767445487801906532536041215065304062071616265642219059593665457724616684592518150870778636099889430318307324886933506787267284141017440765298954571086489463813480477172821707129960464583044864591026914945397274454422882872995964882515583409314923533772829097018678447738568526501881197751868938891304199378587635019329678908326775225951757623193677185993034542860270373962997244973814740704005478478727153011109893193488010680376471692607713921547521544921706026483139890722076476238289606720238848574316425177762315365025438500542333858366787038505459957835943988593185395687415815186773074649429469057879168000737221226551601497613962716731505287549866089334662069655260663920895954519724204632973458935989612258156946211915468800094255855721486335967963846119229108322876477221713078265139167248236175441708282103999356084479169153439839663298735997815360874349656918980805922725076968774159388389139140803472531392067147757285887337559869752510403601824152000393812986834389406156731813025435963137667200801583352496985835264558802605129940031411332162994077378039741586235198856093140128372265680351098257607761539163896440461689993769144787714390076447502363798793883451451405074059750727256263442069263923581028772794995278541997136053917238750497830286031129926365344563841537047611855494877030978643357766454218193762813319763269744555391632163587590409938137217168516040840817946679259503506225231623297528775926787781147720451701703655115329480516426458922803663541871776460590440858453716427037494168972161707604628473456416384401328807833951170465831760385535285503757977703976297515353975845127840187960871055847022763313667808538052209354713197718009527935862898569953119083101155272434648233736107364857685658845038259710303690836759336965343845100803361607270172329828871096860452595133273182314088375265983117464286312054329440736727442756537959606737574341833234568306861779205287914293959908361650624530835062297185244257861567835834847508266067048017084993598358587233221674733040390445953933600990636580213768607866896236748411248173344034636893246867931741198187967736636606351807166080280909004551917923867689754511239726747730149063163489831403868434608796519865323607912382152159479535561752248520257540218371618195604340619185168320083530056572970414122915916943500325055130898273535124758984071897693725333974589286955351657944581125582874084730265682018991077916461849289699716990192633968695303784764496956074023030152256999869365407066504791506235128735396100591750406813361795607495333456391336803390497348872567322284553840970207049521178023472190904596710229184307663073737177743744710252348421204944691970617100792144291053122335063141806157067602728866868377691669462095753601246400223223061922088549926710632183883910504685477787704204175234988930677887428027719597352569439290394413806328889821631043114155586307440346671331607136620858242039985211120271732675543005615533307975320334103486155244361720756893841052029946728677210543900824085742049573106182865626601260140793813612020937976554772884243227390213285158627992084196359069889673541255440704178020032813986344248884418252396091185158200272731644423200149113818330953245962813120579602464506210602335251183940336794729050360659737600755258868087692329626080301527152707288501158359190786169992087341818314082145601552651177633885935838542329208559300346795968963788792333582902612370845314772327173990364529094783925882652068025664011443428631649778635306175226559530525421755564793389669013175714613899245354899461467275634966393919876504559369962404134960557926232639827803639455637642224409083820908212329571324878494527419795728944160415565594726303188361703948666666570054391692184854655299248379553371056550606201729167230378299694117392316314803422191180178095580666824978643151261427319341791098353388667476241651098578948095277063170270582534853767111446902093451942556640528845774652933339974535806549385873645508773830998870052993887436916623130126967831122721386941970250503726570018895156532980133013505208089182857448721783162159330551688360562950773114292021592163289407138407919567167384076959061509855353597988056667270796462639265598699985201210568720815145660741125631661746395675364455308415305605813030374720379128645586924497985102551490381505965741976212234204103392770618028808679874852869643195514414960960579734136789327399071621177458914542360939941132867815926561305500457752117942776364889504837352052681286764045303168634666286789294293854474874271718571966417594029055685143803807402906850456618633709339455795547457361521503600991913256377454363172706153747649789641095140140711248215269243299986431982821886248751256185656826595139808127382385739096223954327663303416874527007948170025770367716036114130776936322653482031841697202043626967543938603261679656623803295773823886410776593815957208198831693000768586194495426255177859669286694233931673985973202754939035504641025274019067778069763102273407780433461657100955116496196263523793562741413850551657058630500055061219295552942835022716373013065698351433599727554057363753676615875355515138115323849006875576843791781606348644580897101150825774399789137902791956224621481388068180279273809287490038087046339110695954686693315631295907334949458143544868106374616871586801259189501697373227342506507998785292921289331990209070272398838958908645645420955771528977624855152958051816760850242495387807537390055211848119855235366666095625969299494335318621271818039838734065297128900250419820691973870270812201952747053110369671720316898841988303562398675522637539200597056559135116864378247939037396767123837480521836772411710102097765071038167641955700751343373691788259208335504550338994232786478373199208257097652577374506353421703113707267445522398771994750653011502828500409730398255962138128963527085973708979395744318801632062758345851303393512327182164372777391205148093505737682229095717387383918125711718090493005329259920028020888807218741154926699870787095532895168636660704516973825533362157942337441674585103707443013910341972691576058993812432489863127422979560886825564978328656268492158589827322070762581908565545645019972482053069937825383740635023704614623175844549567729444187987324721629172502955519329570354461901863791016176141355168958242822873961678228623464676166182100874613632460584853442446792663291951290749676009716870489373717512039694973413425924615106987317205100839456695651144308260098296570275667020595926961899881523695164165359560028663858164089536918862215367458304112581400171196131154145566003277003117231287139580166880737206404259145548729620866324106103386060390705307512130533952267824222130408051745854860249038091250287757669785405497643710435386670175285778077189965208179178179603621612703770607187820498582522696388126094760089961294083064960958475730024274809812955471266980531535151441586528105557421293399240738592207987958393429277795119136202138288558634181715635511067445457825778985028134109158348382962511443435669508894883379663132995012962571926134809194339667191265911703626521234065478374263773735546035407369204251244332223491034677145255627200109520509683211910611280710808949254149737018181084678692428094415434464770459263938539858795072162597456207147106452956691543333493138616870158383891924637483705607653544397537182630273435613714047268217947941105116723865023809347704007110501765598651216648832094306416009206959961745941338397461369885658416885442168177454258461068213236353174689102558351497600871603561262447293437811712864980730640426413279488272489514814461593574970881035974750069222392979249102183935974017254016736318035401108001556509866145426852677331735493869397553835851721270681659662048584271064815512582578069016648044616186529642517845727268233182881153264371696019617052472916832571080295733877987531258634492420813036867761441744411632154430395391381915177626523874577962330363210957813264261413652945841738525369408131082102047115842452632083806594465917682243352674819653844950921325902617213074956763690023081708050838068541526385637625810427383751224648435277156896610329748496161567783478535066374400439565181651764657235576559706811959335372226647593646291475919432453088854543961319327254994213728032037338793128649316965050025568000312383894054671918161547349707113438175259634539886832788178467814043568706372239087991017997715755261251547026917962441592913003416942766928512375557497223925645374485457153395401925181630579044350232558190869191034217863245198660666211418756480320448611366756225743990948225472849171127586808148461563611321668940498581941963427111464593838705818857136159307696281021266592867181580025481615283347307868624733198558872170128396206601684028040600472985131199453128084340078684724392269964831847825142494447638537327211117878956877559220956770633230183590424530572744466853711315727359008898626015525540625573538790766943524098603515083287457489205905207446296056022523622119533893246259149616072162864943712322703366119171086582972481372401565873861295167221279594754907637721422709504436749397486408240652960867895350162371430496900888454781752947040994068299895527355514238409264864770682831473742732311122411605192746249521317047197258795325086751857916382450724467949695103854030779309569225009802314014439688567350958604008434193043065110243024911175272653890575531599268657519062960026881907294431810777038713158557216096427809204725427898489860015104586328224775974679676656939016521128426683397892254640100817873204321422526380749251812874634816259694401488417245160312010844332539170589848354663459505105413495316261042410269634800304377993494764986017390788362691549471836383638158471353008850620399718071991275433468497703020271773575723833322610179377007451731197733416191743744546973638219728999332548156551658974534498416811266956427528850024154832252622241550259340783713442777143542578096956122763546153577622013594995969990800328019756845797350689187578725379337987741793788211027861059227475646791336192340966494205987286468720515206887401263548263757173986234689270153052073799620188936994622463205186676918871872514576625591717535909543644030927459423613661467345705050460998857175199556829860141041180829769869560746128288985983991808875014155880918948520020029320127472074545200259789366027623998162180285063064458945560987974600179622492553381155128077646355202194613591730407286350877778933703092629140481169718919399792360665374527186895211338668355692611240757893017232362810721280614093916423262009986923787880814395774205142870054346328601936210947227582090707703262542782514700136564489833541403233812866278613512787383671975380817952294310031724006844498709622645070873969766464577875761884814263567309383454173196784675090096140280325470181235836188283458963276541162609229553017680617539848879897597966975115435442176
end Threshold.JPf
