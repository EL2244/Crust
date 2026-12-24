import CoordinatorProg.BatchEntry
import MoulinProg.SKit
/-! Search trees of the procedures and tables of the coordinator of a batch by name, and their costs. -/
namespace Threshold.BatchCoordProg
open Threshold.Lang Threshold.Lang.Kit
def plainT : Tr Proc :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 6971243 Threshold.JCode.j_k
  .nil) 1668511074 Threshold.Code.csub
  .nil) 1784638258 Threshold.JCode.j_k2
  (.node (.node .nil 1784638260 Threshold.JCode.j_k4
  .nil) 1784638262 Threshold.JCode.j_k6
  .nil)) 1784638263 Threshold.JCode.j_k7
  (.node (.node (.node .nil 1784638564 Threshold.JCode.j_ld
  .nil) 1784639538 Threshold.JCode.j_p2
  .nil) 1784639539 Threshold.JCode.j_p3
  (.node (.node .nil 1784639540 Threshold.JCode.j_p4
  .nil) 1784639542 Threshold.JCode.j_p6
  .nil))) 1784639543 Threshold.JCode.j_p7
  (.node (.node (.node (.node .nil 1784639607 Threshold.JCode.j_pw
  .nil) 1784640372 Threshold.JCode.j_st
  .nil) 1784640631 Threshold.JCode.j_tw
  (.node (.node .nil 1784640880 Threshold.JCode.j_up
  .nil) 1784641396 Threshold.JCode.j_wt
  .nil)) 1836412017 Threshold.Code.mulq
  (.node (.node (.node .nil 1885430635 Threshold.Code.pack
  .nil) 1918855534 Threshold.JCode.r_in
  .nil) 1918859106 Threshold.JCode.r_wb
  (.node (.node .nil 1919247473 Threshold.Code.redq
  .nil) 1935764837 Threshold.Code.same
  .nil)))) 422575042681 Threshold.Code.bcopy
  (.node (.node (.node (.node (.node .nil 422960263791 Threshold.Code.bzero
  .nil) 456866751588 Threshold.JCode.j_add
  .nil) 456866882926 Threshold.JCode.j_cen
  (.node (.node .nil 456866884427 Threshold.JCode.j_ckK
  .nil) 456866884432 Threshold.JCode.j_ckP
  .nil)) 456866885484 Threshold.JCode.j_col
  (.node (.node (.node .nil 456866948724 Threshold.JCode.j_dft
  .nil) 456866951028 Threshold.JCode.j_dot
  .nil) 456867013241 Threshold.JCode.j_eby
  (.node (.node .nil 456867015796 Threshold.JCode.j_elt
  .nil) 456867078514 Threshold.JCode.j_far
  .nil))) 456867080564 Threshold.JCode.j_fit
  (.node (.node (.node (.node .nil 456867209572 Threshold.JCode.j_had
  .nil) 456867275891 Threshold.JCode.j_ids
  .nil) 456867278454 Threshold.JCode.j_inv
  (.node (.node .nil 456867471719 Threshold.JCode.j_lag
  .nil) 456867472435 Threshold.JCode.j_ld3
  .nil)) 456867472436 Threshold.JCode.j_ld4
  (.node (.node (.node .nil 456867476340 Threshold.JCode.j_lst
  .nil) 456867537255 Threshold.JCode.j_mag
  .nil) 456867537272 Threshold.JCode.j_max
  (.node (.node .nil 456867542380 Threshold.JCode.j_mul
  .nil) 456867603815 Threshold.JCode.j_neg
  .nil))))) 456867607917 Threshold.JCode.j_num
  (.node (.node (.node (.node (.node (.node .nil 456867669092 Threshold.JCode.j_odd
  .nil) 456867669606 Threshold.JCode.j_off
  .nil) 456867670885 Threshold.JCode.j_oke
  (.node (.node .nil 456867670896 Threshold.JCode.j_okp
  .nil) 456867670897 Threshold.JCode.j_okq
  .nil)) 456867670900 Threshold.JCode.j_okt
  (.node (.node (.node .nil 456867670902 Threshold.JCode.j_okv
  .nil) 456867670903 Threshold.JCode.j_okw
  .nil) 456867733860 Threshold.JCode.j_pad
  (.node (.node .nil 456867736674 Threshold.JCode.j_plb
  .nil) 456867736676 Threshold.JCode.j_pld
  .nil))) 456867736930 Threshold.JCode.j_pmb
  (.node (.node (.node (.node .nil 456867736952 Threshold.JCode.j_pmx
  .nil) 456867737142 Threshold.JCode.j_pn6
  .nil) 456867737187 Threshold.JCode.j_pnc
  (.node (.node .nil 456867737200 Threshold.JCode.j_pnp
  .nil) 456867737448 Threshold.JCode.j_poh
  .nil)) 456867737463 Threshold.JCode.j_pow
  (.node (.node (.node .nil 456867738471 Threshold.JCode.j_psg
  .nil) 456867738481 Threshold.JCode.j_psq
  .nil) 456867738484 Threshold.JCode.j_pst
  (.node (.node .nil 456867738724 Threshold.JCode.j_ptd
  .nil) 456867738739 Threshold.JCode.j_pts
  .nil)))) 456867738990 Threshold.JCode.j_pun
  (.node (.node (.node (.node (.node .nil 456867738992 Threshold.JCode.j_pup
  .nil) 456867739746 Threshold.JCode.j_pxb
  .nil) 456867865956 Threshold.JCode.j_red
  (.node (.node .nil 456867868535 Threshold.JCode.j_row
  .nil) 456867931508 Threshold.JCode.j_set
  .nil)) 456867932014 Threshold.JCode.j_sgn
  (.node (.node (.node .nil 456867935283 Threshold.JCode.j_st3
  .nil) 456867935284 Threshold.JCode.j_st4
  .nil) 456867935288 Threshold.JCode.j_st8
  (.node (.node .nil 456867935586 Threshold.JCode.j_sub
  .nil) 456867935597 Threshold.JCode.j_sum
  .nil))) 456868001647 Threshold.JCode.j_two
  (.node (.node (.node (.node .nil 456868065395 Threshold.JCode.j_ups
  .nil) 456868132208 Threshold.JCode.j_vup
  .nil) 465457870189 Threshold.JCode.l_sum
  (.node (.node .nil 465458196338 Threshold.JCode.l_xor
  .nil) 116957888406647 Threshold.JCode.j_addw
  .nil)) 116957889720441 Threshold.JCode.j_axpy
  (.node (.node (.node .nil 116957905514102 Threshold.JCode.j_binv
  .nil) 116957905515635 Threshold.JCode.j_bits
  .nil) 116957921962358 Threshold.JCode.j_cdiv
  (.node (.node .nil 116957921963892 Threshold.JCode.j_cdot
  .nil) 116957922157935 Threshold.JCode.j_cgeo
  .nil)))))) 116957922413360 Threshold.JCode.j_ckK0
  (.node (.node (.node (.node (.node (.node (.node .nil 116957922414640 Threshold.JCode.j_ckP0
  .nil) 116957922683246 Threshold.JCode.j_coin
  .nil) 116957922684258 Threshold.JCode.j_comb
  (.node (.node .nil 116957922685049 Threshold.JCode.j_copy
  .nil) 116957922685541 Threshold.JCode.j_core
  .nil)) 116957922944359 Threshold.JCode.j_cseg
  (.node (.node (.node .nil 116957922948450 Threshold.JCode.j_csub
  .nil) 116957923010917 Threshold.JCode.j_ctie
  .nil) 116957938806377 Threshold.JCode.j_deni
  (.node (.node .nil 116957938806387 Threshold.JCode.j_dens
  .nil) 116957939463217 Threshold.JCode.j_dot1
  .nil))) 116957939463276 Threshold.JCode.j_dotl
  (.node (.node (.node (.node .nil 116957939464046 Threshold.JCode.j_down
  .nil) 116957939655031 Threshold.JCode.j_draw
  .nil) 116957955518324 Threshold.JCode.j_edot
  (.node (.node .nil 116957955845750 Threshold.JCode.j_einv
  .nil) 116957956109676 Threshold.JCode.j_emul
  .nil)) 116957956304759 Threshold.JCode.j_epow
  (.node (.node (.node .nil 116957972624499 Threshold.JCode.j_fits
  .nil) 116957973017197 Threshold.JCode.j_form
  .nil) 116957989990263 Threshold.JCode.j_grow
  (.node (.node .nil 116958005650535 Threshold.JCode.j_hadg
  .nil) 116958005653092 Threshold.JCode.j_hand
  .nil)))) 116958056249652 Threshold.JCode.j_key4
  (.node (.node (.node (.node (.node .nil 116958056249653 Threshold.JCode.j_key5
  .nil) 116958056249654 Threshold.JCode.j_key6
  .nil) 116958056249683 Threshold.JCode.j_keyS
  (.node (.node .nil 116958056375663 Threshold.JCode.j_kgeo
  .nil) 116958057162087 Threshold.JCode.j_kseg
  .nil)) 116958072760169 Threshold.JCode.j_lagi
  (.node (.node (.node .nil 116958072760178 Threshold.JCode.j_lagr
  .nil) 116958072761957 Threshold.JCode.j_lane
  .nil) 116958072764722 Threshold.JCode.j_lay2
  (.node (.node .nil 116958072764723 Threshold.JCode.j_lay3
  .nil) 116958073024112 Threshold.JCode.j_lenp
  .nil))) 116958073287540 Threshold.JCode.j_list
  (.node (.node (.node (.node .nil 116958073940327 Threshold.JCode.j_lsig
  .nil) 116958090066037 Threshold.JCode.j_mixu
  .nil) 116958090456692 Threshold.JCode.j_mont
  (.node (.node .nil 116958107234925 Threshold.JCode.j_norm
  .nil) 116958107626867 Threshold.JCode.j_nums
  .nil)) 116958123287660 Threshold.JCode.j_oddl
  (.node (.node (.node .nil 116958123419211 Threshold.JCode.j_offK
  .nil) 116958139868011 Threshold.JCode.j_pack
  .nil) 116958139868279 Threshold.JCode.j_padw
  (.node (.node .nil 116958139869554 Threshold.JCode.j_pair
  .nil) 116958140001648 Threshold.JCode.j_pcmp
  .nil))))) 116958140001908 Threshold.JCode.j_pcnt
  (.node (.node (.node (.node (.node (.node .nil 116958140002162 Threshold.JCode.j_pcor
  .nil) 116958140135540 Threshold.JCode.j_pext
  .nil) 116958140261748 Threshold.JCode.j_pget
  (.node (.node .nil 116958140326260 Threshold.JCode.j_phat
  .nil) 116958140526438 Threshold.JCode.j_pkof
  .nil)) 116958140588398 Threshold.JCode.j_plan
  (.node (.node (.node .nil 116958140593523 Threshold.JCode.j_plus
  .nil) 116958140655992 Threshold.JCode.j_pmix
  .nil) 116958140786278 Threshold.JCode.j_poff
  (.node (.node .nil 116958140790132 Threshold.JCode.j_pout
  .nil) 116958140850546 Threshold.JCode.j_ppar
  .nil))) 116958140855668 Threshold.JCode.j_pput
  (.node (.node (.node (.node .nil 116958140982643 Threshold.JCode.j_pres
  .nil) 116958140982644 Threshold.JCode.j_pret
  .nil) 116958141048167 Threshold.JCode.j_pseg
  (.node (.node .nil 116958141051491 Threshold.JCode.j_psrc
  .nil) 116958141116275 Threshold.JCode.j_ptos
  .nil)) 116958173425259 Threshold.JCode.j_rank
  (.node (.node (.node .nil 116958173684068 Threshold.JCode.j_read
  .nil) 116958173684835 Threshold.JCode.j_redc
  .nil) 116958173684848 Threshold.JCode.j_redp
  (.node (.node .nil 116958173684849 Threshold.JCode.j_redq
  .nil) 116958173688692 Threshold.JCode.j_rest
  .nil)))) 116958174343021 Threshold.JCode.j_room
  (.node (.node (.node (.node (.node .nil 116958174345016 Threshold.JCode.j_row8
  .nil) 116958174345067 Threshold.JCode.j_rowk
  .nil) 116958174345072 Threshold.JCode.j_rowp
  (.node (.node .nil 116958174345073 Threshold.JCode.j_rowq
  .nil) 116958174345075 Threshold.JCode.j_rows
  .nil)) 116958190202213 Threshold.JCode.j_same
  (.node (.node (.node .nil 116958190729829 Threshold.JCode.j_size
  .nil) 116958191445360 Threshold.JCode.j_step
  .nil) 116958191448685 Threshold.JCode.j_strm
  (.node (.node .nil 116958206978412 Threshold.JCode.j_tail
  .nil) 116958206980971 Threshold.JCode.j_task
  .nil))) 116958207176564 Threshold.JCode.j_tdot
  (.node (.node (.node (.node .nil 116958207897451 Threshold.JCode.j_took
  .nil) 116958208291438 Threshold.JCode.j_turn
  .nil) 116958224934244 Threshold.JCode.j_used
  (.node (.node .nil 116958240531556 Threshold.JCode.j_vadd
  .nil) 116958241056119 Threshold.JCode.j_view
  .nil)) 116958241715554 Threshold.JCode.j_vsub
  (.node (.node (.node .nil 116958307906159 Threshold.JCode.j_zero
  .nil) 119156928246373 Threshold.JCode.l_bare
  .nil) 119157028908134 Threshold.JCode.l_half
  (.node (.node .nil 119157029167460 Threshold.JCode.l_head
  .nil) 119157079505267 Threshold.JCode.l_keys
  .nil))))))) 119157096279667 Threshold.JCode.l_lens
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 119157213985381 Threshold.JCode.l_size
  .nil) 119157230499956 Threshold.JCode.l_text
  .nil) 119157230757220 Threshold.JCode.l_tied
  (.node (.node .nil 119157263789171 Threshold.JCode.l_vals
  .nil) 119225631126322 Threshold.Code.load32
  .nil)) 119225631127092 Threshold.Code.load64
  (.node (.node (.node .nil 125754149266800 Threshold.JCode.r_keep
  .nil) 125754183086963 Threshold.JCode.r_miss
  .nil) 125754283746932 Threshold.JCode.r_sift
  (.node (.node .nil 125754284467568 Threshold.JCode.r_step
  .nil) 29941219483346277 Threshold.JCode.j_agree
  .nil))) 29941219717310836 Threshold.JCode.j_audit
  (.node (.node (.node (.node .nil 29941223811605619 Threshold.JCode.j_binds
  .nil) 29941223861612132 Threshold.JCode.j_blind
  .nil) 29941224080434547 Threshold.JCode.j_bytes
  (.node (.node .nil 29941228055916132 Threshold.JCode.j_cfind
  .nil) 29941228088945006 Threshold.JCode.j_chain
  .nil)) 29941228173751909 Threshold.JCode.j_cmove
  (.node (.node (.node .nil 29941228206646899 Threshold.JCode.j_coefs
  .nil) 29941228207170167 Threshold.JCode.j_combw
  .nil) 29941228207173483 Threshold.JCode.j_comok
  (.node (.node .nil 29941228207697524 Threshold.JCode.j_count
  .nil) 29941228207760754 Threshold.JCode.j_cover
  .nil)))) 29941228257638259 Threshold.JCode.j_crows
  (.node (.node (.node (.node (.node .nil 29941228290271596 Threshold.JCode.j_ctail
  .nil) 29941236696049780 Threshold.JCode.j_eight
  .nil) 29941236763684468 Threshold.JCode.j_emont
  (.node (.node .nil 29941236779808884 Threshold.JCode.j_enext
  .nil) 29941236780790393 Threshold.JCode.j_entry
  .nil)) 29941236847572851 Threshold.JCode.j_erows
  (.node (.node (.node .nil 29941236913761329 Threshold.JCode.j_eval1
  .nil) 29941241092006961 Threshold.JCode.j_fold1
  .nil) 29941241092006962 Threshold.JCode.j_fold2
  (.node (.node .nil 29941245152686963 Threshold.JCode.j_gauss
  .nil) 29941245437507378 Threshold.JCode.j_grow2
  .nil))) 29941262399910193 Threshold.JCode.j_key11
  (.node (.node (.node (.node .nil 29941262399910194 Threshold.JCode.j_key12
  .nil) 29941262399910198 Threshold.JCode.j_key16
  .nil) 29941262533490277 Threshold.JCode.j_kmove
  (.node (.node .nil 29941266694501200 Threshold.JCode.j_lessP
  .nil) 29941266694501206 Threshold.JCode.j_lessV
  .nil)) 29941266861942641 Threshold.JCode.j_longq
  (.node (.node (.node .nil 29941271056901476 Threshold.JCode.j_mixed
  .nil) 29941271156913264 Threshold.JCode.j_montp
  .nil) 29941271156913271 Threshold.JCode.j_montw
  (.node (.node .nil 29941275284763723 Threshold.JCode.j_nextK
  .nil) 29941275284763730 Threshold.JCode.j_nextR
  .nil))))) 29941275552478053 Threshold.JCode.j_numse
  (.node (.node (.node (.node (.node (.node .nil 29941283806210935 Threshold.JCode.j_packw
  .nil) 29941283807196275 Threshold.JCode.j_parts
  .nil) 29941283822855019 Threshold.JCode.j_pback
  (.node (.node .nil 29941283823383667 Threshold.JCode.j_pbits
  .nil) 29941283839896684 Threshold.JCode.j_pcell
  .nil)) 29941283840553586 Threshold.JCode.j_pcorr
  (.node (.node (.node .nil 29941283856671084 Threshold.JCode.j_pdeal
  .nil) 29941283856936307 Threshold.JCode.j_pdims
  .nil) 29941283857329765 Threshold.JCode.j_pdone
  (.node (.node .nil 29941283873452659 Threshold.JCode.j_peers
  .nil) 29941283890490476 Threshold.JCode.j_pfill
  .nil))) 29941283890885229 Threshold.JCode.j_pform
  (.node (.node (.node (.node .nil 29941283990629963 Threshold.JCode.j_planK
  .nil) 29941283990631284 Threshold.JCode.j_plast
  .nil) 29941283991545652 Threshold.JCode.j_plog4
  (.node (.node .nil 29941283991545653 Threshold.JCode.j_plog5
  .nil) 29941283991545654 Threshold.JCode.j_plog6
  .nil)) 29941283991545717 Threshold.JCode.j_plogu
  (.node (.node (.node .nil 29941284007408491 Threshold.JCode.j_pmask
  .nil) 29941284007934069 Threshold.JCode.j_pmixu
  .nil) 29941284008326757 Threshold.JCode.j_pmove
  (.node (.node .nil 29941284024449140 Threshold.JCode.j_pnext
  .nil) 29941284024708709 Threshold.JCode.j_pnine
  .nil)))) 29941284025296244 Threshold.JCode.j_pnret
  (.node (.node (.node (.node (.node .nil 29941284025365869 Threshold.JCode.j_pnsum
  .nil) 29941284041942382 Threshold.JCode.j_popen
  .nil) 29941284058456430 Threshold.JCode.j_pplan
  (.node (.node .nil 29941284058655865 Threshold.JCode.j_ppoly
  .nil) 29941284091553651 Threshold.JCode.j_pregs
  .nil)) 29941284092213107 Threshold.JCode.j_prows
  (.node (.node (.node .nil 29941284108198260 Threshold.JCode.j_pscat
  .nil) 29941284108592229 Threshold.JCode.j_pside
  .nil) 29941284108597861 Threshold.JCode.j_psize
  (.node (.node .nil 29941284109380979 Threshold.JCode.j_psums
  .nil) 29941284109380981 Threshold.JCode.j_psumu
  .nil))) 29941284142855732 Threshold.JCode.j_put64
  (.node (.node (.node (.node .nil 29941284176164194 Threshold.JCode.j_pwpub
  .nil) 29941284176360813 Threshold.JCode.j_pwsum
  .nil) 29941292464302132 Threshold.JCode.j_resh4
  (.node (.node .nil 29941292464302134 Threshold.JCode.j_resh6
  .nil) 29941292464302135 Threshold.JCode.j_resh7
  .nil)) 29941292631815283 Threshold.JCode.j_roots
  (.node (.node (.node .nil 29941292632206948 Threshold.JCode.j_round
  .nil) 29941296758940787 Threshold.JCode.j_sends
  .nil) 29941296809342839 Threshold.JCode.j_showw
  (.node (.node .nil 29941296825593459 Threshold.JCode.j_signs
  .nil) 29941296826836299 Threshold.JCode.j_sizeK
  .nil)))))) 29941296876053605 Threshold.JCode.j_slide
  (.node (.node (.node (.node (.node (.node (.node .nil 29941296876450865 Threshold.JCode.j_slot1
  .nil) 29941296876450931 Threshold.JCode.j_slots
  .nil) 29941296943360372 Threshold.JCode.j_split
  (.node (.node .nil 29941297010012211 Threshold.JCode.j_step3
  .nil) 29941297010012240 Threshold.JCode.j_stepP
  .nil)) 29941297010012246 Threshold.JCode.j_stepV
  (.node (.node (.node .nil 29941301054172513 Threshold.JCode.j_terma
  .nil) 29941301054172514 Threshold.JCode.j_termb
  .nil) 29941309576604004 Threshold.JCode.j_valid
  (.node (.node .nil 29941309778128500 Threshold.JCode.j_vmont
  .nil) 30504169537236583 Threshold.JCode.l_among
  .nil))) 30504173866151524 Threshold.JCode.l_bound
  (.node (.node (.node (.node .nil 30504177992756339 Threshold.JCode.l_cells
  .nil) 30504220941972595 Threshold.JCode.l_meets
  .nil) 30504246711772275 Threshold.JCode.l_seeds
  (.node (.node .nil 32497644331152178 Threshold.Code.store32
  .nil) 7664952166279246434 Threshold.JCode.j_absorb
  .nil)) 7664952247632159095 Threshold.JCode.j_audraw
  (.node (.node (.node .nil 7664954407949790513 Threshold.JCode.j_claim1
  .nil) 7664954407949790514 Threshold.JCode.j_claim2
  .nil) 7664955477396834670 Threshold.JCode.j_dealIn
  (.node (.node .nil 7664955494677181555 Threshold.JCode.j_digits
  .nil) 7664955494895215986 Threshold.JCode.j_dither
  .nil)))) 7664956581338051444 Threshold.JCode.j_efirst
  (.node (.node (.node (.node (.node .nil 7664957693885641803 Threshold.JCode.j_firstK
  .nil) 7664963174378201456 Threshold.JCode.j_keyCap
  .nil) 7664963174378463597 Threshold.JCode.j_keyGam
  (.node (.node .nil 7664963174378993012 Threshold.JCode.j_keyOut
  .nil) 7664963174379251047 Threshold.JCode.j_keySeg
  .nil)) 7664964290972247396 Threshold.JCode.j_listed
  (.node (.node (.node .nil 7664965356123546980 Threshold.JCode.j_masked
  .nil) 7664966472899523688 Threshold.JCode.j_nextth
  .nil) 7664966532709311603 Threshold.JCode.j_nseeds
  (.node (.node .nil 7664967567780634978 Threshold.JCode.j_oddtab
  .nil) 7664967619336627556 Threshold.JCode.j_opened
  .nil))) 7664968654640999795 Threshold.JCode.j_params
  (.node (.node (.node (.node .nil 7664968663181127283 Threshold.JCode.j_pcoins
  .nil) 7664968675965956980 Threshold.JCode.j_pfirst
  .nil) 7664968701600556403 Threshold.JCode.j_places
  (.node (.node .nil 7664968714620400755 Threshold.JCode.j_points
  .nil) 7664968714854691443 Threshold.JCode.j_powers
  .nil)) 7664968719015901560 Threshold.JCode.j_ppolyx
  (.node (.node (.node .nil 7664968731984228400 Threshold.JCode.j_pstep0
  .nil) 7664968731984228401 Threshold.JCode.j_pstep1
  .nil) 7664968731984228462 Threshold.JCode.j_pstepn
  (.node (.node .nil 7664968748979479863 Threshold.JCode.j_pwide7
  .nil) 7664968748979479864 Threshold.JCode.j_pwide8
  .nil))))) 7664969840002757997 Threshold.JCode.j_quorum
  (.node (.node (.node (.node (.node (.node .nil 7664970870911492460 Threshold.JCode.j_reveal
  .nil) 7664970913744712561 Threshold.JCode.j_rootsq
  .nil) 7664970913844978737 Threshold.JCode.j_round1
  (.node (.node .nil 7664970913878865261 Threshold.JCode.j_rowsum
  .nil) 7664971970105011812 Threshold.JCode.j_second
  .nil)) 7664971970137843044 Threshold.JCode.j_seeded
  (.node (.node (.node .nil 7664971982956553587 Threshold.JCode.j_shares
  .nil) 7664972000371437684 Threshold.JCode.j_slotpt
  .nil) 7664973052687902068 Threshold.JCode.j_target
  (.node (.node .nil 7664974208000156523 Threshold.JCode.j_unpack
  .nil) 7664975328768519269 Threshold.JCode.j_vscale
  .nil))) 7738700813193404262 Threshold.Lang.Kp.keccak_f
  (.node (.node (.node (.node .nil 1962228602213590066790 Threshold.JCode.j_dealOff
  .nil) 1962228602213590070644 Threshold.JCode.j_dealOut
  .nil) 1962228602213591511667 Threshold.JCode.j_dealers
  (.node (.node .nil 1962230572640870822509 Threshold.JCode.j_keyForm
  .nil) 1962230572640904375396 Threshold.JCode.j_keyHold
  .nil)) 1962230572640970830707 Threshold.JCode.j_keyLess
  (.node (.node (.node .nil 1962230572641038197611 Threshold.JCode.j_keyPick
  .nil) 1962230572641089250672 Threshold.JCode.j_keyStep
  .nil) 1962230572641105897840 Threshold.JCode.j_keyTrip
  (.node (.node .nil 1962230572641138338931 Threshold.JCode.j_keyVals
  .nil) 1962231699559439234163 Threshold.JCode.j_offsets
  .nil)))) 1962231988709522894447 Threshold.JCode.j_pmaskno
  (.node (.node (.node (.node (.node .nil 1962231995340868250725 Threshold.JCode.j_psingle
  .nil) 1962232560511186072173 Threshold.JCode.j_runform
  .nil) 1962232824355288544371 Threshold.JCode.j_seedpts
  (.node (.node .nil 1962232824363962231156 Threshold.JCode.j_seginit
  .nil) 1962232832095088304482 Threshold.JCode.j_slottab
  .nil)) 1962232837618097350003 Threshold.JCode.j_squares
  (.node (.node (.node .nil 1962232841934739698539 Threshold.JCode.j_submask
  .nil) 1962233397248040070007 Threshold.JCode.j_unpackw
  .nil) 1962233397261110310003 Threshold.JCode.j_unslots
  (.node (.node .nil 502330522166679108024179 Threshold.JCode.j_dealRows
  .nil) 502331026596050095797107 Threshold.JCode.j_keyCross
  .nil))) 502331026596105644765811 Threshold.JCode.j_keyPairs
  (.node (.node (.node (.node .nil 502331533809744530206311 Threshold.JCode.j_rounding
  .nil) 502331603034953900586867 Threshold.JCode.j_seedrows
  .nil) 545146210335135408615282 Threshold.Lang.Kp.sponge_xor
  (.node (.node .nil 545219998435105577201253 Threshold.Lang.Kp.store_lane
  .nil) 128596798934750866247610995 Threshold.JCode.j_npartners
  .nil)) 128596834752162397747441524 Threshold.JCode.j_partySlot
  (.node (.node (.node .nil 139557429845794664504189284 Threshold.Lang.Kp.sponge_read
  .nil) 35726702040523434117619085940 Threshold.Lang.Kp.sponge_start
  .nil) 9146035722373999114242269082210 Threshold.Lang.Kp.sponge_absorb
  (.node .nil 2341385144927743778329071561570917 Threshold.Lang.Kp.sponge_squeeze
  .nil))))))))
def linkT : Tr Proc :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 6971243 Threshold.JCode.j_k.link
  .nil) 1668511074 Threshold.Code.csub.link
  (.node .nil 1784638258 Threshold.JCode.j_k2.link
  .nil)) 1784638260 Threshold.JCode.j_k4.link
  (.node (.node .nil 1784638262 Threshold.JCode.j_k6.link
  .nil) 1784638263 Threshold.JCode.j_k7.link
  .nil)) 1784638564 Threshold.JCode.j_ld.link
  (.node (.node (.node .nil 1784639538 Threshold.JCode.j_p2.link
  .nil) 1784639539 Threshold.JCode.j_p3.link
  .nil) 1784639540 Threshold.JCode.j_p4.link
  (.node (.node .nil 1784639542 Threshold.JCode.j_p6.link
  .nil) 1784639543 Threshold.JCode.j_p7.link
  .nil))) 1784639607 Threshold.JCode.j_pw.link
  (.node (.node (.node (.node .nil 1784640372 Threshold.JCode.j_st.link
  .nil) 1784640631 Threshold.JCode.j_tw.link
  .nil) 1784640880 Threshold.JCode.j_up.link
  (.node (.node .nil 1784641396 Threshold.JCode.j_wt.link
  .nil) 1836412017 Threshold.Code.mulq.link
  .nil)) 1885430635 Threshold.Code.pack.link
  (.node (.node (.node .nil 1918855534 Threshold.JCode.r_in.link
  .nil) 1918859106 Threshold.JCode.r_wb.link
  .nil) 1919247473 Threshold.Code.redq.link
  (.node (.node .nil 1935764837 Threshold.Code.same.link
  .nil) 422575042681 Threshold.Code.bcopy.link
  .nil)))) 422960263791 Threshold.Code.bzero.link
  (.node (.node (.node (.node (.node .nil 456866751588 Threshold.JCode.j_add.link
  .nil) 456866882926 Threshold.JCode.j_cen.link
  .nil) 456866884427 Threshold.JCode.j_ckK.link
  (.node (.node .nil 456866884432 Threshold.JCode.j_ckP.link
  .nil) 456866885484 Threshold.JCode.j_col.link
  .nil)) 456866948724 Threshold.JCode.j_dft.link
  (.node (.node (.node .nil 456866951028 Threshold.JCode.j_dot.link
  .nil) 456867013241 Threshold.JCode.j_eby.link
  .nil) 456867015796 Threshold.JCode.j_elt.link
  (.node (.node .nil 456867078514 Threshold.JCode.j_far.link
  .nil) 456867080564 Threshold.JCode.j_fit.link
  .nil))) 456867209572 Threshold.JCode.j_had.link
  (.node (.node (.node (.node .nil 456867275891 Threshold.JCode.j_ids.link
  .nil) 456867278454 Threshold.JCode.j_inv.link
  .nil) 456867471719 Threshold.JCode.j_lag.link
  (.node (.node .nil 456867472435 Threshold.JCode.j_ld3.link
  .nil) 456867472436 Threshold.JCode.j_ld4.link
  .nil)) 456867476340 Threshold.JCode.j_lst.link
  (.node (.node (.node .nil 456867537255 Threshold.JCode.j_mag.link
  .nil) 456867537272 Threshold.JCode.j_max.link
  .nil) 456867542380 Threshold.JCode.j_mul.link
  (.node (.node .nil 456867603815 Threshold.JCode.j_neg.link
  .nil) 456867607917 Threshold.JCode.j_num.link
  .nil))))) 456867669092 Threshold.JCode.j_odd.link
  (.node (.node (.node (.node (.node (.node .nil 456867669606 Threshold.JCode.j_off.link
  .nil) 456867670885 Threshold.JCode.j_oke.link
  .nil) 456867670896 Threshold.JCode.j_okp.link
  (.node (.node .nil 456867670897 Threshold.JCode.j_okq.link
  .nil) 456867670900 Threshold.JCode.j_okt.link
  .nil)) 456867670902 Threshold.JCode.j_okv.link
  (.node (.node (.node .nil 456867670903 Threshold.JCode.j_okw.link
  .nil) 456867733860 Threshold.JCode.j_pad.link
  .nil) 456867736674 Threshold.JCode.j_plb.link
  (.node (.node .nil 456867736676 Threshold.JCode.j_pld.link
  .nil) 456867736930 Threshold.JCode.j_pmb.link
  .nil))) 456867736952 Threshold.JCode.j_pmx.link
  (.node (.node (.node (.node .nil 456867737142 Threshold.JCode.j_pn6.link
  .nil) 456867737187 Threshold.JCode.j_pnc.link
  .nil) 456867737200 Threshold.JCode.j_pnp.link
  (.node (.node .nil 456867737448 Threshold.JCode.j_poh.link
  .nil) 456867737463 Threshold.JCode.j_pow.link
  .nil)) 456867738471 Threshold.JCode.j_psg.link
  (.node (.node (.node .nil 456867738481 Threshold.JCode.j_psq.link
  .nil) 456867738484 Threshold.JCode.j_pst.link
  .nil) 456867738724 Threshold.JCode.j_ptd.link
  (.node (.node .nil 456867738739 Threshold.JCode.j_pts.link
  .nil) 456867738990 Threshold.JCode.j_pun.link
  .nil)))) 456867738992 Threshold.JCode.j_pup.link
  (.node (.node (.node (.node (.node .nil 456867739746 Threshold.JCode.j_pxb.link
  .nil) 456867865956 Threshold.JCode.j_red.link
  .nil) 456867868535 Threshold.JCode.j_row.link
  (.node (.node .nil 456867931508 Threshold.JCode.j_set.link
  .nil) 456867932014 Threshold.JCode.j_sgn.link
  .nil)) 456867935283 Threshold.JCode.j_st3.link
  (.node (.node (.node .nil 456867935284 Threshold.JCode.j_st4.link
  .nil) 456867935288 Threshold.JCode.j_st8.link
  .nil) 456867935586 Threshold.JCode.j_sub.link
  (.node (.node .nil 456867935597 Threshold.JCode.j_sum.link
  .nil) 456868001647 Threshold.JCode.j_two.link
  .nil))) 456868065395 Threshold.JCode.j_ups.link
  (.node (.node (.node (.node .nil 456868132208 Threshold.JCode.j_vup.link
  .nil) 465457870189 Threshold.JCode.l_sum.link
  .nil) 465458196338 Threshold.JCode.l_xor.link
  (.node (.node .nil 116957888406647 Threshold.JCode.j_addw.link
  .nil) 116957889720441 Threshold.JCode.j_axpy.link
  .nil)) 116957905514102 Threshold.JCode.j_binv.link
  (.node (.node (.node .nil 116957905515635 Threshold.JCode.j_bits.link
  .nil) 116957921962358 Threshold.JCode.j_cdiv.link
  .nil) 116957921963892 Threshold.JCode.j_cdot.link
  (.node (.node .nil 116957922157935 Threshold.JCode.j_cgeo.link
  .nil) 116957922413360 Threshold.JCode.j_ckK0.link
  .nil)))))) 116957922414640 Threshold.JCode.j_ckP0.link
  (.node (.node (.node (.node (.node (.node (.node .nil 116957922683246 Threshold.JCode.j_coin.link
  .nil) 116957922684258 Threshold.JCode.j_comb.link
  (.node .nil 116957922685049 Threshold.JCode.j_copy.link
  .nil)) 116957922685541 Threshold.JCode.j_core.link
  (.node (.node .nil 116957922944359 Threshold.JCode.j_cseg.link
  .nil) 116957922948450 Threshold.JCode.j_csub.link
  .nil)) 116957923010917 Threshold.JCode.j_ctie.link
  (.node (.node (.node .nil 116957938806377 Threshold.JCode.j_deni.link
  .nil) 116957938806387 Threshold.JCode.j_dens.link
  .nil) 116957939463217 Threshold.JCode.j_dot1.link
  (.node (.node .nil 116957939463276 Threshold.JCode.j_dotl.link
  .nil) 116957939464046 Threshold.JCode.j_down.link
  .nil))) 116957939655031 Threshold.JCode.j_draw.link
  (.node (.node (.node (.node .nil 116957955518324 Threshold.JCode.j_edot.link
  .nil) 116957955845750 Threshold.JCode.j_einv.link
  .nil) 116957956109676 Threshold.JCode.j_emul.link
  (.node (.node .nil 116957956304759 Threshold.JCode.j_epow.link
  .nil) 116957972624499 Threshold.JCode.j_fits.link
  .nil)) 116957973017197 Threshold.JCode.j_form.link
  (.node (.node (.node .nil 116957989990263 Threshold.JCode.j_grow.link
  .nil) 116958005650535 Threshold.JCode.j_hadg.link
  .nil) 116958005653092 Threshold.JCode.j_hand.link
  (.node (.node .nil 116958056249652 Threshold.JCode.j_key4.link
  .nil) 116958056249653 Threshold.JCode.j_key5.link
  .nil)))) 116958056249654 Threshold.JCode.j_key6.link
  (.node (.node (.node (.node (.node .nil 116958056249683 Threshold.JCode.j_keyS.link
  .nil) 116958056375663 Threshold.JCode.j_kgeo.link
  .nil) 116958057162087 Threshold.JCode.j_kseg.link
  (.node (.node .nil 116958072760169 Threshold.JCode.j_lagi.link
  .nil) 116958072760178 Threshold.JCode.j_lagr.link
  .nil)) 116958072761957 Threshold.JCode.j_lane.link
  (.node (.node (.node .nil 116958072764722 Threshold.JCode.j_lay2.link
  .nil) 116958072764723 Threshold.JCode.j_lay3.link
  .nil) 116958073024112 Threshold.JCode.j_lenp.link
  (.node (.node .nil 116958073287540 Threshold.JCode.j_list.link
  .nil) 116958073940327 Threshold.JCode.j_lsig.link
  .nil))) 116958090066037 Threshold.JCode.j_mixu.link
  (.node (.node (.node (.node .nil 116958090456692 Threshold.JCode.j_mont.link
  .nil) 116958107234925 Threshold.JCode.j_norm.link
  .nil) 116958107626867 Threshold.JCode.j_nums.link
  (.node (.node .nil 116958123287660 Threshold.JCode.j_oddl.link
  .nil) 116958123419211 Threshold.JCode.j_offK.link
  .nil)) 116958139868011 Threshold.JCode.j_pack.link
  (.node (.node (.node .nil 116958139868279 Threshold.JCode.j_padw.link
  .nil) 116958139869554 Threshold.JCode.j_pair.link
  .nil) 116958140001648 Threshold.JCode.j_pcmp.link
  (.node (.node .nil 116958140001908 Threshold.JCode.j_pcnt.link
  .nil) 116958140002162 Threshold.JCode.j_pcor.link
  .nil))))) 116958140135540 Threshold.JCode.j_pext.link
  (.node (.node (.node (.node (.node (.node .nil 116958140261748 Threshold.JCode.j_pget.link
  .nil) 116958140326260 Threshold.JCode.j_phat.link
  .nil) 116958140526438 Threshold.JCode.j_pkof.link
  (.node (.node .nil 116958140588398 Threshold.JCode.j_plan.link
  .nil) 116958140593523 Threshold.JCode.j_plus.link
  .nil)) 116958140655992 Threshold.JCode.j_pmix.link
  (.node (.node (.node .nil 116958140786278 Threshold.JCode.j_poff.link
  .nil) 116958140790132 Threshold.JCode.j_pout.link
  .nil) 116958140850546 Threshold.JCode.j_ppar.link
  (.node (.node .nil 116958140855668 Threshold.JCode.j_pput.link
  .nil) 116958140982643 Threshold.JCode.j_pres.link
  .nil))) 116958140982644 Threshold.JCode.j_pret.link
  (.node (.node (.node (.node .nil 116958141048167 Threshold.JCode.j_pseg.link
  .nil) 116958141051491 Threshold.JCode.j_psrc.link
  .nil) 116958141116275 Threshold.JCode.j_ptos.link
  (.node (.node .nil 116958173425259 Threshold.JCode.j_rank.link
  .nil) 116958173684068 Threshold.JCode.j_read.link
  .nil)) 116958173684835 Threshold.JCode.j_redc.link
  (.node (.node (.node .nil 116958173684848 Threshold.JCode.j_redp.link
  .nil) 116958173684849 Threshold.JCode.j_redq.link
  .nil) 116958173688692 Threshold.JCode.j_rest.link
  (.node (.node .nil 116958174343021 Threshold.JCode.j_room.link
  .nil) 116958174345016 Threshold.JCode.j_row8.link
  .nil)))) 116958174345067 Threshold.JCode.j_rowk.link
  (.node (.node (.node (.node (.node .nil 116958174345072 Threshold.JCode.j_rowp.link
  .nil) 116958174345073 Threshold.JCode.j_rowq.link
  .nil) 116958174345075 Threshold.JCode.j_rows.link
  (.node (.node .nil 116958190202213 Threshold.JCode.j_same.link
  .nil) 116958190729829 Threshold.JCode.j_size.link
  .nil)) 116958191445360 Threshold.JCode.j_step.link
  (.node (.node (.node .nil 116958191448685 Threshold.JCode.j_strm.link
  .nil) 116958206978412 Threshold.JCode.j_tail.link
  .nil) 116958206980971 Threshold.JCode.j_task.link
  (.node (.node .nil 116958207176564 Threshold.JCode.j_tdot.link
  .nil) 116958207897451 Threshold.JCode.j_took.link
  .nil))) 116958208291438 Threshold.JCode.j_turn.link
  (.node (.node (.node (.node .nil 116958224934244 Threshold.JCode.j_used.link
  .nil) 116958240531556 Threshold.JCode.j_vadd.link
  .nil) 116958241056119 Threshold.JCode.j_view.link
  (.node (.node .nil 116958241715554 Threshold.JCode.j_vsub.link
  .nil) 116958307906159 Threshold.JCode.j_zero.link
  .nil)) 119156928246373 Threshold.JCode.l_bare.link
  (.node (.node (.node .nil 119157028908134 Threshold.JCode.l_half.link
  .nil) 119157029167460 Threshold.JCode.l_head.link
  .nil) 119157079505267 Threshold.JCode.l_keys.link
  (.node (.node .nil 119157096279667 Threshold.JCode.l_lens.link
  .nil) 119157213985381 Threshold.JCode.l_size.link
  .nil))))))) 119157230499956 Threshold.JCode.l_text.link
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 119157230757220 Threshold.JCode.l_tied.link
  .nil) 119157263789171 Threshold.JCode.l_vals.link
  (.node .nil 119225631126322 Threshold.Code.load32.link
  .nil)) 119225631127092 Threshold.Code.load64.link
  (.node (.node .nil 125754149266800 Threshold.JCode.r_keep.link
  .nil) 125754183086963 Threshold.JCode.r_miss.link
  .nil)) 125754283746932 Threshold.JCode.r_sift.link
  (.node (.node (.node .nil 125754284467568 Threshold.JCode.r_step.link
  .nil) 29941219483346277 Threshold.JCode.j_agree.link
  .nil) 29941219717310836 Threshold.JCode.j_audit.link
  (.node (.node .nil 29941223811605619 Threshold.JCode.j_binds.link
  .nil) 29941223861612132 Threshold.JCode.j_blind.link
  .nil))) 29941224080434547 Threshold.JCode.j_bytes.link
  (.node (.node (.node (.node .nil 29941228055916132 Threshold.JCode.j_cfind.link
  .nil) 29941228088945006 Threshold.JCode.j_chain.link
  .nil) 29941228173751909 Threshold.JCode.j_cmove.link
  (.node (.node .nil 29941228206646899 Threshold.JCode.j_coefs.link
  .nil) 29941228207170167 Threshold.JCode.j_combw.link
  .nil)) 29941228207173483 Threshold.JCode.j_comok.link
  (.node (.node (.node .nil 29941228207697524 Threshold.JCode.j_count.link
  .nil) 29941228207760754 Threshold.JCode.j_cover.link
  .nil) 29941228257638259 Threshold.JCode.j_crows.link
  (.node (.node .nil 29941228290271596 Threshold.JCode.j_ctail.link
  .nil) 29941236696049780 Threshold.JCode.j_eight.link
  .nil)))) 29941236763684468 Threshold.JCode.j_emont.link
  (.node (.node (.node (.node (.node .nil 29941236779808884 Threshold.JCode.j_enext.link
  .nil) 29941236780790393 Threshold.JCode.j_entry.link
  .nil) 29941236847572851 Threshold.JCode.j_erows.link
  (.node (.node .nil 29941236913761329 Threshold.JCode.j_eval1.link
  .nil) 29941241092006961 Threshold.JCode.j_fold1.link
  .nil)) 29941241092006962 Threshold.JCode.j_fold2.link
  (.node (.node (.node .nil 29941245152686963 Threshold.JCode.j_gauss.link
  .nil) 29941245437507378 Threshold.JCode.j_grow2.link
  .nil) 29941262399910193 Threshold.JCode.j_key11.link
  (.node (.node .nil 29941262399910194 Threshold.JCode.j_key12.link
  .nil) 29941262399910198 Threshold.JCode.j_key16.link
  .nil))) 29941262533490277 Threshold.JCode.j_kmove.link
  (.node (.node (.node (.node .nil 29941266694501200 Threshold.JCode.j_lessP.link
  .nil) 29941266694501206 Threshold.JCode.j_lessV.link
  .nil) 29941266861942641 Threshold.JCode.j_longq.link
  (.node (.node .nil 29941271056901476 Threshold.JCode.j_mixed.link
  .nil) 29941271156913264 Threshold.JCode.j_montp.link
  .nil)) 29941271156913271 Threshold.JCode.j_montw.link
  (.node (.node (.node .nil 29941275284763723 Threshold.JCode.j_nextK.link
  .nil) 29941275284763730 Threshold.JCode.j_nextR.link
  .nil) 29941275552478053 Threshold.JCode.j_numse.link
  (.node (.node .nil 29941283806210935 Threshold.JCode.j_packw.link
  .nil) 29941283807196275 Threshold.JCode.j_parts.link
  .nil))))) 29941283822855019 Threshold.JCode.j_pback.link
  (.node (.node (.node (.node (.node (.node .nil 29941283823383667 Threshold.JCode.j_pbits.link
  .nil) 29941283839896684 Threshold.JCode.j_pcell.link
  .nil) 29941283840553586 Threshold.JCode.j_pcorr.link
  (.node (.node .nil 29941283856671084 Threshold.JCode.j_pdeal.link
  .nil) 29941283856936307 Threshold.JCode.j_pdims.link
  .nil)) 29941283857329765 Threshold.JCode.j_pdone.link
  (.node (.node (.node .nil 29941283873452659 Threshold.JCode.j_peers.link
  .nil) 29941283890490476 Threshold.JCode.j_pfill.link
  .nil) 29941283890885229 Threshold.JCode.j_pform.link
  (.node (.node .nil 29941283990629963 Threshold.JCode.j_planK.link
  .nil) 29941283990631284 Threshold.JCode.j_plast.link
  .nil))) 29941283991545652 Threshold.JCode.j_plog4.link
  (.node (.node (.node (.node .nil 29941283991545653 Threshold.JCode.j_plog5.link
  .nil) 29941283991545654 Threshold.JCode.j_plog6.link
  .nil) 29941283991545717 Threshold.JCode.j_plogu.link
  (.node (.node .nil 29941284007408491 Threshold.JCode.j_pmask.link
  .nil) 29941284007934069 Threshold.JCode.j_pmixu.link
  .nil)) 29941284008326757 Threshold.JCode.j_pmove.link
  (.node (.node (.node .nil 29941284024449140 Threshold.JCode.j_pnext.link
  .nil) 29941284024708709 Threshold.JCode.j_pnine.link
  .nil) 29941284025296244 Threshold.JCode.j_pnret.link
  (.node (.node .nil 29941284025365869 Threshold.JCode.j_pnsum.link
  .nil) 29941284041942382 Threshold.JCode.j_popen.link
  .nil)))) 29941284058456430 Threshold.JCode.j_pplan.link
  (.node (.node (.node (.node (.node .nil 29941284058655865 Threshold.JCode.j_ppoly.link
  .nil) 29941284091553651 Threshold.JCode.j_pregs.link
  .nil) 29941284092213107 Threshold.JCode.j_prows.link
  (.node (.node .nil 29941284108198260 Threshold.JCode.j_pscat.link
  .nil) 29941284108592229 Threshold.JCode.j_pside.link
  .nil)) 29941284108597861 Threshold.JCode.j_psize.link
  (.node (.node (.node .nil 29941284109380979 Threshold.JCode.j_psums.link
  .nil) 29941284109380981 Threshold.JCode.j_psumu.link
  .nil) 29941284142855732 Threshold.JCode.j_put64.link
  (.node (.node .nil 29941284176164194 Threshold.JCode.j_pwpub.link
  .nil) 29941284176360813 Threshold.JCode.j_pwsum.link
  .nil))) 29941292464302132 Threshold.JCode.j_resh4.link
  (.node (.node (.node (.node .nil 29941292464302134 Threshold.JCode.j_resh6.link
  .nil) 29941292464302135 Threshold.JCode.j_resh7.link
  .nil) 29941292631815283 Threshold.JCode.j_roots.link
  (.node (.node .nil 29941292632206948 Threshold.JCode.j_round.link
  .nil) 29941296758940787 Threshold.JCode.j_sends.link
  .nil)) 29941296809342839 Threshold.JCode.j_showw.link
  (.node (.node (.node .nil 29941296825593459 Threshold.JCode.j_signs.link
  .nil) 29941296826836299 Threshold.JCode.j_sizeK.link
  .nil) 29941296876053605 Threshold.JCode.j_slide.link
  (.node (.node .nil 29941296876450865 Threshold.JCode.j_slot1.link
  .nil) 29941296876450931 Threshold.JCode.j_slots.link
  .nil)))))) 29941296943360372 Threshold.JCode.j_split.link
  (.node (.node (.node (.node (.node (.node (.node .nil 29941297010012211 Threshold.JCode.j_step3.link
  .nil) 29941297010012240 Threshold.JCode.j_stepP.link
  (.node .nil 29941297010012246 Threshold.JCode.j_stepV.link
  .nil)) 29941301054172513 Threshold.JCode.j_terma.link
  (.node (.node .nil 29941301054172514 Threshold.JCode.j_termb.link
  .nil) 29941309576604004 Threshold.JCode.j_valid.link
  .nil)) 29941309778128500 Threshold.JCode.j_vmont.link
  (.node (.node (.node .nil 30504169537236583 Threshold.JCode.l_among.link
  .nil) 30504173866151524 Threshold.JCode.l_bound.link
  .nil) 30504177992756339 Threshold.JCode.l_cells.link
  (.node (.node .nil 30504220941972595 Threshold.JCode.l_meets.link
  .nil) 30504246711772275 Threshold.JCode.l_seeds.link
  .nil))) 32497644331152178 Threshold.Code.store32.link
  (.node (.node (.node (.node .nil 7664952166279246434 Threshold.JCode.j_absorb.link
  .nil) 7664952247632159095 Threshold.JCode.j_audraw.link
  .nil) 7664954407949790513 Threshold.JCode.j_claim1.link
  (.node (.node .nil 7664954407949790514 Threshold.JCode.j_claim2.link
  .nil) 7664955477396834670 Threshold.JCode.j_dealIn.link
  .nil)) 7664955494677181555 Threshold.JCode.j_digits.link
  (.node (.node (.node .nil 7664955494895215986 Threshold.JCode.j_dither.link
  .nil) 7664956581338051444 Threshold.JCode.j_efirst.link
  .nil) 7664957693885641803 Threshold.JCode.j_firstK.link
  (.node (.node .nil 7664963174378201456 Threshold.JCode.j_keyCap.link
  .nil) 7664963174378463597 Threshold.JCode.j_keyGam.link
  .nil)))) 7664963174378993012 Threshold.JCode.j_keyOut.link
  (.node (.node (.node (.node (.node .nil 7664963174379251047 Threshold.JCode.j_keySeg.link
  .nil) 7664964290972247396 Threshold.JCode.j_listed.link
  .nil) 7664965356123546980 Threshold.JCode.j_masked.link
  (.node (.node .nil 7664966472899523688 Threshold.JCode.j_nextth.link
  .nil) 7664966532709311603 Threshold.JCode.j_nseeds.link
  .nil)) 7664967567780634978 Threshold.JCode.j_oddtab.link
  (.node (.node (.node .nil 7664967619336627556 Threshold.JCode.j_opened.link
  .nil) 7664968654640999795 Threshold.JCode.j_params.link
  .nil) 7664968663181127283 Threshold.JCode.j_pcoins.link
  (.node (.node .nil 7664968675965956980 Threshold.JCode.j_pfirst.link
  .nil) 7664968701600556403 Threshold.JCode.j_places.link
  .nil))) 7664968714620400755 Threshold.JCode.j_points.link
  (.node (.node (.node (.node .nil 7664968714854691443 Threshold.JCode.j_powers.link
  .nil) 7664968719015901560 Threshold.JCode.j_ppolyx.link
  .nil) 7664968731984228400 Threshold.JCode.j_pstep0.link
  (.node (.node .nil 7664968731984228401 Threshold.JCode.j_pstep1.link
  .nil) 7664968731984228462 Threshold.JCode.j_pstepn.link
  .nil)) 7664968748979479863 Threshold.JCode.j_pwide7.link
  (.node (.node (.node .nil 7664968748979479864 Threshold.JCode.j_pwide8.link
  .nil) 7664969840002757997 Threshold.JCode.j_quorum.link
  .nil) 7664970870911492460 Threshold.JCode.j_reveal.link
  (.node (.node .nil 7664970913744712561 Threshold.JCode.j_rootsq.link
  .nil) 7664970913844978737 Threshold.JCode.j_round1.link
  .nil))))) 7664970913878865261 Threshold.JCode.j_rowsum.link
  (.node (.node (.node (.node (.node (.node .nil 7664971970105011812 Threshold.JCode.j_second.link
  .nil) 7664971970137843044 Threshold.JCode.j_seeded.link
  .nil) 7664971982956553587 Threshold.JCode.j_shares.link
  (.node (.node .nil 7664972000371437684 Threshold.JCode.j_slotpt.link
  .nil) 7664973052687902068 Threshold.JCode.j_target.link
  .nil)) 7664974208000156523 Threshold.JCode.j_unpack.link
  (.node (.node (.node .nil 7664975328768519269 Threshold.JCode.j_vscale.link
  .nil) 7738700813193404262 Threshold.Lang.Kp.keccak_f
  .nil) 1962228602213590066790 Threshold.JCode.j_dealOff.link
  (.node (.node .nil 1962228602213590070644 Threshold.JCode.j_dealOut.link
  .nil) 1962228602213591511667 Threshold.JCode.j_dealers.link
  .nil))) 1962230572640870822509 Threshold.JCode.j_keyForm.link
  (.node (.node (.node (.node .nil 1962230572640904375396 Threshold.JCode.j_keyHold.link
  .nil) 1962230572640970830707 Threshold.JCode.j_keyLess.link
  .nil) 1962230572641038197611 Threshold.JCode.j_keyPick.link
  (.node (.node .nil 1962230572641089250672 Threshold.JCode.j_keyStep.link
  .nil) 1962230572641105897840 Threshold.JCode.j_keyTrip.link
  .nil)) 1962230572641138338931 Threshold.JCode.j_keyVals.link
  (.node (.node (.node .nil 1962231699559439234163 Threshold.JCode.j_offsets.link
  .nil) 1962231988709522894447 Threshold.JCode.j_pmaskno.link
  .nil) 1962231995340868250725 Threshold.JCode.j_psingle.link
  (.node (.node .nil 1962232560511186072173 Threshold.JCode.j_runform.link
  .nil) 1962232824355288544371 Threshold.JCode.j_seedpts.link
  .nil)))) 1962232824363962231156 Threshold.JCode.j_seginit.link
  (.node (.node (.node (.node (.node .nil 1962232832095088304482 Threshold.JCode.j_slottab.link
  .nil) 1962232837618097350003 Threshold.JCode.j_squares.link
  .nil) 1962232841934739698539 Threshold.JCode.j_submask.link
  (.node (.node .nil 1962233397248040070007 Threshold.JCode.j_unpackw.link
  .nil) 1962233397261110310003 Threshold.JCode.j_unslots.link
  .nil)) 502330522166679108024179 Threshold.JCode.j_dealRows.link
  (.node (.node (.node .nil 502331026596050095797107 Threshold.JCode.j_keyCross.link
  .nil) 502331026596105644765811 Threshold.JCode.j_keyPairs.link
  .nil) 502331533809744530206311 Threshold.JCode.j_rounding.link
  (.node (.node .nil 502331603034953900586867 Threshold.JCode.j_seedrows.link
  .nil) 544997626729385495519025 (hasher .shake256 1)
  .nil))) 545146210335135408615282 Threshold.Lang.Kp.sponge_xor
  (.node (.node (.node (.node .nil 545219998435105577201253 Threshold.Lang.Kp.store_lane
  .nil) 120228653768577673791430450 (hasher .cshake 2)
  .nil) 120228653768577673791430451 (hasher .cshake 3)
  (.node (.node .nil 120228653768577673791430452 (hasher .cshake 4)
  .nil) 120228653768577673791430455 (hasher .cshake 7)
  .nil)) 128596798934750866247610995 Threshold.JCode.j_npartners.link
  (.node (.node (.node .nil 128596834752162397747441524 Threshold.JCode.j_partySlot.link
  .nil) 139557429845794664504189284 Threshold.Lang.Kp.sponge_read
  .nil) 35726702040523434117619085940 Threshold.Lang.Kp.sponge_start
  (.node (.node .nil 9146035722373999114242269082210 Threshold.Lang.Kp.sponge_absorb
  .nil) 2341385144927743778329071561570917 Threshold.Lang.Kp.sponge_squeeze
  .nil))))))))
def tableT : Tr Table :=
  (.node (.node (.node (.node (.node .nil 116958023284293 Threshold.JCode.j_invE
  .nil) 116958056249684 Threshold.JCode.j_keyT
  .nil) 116958141314132 Threshold.JCode.j_pwtT
  (.node .nil 116958174345044 Threshold.JCode.j_rowT
  .nil)) 29941228207498580 Threshold.JCode.j_coreT
  (.node (.node .nil 29941283840947284 Threshold.JCode.j_pcutT
  .nil) 29941284008324692 Threshold.JCode.j_pmonT
  (.node .nil 29941284042388052 Threshold.JCode.j_pow2T
  .nil))) 29941292732278081 Threshold.JCode.j_ruleA
  (.node (.node (.node (.node .nil 29941292732278094 Threshold.JCode.j_ruleN
  .nil) 7664954390769921601 Threshold.JCode.j_chainA
  .nil) 7664968658651931988 Threshold.JCode.j_pbaseT
  (.node .nil 7664968663181127252 Threshold.JCode.j_pcoinT
  .nil)) 7664973052537227369 Threshold.JCode.j_tailHi
  (.node (.node .nil 7664973052537228399 Threshold.JCode.j_tailLo
  .nil) 1981107408177511494243 Threshold.Lang.Kp.keccak_rc
  (.node .nil 30778535364755934235957752436 Threshold.Lang.Kp.cshake_start
  .nil))))
def costT : Tr Nat :=
  (.node (.node (.node (.node (.node (.node .nil 1784638258 134217728
  .nil) 1784638260 134217728
  (.node .nil 1784639538 134217728
  .nil)) 1784639540 134217728
  (.node (.node .nil 456866884427 134217728
  .nil) 456866884432 134217728
  .nil)) 456867275891 4
  (.node (.node (.node .nil 456867733860 16384
  .nil) 456867935597 134217728
  (.node .nil 116957939655031 64
  .nil)) 116958005653092 147456
  (.node (.node .nil 116958139868279 134217728
  .nil) 116958191448685 64
  .nil))) 116958241056119 1
  (.node (.node (.node (.node .nil 119157230499956 525248
  .nil) 119157230757220 2
  (.node .nil 29941223811605619 960
  .nil)) 29941228088945006 1344
  (.node (.node .nil 29941228207760754 524288
  .nil) 29941236779808884 178782208
  .nil)) 29941275284763723 178782208
  (.node (.node (.node .nil 29941275284763730 113246208
  .nil) 29941283807196275 16384
  .nil) 29941283856671084 67108864
  (.node (.node .nil 29941283890490476 33554432
  .nil) 29941284024449140 134217728
  .nil)))) 29941284109380981 134217728
  (.node (.node (.node (.node (.node .nil 29941292464302132 294912
  .nil) 29941296809342839 3932160
  (.node .nil 29941297010012211 178782208
  .nil)) 30504173866151524 960
  (.node (.node .nil 30504177992756339 67108864
  .nil) 30504220941972595 128
  .nil)) 30504246711772275 960
  (.node (.node (.node .nil 7664952247632159095 10176
  .nil) 7664955477396834670 28311552
  .nil) 7664955494895215986 1344
  (.node (.node .nil 7664956581338051444 268435456
  .nil) 7664957693885641803 113246208
  .nil))) 7664966472899523688 1
  (.node (.node (.node (.node .nil 7664968675965956980 268435456
  .nil) 7664968731984228400 17018880
  (.node .nil 7664968731984228401 10176
  .nil)) 7664968731984228462 134217728
  (.node (.node .nil 7664970870911492460 3932160
  .nil) 7664971982956553587 113246208
  .nil)) 1962228602213590070644 28311552
  (.node (.node (.node .nil 1962230572641089250672 3932160
  .nil) 1962232837618097350003 65536000
  .nil) 502330522166679108024179 8192
  (.node (.node .nil 502331533809744530206311 17018880
  .nil) 502331603034953900586867 4096
  .nil)))))
end Threshold.BatchCoordProg
