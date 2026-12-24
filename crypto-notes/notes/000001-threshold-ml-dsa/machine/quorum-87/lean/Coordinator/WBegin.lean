import Coordinator.WReply
import MoulinProg.OBegin
/-! Zeros stay at a request. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Threshold.JPf Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {os : Ops} {W : Num → Com} {U : Setup} {Q : SP} {rid : Y} {pub sec inp msg priv coins : Vec}

/-- Reveals, a commit and a reply, with the property R of the store and the reply. -/
def Ends (R : Vec → Vec → Bytes → Prop) (tr : Events) : Prop :=
  ∃ (rv : List (List Nat)) (a b : Vec) (m : Bytes), tr = rv.map .reveal ++ [.commit (a.toList, b.toList), .reply m []] ∧ R a b m
theorem start0 (T : Tied O os) {own : Bool} (up : Up W U os Q rid pub sec) (bi : Bnd inp 256) (tk : Takes U Q own inp.toList msg.toList) :
    j_start.Shows O [] [pub, sec, inp, msg] fun l out ms => (∃ m, ms = [.reveal m]) ∧ l ≤ 20000 ∧ Bnd (out 0) 256 ∧
      word (out 0) 9008 = word pub 9008 ∧ Stay (U.par Q.hd) sec (out 1) := by
  obtain ⟨s4, lv, ky, rdy⟩ := up
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  obtain ⟨_, cs', k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have sz := s4.sizes
  have s0 := sz
  unfold JPf.Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  have cx : PCtx U Q k _ pub (hdOf pub) := s4.pctx hr hw Q.phases Q.unused
  have fx := s4.fctx lv ky rdy
  have hr1 : j_hold.Does O [] [slice pub 8736 608] fun r _ => r = outEnd (U.par Q.hd) - 110592 := hold_run O fx.toHCtx sz
  have l32 : 32 ≤ inp.size := by have := tk.2.1.1; rw [List.length_take, length_toList'] at this; omega
  obtain ⟨e1, -⟩ := request_cut l32
  have ev := tk.1.1
  rw [length_toList'] at ev
  have sc : (slice inp 32 (inp.size - 32)).size = inp.size - 32 := size_slice (by omega)
  have hI : (slice inp 32 (inp.size - 32)).size % 2 = 0 ∧ Shape (codesOf (slice inp 32 (inp.size - 32)).toList) ∧
      ∀ a ∈ codesOf (slice inp 32 (inp.size - 32)).toList, a ∈ Q.unused := ⟨by omega, by rw [e1]; exact tk.1.2⟩
  obtain ⟨i4, i10, ip, pu, pv4, c21⟩ := fresh_facts cx sh bi.slice hI
  rw [sc] at i4 i10 ip
  have ip' : rd inp (inp.size - 2) = phNo (codesOf (slice inp 32 (inp.size - 32)).toList) := by
    rw [← ip, rd_slice, if_pos (by omega)]; congr 1; omega
  clear ip tk e1
  vc_start
  vc
  have em := xof_mu.trans (Pf.stream_64 ..)
  have eth := xof_th.trans (Pf.stream_64 ..)
  have enx := xof_next.trans (Pf.stream_64 ..)
  have eo : word pub 9024 = o := (h_load64.1.trans word_slice).symm
  have zx := size_sxOf s4.base.size.2
  have ct := (sh.count s0.1).1
  have pl := batch_places_of rdy
  have ex := (att_sx s4.base.size.2).2.2.1 (hx _ (.inl pu)).1
  rw [eo] at s0 fx
  have N := form1_spec O T (y := outEnd (U.par Q.hd) - 110592 + 64 * rd pub 8747) fx (by omega) ex ⟨eth, enx⟩ (by omega) (u := slice inp 0 16)
    ⟨size_slice (by omega), bi.slice⟩ rfl
  vc_call hr1
  vc_call Does.args O N
  rotate_left
  · rw [ip', h_j_hold]
  · simp only [sxOf, ksOf, hdOf]
  clear N
  obtain ⟨-, t2, t3, t4, -, -, -, t8⟩ := h_j_form1
  vc_call oopen_spec O (M := []) (ms := slice inp 0 32) cx sh bi.slice hI em enx eth ⟨size_slice (by omega), bi.slice⟩
  obtain ⟨q1, q2, q3, -⟩ := h_j_oopen
  vc_step 1
  have ew : word pub_0 9008 = load64_r := (h_load64.1.trans word_slice).symm
  rw [ew] at s0
  vc
  exact ⟨⟨_, rfl⟩, t2, q2.splice t4.slice, word_keep fun z _ _ => by rw [rd_splice_out (.inl (by omega)), q3 z (by omega)],
    Stay.of (fun _ _ => rfl) (by omega) sz_sec' fun z c n => (t8 z (by omega) (by omega)).trans n⟩
theorem begin0 (T : Tied O os) (up : Up W U os Q rid pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_begin.Gives O [pub, sec, inp, msg, priv, coins] (Ends fun _ b _ => Stay (U.par Q.hd) sec b) := by
  obtain ⟨s4, lv, ky, rdy⟩ := id up
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  have s0 := s4.sizes
  unfold JPf.Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have N : j_takes.Does O [1] _ _ := takes_spec O (P := Q) true (s4.pctx hr hw Q.phases Q.unused) sh (s4.hctx Q.phases Q.unused Q.pk) s4.four bi bm s4.heads
  have al := lv.alive.2
  clear hx hw sh
  vc_start
  vc_call N
  clear N
  vc_split
  · vc
    exact ⟨[], _, _, _, rfl, fun _ _ => id⟩
  rw [h_j_takes, bit_eq_zero, Classical.not_not] at hc
  have N := start0 O T up bi hc
  vc_step 1
  vc_split
  vc_split
  · exact absurd hc (by decide)
  vc_step 1
  vc_call N
  obtain ⟨⟨m, rfl⟩, d1, bq, d3, A⟩ := h_j_start
  have ew : Num.le (slice pub 9008 8).toList 0 8 = word pub_0 9008 := word_slice.trans d3
  vc_step 1
  have e8 := h_load64.1
  vc
  · exact ⟨[[_], m], _, _, _, rfl, A⟩
  all_goals first | omega | (have := h_load64.1; omega)
theorem assist0 (T : Tied O os) (up : Up W U os Q rid pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_assist.Gives O [pub, sec, inp, msg, priv, coins] (Ends fun _ b _ => Stay (U.par Q.hd) sec b) := by
  obtain ⟨s4, lv, ky, rdy⟩ := id up
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  have s0 := s4.sizes
  unfold JPf.Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have N : j_takes.Does O [0] _ _ := takes_spec O (P := Q) false (s4.pctx hr hw Q.phases Q.unused) sh (s4.hctx Q.phases Q.unused Q.pk) s4.four bi bm s4.heads
  have al := lv.alive.2
  clear hx hw sh
  vc_start
  vc_call N
  clear N
  vc_split
  · vc
    exact ⟨[], _, _, _, rfl, fun _ _ => id⟩
  rw [h_j_takes, bit_eq_zero, Classical.not_not] at hc
  have N := start0 O T up bi hc
  vc_step 1
  vc_split
  vc_split
  · exact absurd hc (by decide)
  vc_step 1
  vc_call N
  obtain ⟨⟨m, rfl⟩, d1, bq, d3, A⟩ := h_j_start
  have ew : Num.le (slice pub 9008 8).toList 0 8 = word pub_0 9008 := word_slice.trans d3
  vc_step 1
  have e8 := h_load64.1
  vc
  · exact ⟨[[_], m], _, _, _, rfl, A⟩
  all_goals first | omega | (have := h_load64.1; omega)
end Threshold.Moulin.Out.W
