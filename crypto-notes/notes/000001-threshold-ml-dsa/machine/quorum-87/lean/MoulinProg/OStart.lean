import MoulinProg.ODid
import MoulinProg.OTakes
import MoulinProg.OForm1
/-! A phase is entered. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem mu_eq {o : Ops} (T : Tied O o) (k : Key) (M : Bytes) (hk : k.pk.length = 2592) (hM : M ≠ []) :
    stream O .shake256 (stream O .shake256 k.pk 64 ++ M) 64 = bytesOf (evalH o.H (muProg k M)) := by
  have l : 0 < M.length := List.length_pos_iff.2 hM
  rw [Pf.stream_64, Pf.stream_64, T.H k.pk (by omega), T.H _ (by simp [bytesOf]; omega)]
  rfl
theorem ready_push {o : Ops} {U : Setup} {P : SP} {rid : Y} {pub sec pub' sec' : Vec} {cs : List Common} {φ : RPhase} {sk : Bytes}
    (r : Ready o U P rid pub sec 85672) (ok : (U.par P.hd).Ok) (hc : P.cs = some cs) (hs : 85672 ≤ sec.size ∧ sec'.size = sec.size)
    (hI : Shape φ.I ∧ ∀ c ∈ φ.I, c ∈ P.unused) (hl : P.phases.length < 24 ∧ sk.length = 64)
    (sh : Shown U { P with unused := P.unused.filter (· ∉ φ.I), phases := P.phases ++ [φ] } ((U.par P.hd).valid cs) pub')
    (hw : pub'.size = pub.size ∧ ∀ z, 108800 ≤ z → z < 108800 + 292896 → rd pub' z = rd pub z)
    (lf : Rests (U.par P.hd) [] [] [] (outEnd (U.par P.hd) - 110592 + 64 * P.phases.length) (2 ^ 41) (sxOf sec) (sxOf sec'))
    (hk : Has (sxOf sec') (outEnd (U.par P.hd) - 110592 + 64 * P.phases.length) sk) (ek : sk = sumKey o P φ.th1 none (RO.bound U P.hd P.i φ.ms)) :
    Ready o U { P with phases := P.phases ++ [φ], unused := P.unused.filter (· ∉ φ.I), psk := P.psk ++ [sk] } rid pub' sec' 85672 := by
  obtain ⟨hb, cs', k, e1, e2, e3, s0, w0, hx⟩ := r.batch
  cases hc.symm.trans e1
  have K : P.hd.K ≤ 32 := K_le ok hb
  obtain ⟨t1, t2, t3, t4⟩ := lf.stay ok hb nofun nofun nofun (by omega)
  have hs' : 85672 ≤ sec'.size := by omega
  have ct := (s0.count K).1
  have pl := batch_places_of r
  have last : φ.I.getLastD 0 ∈ φ.I := by
    have := hI.1.2.1
    cases e : φ.I with
    | nil => rw [e] at this; simp at this
    | cons a l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  refine ⟨⟨hb, cs, k, e1, e2, e3, sh.other ⟨rfl, rfl, rfl⟩, w0.keep hw.1 fun z _ _ => hw.2 z (by omega) (by omega), fun n hn => ?_⟩,
    r.priv, fun a ha => ?_, by simp [r.sums.1], fun t ψ hψ ov r1 => ?_⟩
  · have g : 1024 + n ∈ P.unused ∨ ∃ ψ ∈ P.phases, ψ.over = false ∧ ψ.r < 3 ∧ phNo ψ.I = n := by
      rcases hn with hn | ⟨ψ, h1, h2⟩
      · exact .inl (List.mem_filter.1 hn).1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact .inr ⟨ψ, h1, h2⟩
        · rw [List.mem_singleton.1 h1] at h2
          have := hI.1.2.2.2.1
          refine .inl (Eq.subst (motive := (· ∈ P.unused)) ?_ (hI.2 _ last))
          have := h2.2.2; unfold phNo at this; omega
    have lt : n < 24 := by
      rcases g with g | ⟨ψ, h1, _, _, h2⟩
      · have := s0.apart.range _ g; omega
      · have := (s0.apart.shape ψ h1).2.1; omega
    obtain ⟨x1, x2⟩ := hx n g
    exact ⟨(att_sx (P := P) hs').2.2.2 (t3 n lt nofun ((att_sx hs.1).2.2.1 x1)), fun j u hj hu => (att_sx (P := P) hs').2.1.2
      (t2 u (s0.valid.2.2 u (List.mem_of_getElem? hu)) nofun ((att_sx hs.1).2.1.1 (x2 j u hj hu)))⟩
  · have g : (∃ c ∈ P.unused, c < 1024 ∧ c % 32 = a) ∨ ∃ ψ ∈ P.phases, ψ.over = false ∧ a ∈ nonces ψ.I := by
      rcases ha with ⟨c, h1, h2⟩ | ⟨ψ, h1, h2⟩
      · exact .inl ⟨c, (List.mem_filter.1 h1).1, h2⟩
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact .inr ⟨ψ, h1, h2⟩
        · rw [List.mem_singleton.1 h1] at h2
          obtain ⟨c, c1, c2⟩ := List.mem_map.1 h2.2
          exact .inl ⟨c, hI.2 c (List.dropLast_subset _ c1), hI.1.2.2.2.2.2.1 c c1, c2⟩
    have lt : a < P.hd.K := by
      rcases g with ⟨c, h1, h2, h3⟩ | ⟨ψ, h1, _, h2⟩
      · have := s0.apart.range _ h1; omega
      · exact (s0.apart.shape ψ h1).2.2.1 a h2
    exact (att_sx (U := U) (P := P) hs').1.2 (t1 a lt nofun ((att_sx (U := U) hs.1).1.1 (r.atts a g)))
  · dsimp only at hψ ⊢
    have mv : ∀ {b : Bytes}, Has (sxOf sec') (outEnd (U.par P.hd) - 110592 + 64 * t) b → Has sec' (85672 + outEnd (U.par P.hd) - 110592 + 64 * t) b := fun g => by
      rw [show 85672 + outEnd (U.par P.hd) - 110592 + 64 * t = 85672 + (outEnd (U.par P.hd) - 110592 + 64 * t) by omega]; exact (has_sxOf hs').1 g
    by_cases c : t < P.phases.length
    · rw [List.getElem?_append_left c] at hψ
      have e : (P.psk ++ [sk]).getD t [] = P.psk.getD t [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [r.sums.1]; exact c), ← List.getD_eq_getElem?_getD]
      obtain ⟨a, b⟩ := (r.held hs.1 hc ⟨hψ, ov⟩).2.2 r1
      rw [e]
      exact ⟨a, mv (b.keep lf.1 fun z _ h2 => t4 z (by omega) (.inl (by omega))), (r.sums.2 t ψ hψ ov r1).2.2⟩
    · have l := (List.getElem?_eq_some_iff.1 hψ).1
      rw [List.length_append, List.length_singleton] at l
      obtain rfl : t = P.phases.length := by omega
      have e : (P.psk ++ [sk]).getD P.phases.length [] = sk := by rw [← r.sums.1]; simp
      rw [List.getElem?_concat_length] at hψ
      cases hψ
      rw [e]
      exact ⟨hl.2, mv hk, ek⟩
theorem start_spec {os : Ops} (T : Tied O os) {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec inp msg : Vec} {cs : List Common} {k : Key}
    {own : Bool} {a : Moulin.Entry} (ha : a = .begin ∨ a = .assist) (up : Up W U os P rid pub sec) (hc : P.cs = some cs ∧ P.hd.kh = some k)
    (bi : Bnd inp 256) (bm : Bnd msg 256) (tk : Takes U P own inp.toList msg.toList) :
    j_start.Shows O [] [pub, sec, inp, msg] fun l out ms => Did W U os a
      (Spec.begin os U P cs k own (inp.toList.take 32) (codesOf (inp.toList.drop 32)) msg.toList) pub (out 0) (out 1) l (.reveal [1] :: ms) := by
  obtain ⟨s4, lv, ky, rdy⟩ := up
  obtain ⟨k', nm, ek, en, hr, hpk⟩ := s4.key
  cases hc.2.symm.trans ek
  obtain ⟨_, cs', k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  cases hc.1.symm.trans ec
  have sz := s4.sizes
  have s0 := sz
  unfold Sizes at s0
  have h4 := s4.four
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  have cx : PCtx U P k _ pub (hdOf pub) := s4.pctx hr hw P.phases P.unused
  have fx := s4.fctx lv ky rdy
  have hr0 := hold_run O fx.toHCtx sz
  have l32 : 32 ≤ inp.size := by have := tk.2.1.1; rw [List.length_take, length_toList'] at this; omega
  obtain ⟨e1, e2, e3, -, -⟩ := request_cut l32
  have ev := tk.1.1
  rw [length_toList'] at ev
  have sc : (slice inp 32 (inp.size - 32)).size = inp.size - 32 := size_slice (by omega)
  have hI : (slice inp 32 (inp.size - 32)).size % 2 = 0 ∧ Shape (codesOf (slice inp 32 (inp.size - 32)).toList) ∧
      ∀ a ∈ codesOf (slice inp 32 (inp.size - 32)).toList, a ∈ P.unused := ⟨by omega, by rw [e1]; exact tk.1.2⟩
  obtain ⟨i4, i10, ip, pu, pv4, c21⟩ := fresh_facts cx sh bi.slice hI
  have cl := codes_le (b := (slice inp 32 (inp.size - 32)).toList) (fun x hx => bi.slice.mem hx) (by rw [length_toList']; exact hI.1)
  have cl2 : (codesOf (slice inp 32 (inp.size - 32)).toList).length = (inp.size - 32) / 2 := cl.2.1.trans (by rw [length_toList', sc])
  have bms : ∀ x ∈ (slice inp 0 32).toList, x < 256 := fun x hx => bi.slice.mem hx
  have hJ := tk.1.2
  have mn := (head_some.1 tk.2.2.2).1
  unfold Spec.begin
  rw [if_neg (not_not_intro ⟨(head_some.1 tk.2.2.2).2, tk.2.2.1, s4.batch.1, lc, hJ.1, hJ.2, tk.2.1⟩)]
  rw [sc] at i4 i10 ip
  have ip' : rd inp (inp.size - 2) = phNo (codesOf (slice inp 32 (inp.size - 32)).toList) := by
    rw [← ip, rd_slice, if_pos (by omega)]; congr 1; omega
  rw [e1] at pu pv4 cl cl2 ip'
  rw [e2] at bms
  clear ip tk
  generalize inp.toList.take 32 = ms at *
  generalize inp.toList.drop 32 = c at *
  vc_start
  vc
  have em : mu.toList = bytesOf (evalH os.H (muProg k msg.toList)) := by
    rw [xof_mu, xof_tr, hpk]; exact mu_eq O T k _ (by rw [← hpk, length_toList']; exact size_slice (by have := sz.2.2.1; omega)) mn
  have eth : th.toList = bytesOf (pubH os (.sign P.th (codesOf c) (ms ++ msg.toList))) := by
    have a := ky.th.slice
    rw [show (bytesOf P.th).length = 64 by simp [bytesOf]] at a
    have b : (slice (wr (wr (zeros 16) 0 67) 3 ((inp.size - 32) / 2 ^ 1)) 3 1).toList = [(codesOf c).length] := by
      rw [toList_slice_map (by simp), cl2]; simp [rd_wr]
    rw [xof_th, a, b, e1, e2, show (slice (wr (zeros 16) 0 67) 0 3).toList = [67, 0, 0] by decide +kernel, pubH,
      ← Tied.y T (c := .pub (.sign P.th (codesOf c) (ms ++ msg.toList))) ⟨by rw [cl2]; omega, cl.2.2, fun x hx => (List.mem_append.1 hx).elim (bms x) bm.mem⟩ rfl]
    simp [input, encPub, cl.1, show Moulin.le 2 0 = [0, 0] from rfl]
  have enx : next.toList = bytesOf (pubH os (.view (pubH os (.sign P.th (codesOf c) (ms ++ msg.toList))) .nil)) := by
    have a : (slice (wr (wr (wr (zeros 16) 0 67) 3 ((inp.size - 32) / 2 ^ 1)) 0 66) 0 3).toList = [66, 0, 0] := by
      rw [toList_slice_map (by simp)]; simp [rd_wr, List.range_succ]
    have b : (zeros 12).toList = List.replicate 12 0 := by decide +kernel
    have e0 : encC .nil ++ encAux (Common.nil).aux = List.replicate 12 0 := by
      have : encE (fun _ => E2E.Vec.nil) = [0, 0] := by
        have f : ids.filter (fun j => (E2E.Vec.nil).p ≠ [] ∨ (E2E.Vec.nil).q ≠ []) = [] := List.filter_eq_nil_iff.2 fun _ _ => by simp [E2E.Vec.nil]
        unfold encE; dsimp only; rw [f]; rfl
      unfold encC; rw [show (Common.nil).ents = fun _ => E2E.Vec.nil from rfl, this]; rfl
    rw [xof_next, a, b, eth]
    generalize pubH os (.sign P.th (codesOf c) (ms ++ msg.toList)) = y1
    have v0 : VecOk .nil := ⟨by decide, by decide⟩
    rw [pubH, ← Tied.y T (c := .pub (.view y1 .nil)) ⟨v0, fun _ => v0, trivial, by decide⟩ rfl]
    simp only [input, encPub, List.append_assoc, e0]; rfl
  have eo : word pub 9024 = o := (h_load64.1.trans word_slice).symm
  have zx := size_sxOf s4.base.size.2
  have ct := (sh.count s0.1).1
  have pl := batch_places_of rdy
  have pT : phNo (codesOf c) < 24 := by omega
  have ex : Ext U P (phNo (codesOf c)) (sxOf sec) 0 := (att_sx s4.base.size.2).2.2.1 (hx _ (.inl pu)).1
  have ln := sh.phases.1
  rw [eo] at s0 fx
  have N := form1_spec O T (y := outEnd (U.par P.hd) - 110592 + 64 * rd pub 8747) fx pT ex ⟨eth, enx⟩ (by omega) (u := slice inp 0 16) ⟨size_slice (by omega), bi.slice⟩ e3
  have hr1 : j_hold.Does O [] [slice pub 8736 608] fun r _ => r = outEnd (U.par P.hd) - 110592 := hr0
  vc_call hr1
  vc_call Does.args O N
  rotate_left
  · rw [ip', h_j_hold]
  · simp only [sxOf, ksOf, hdOf]
  clear N
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h_j_form1
  have N := oopen_spec O (M := msg.toList) (ms := slice inp 0 32) cx sh bi.slice hI em enx eth ⟨size_slice (by omega), bi.slice⟩
  rw [e1, e2] at N
  vc_call N
  clear N
  obtain ⟨q1, q2, q3, q4⟩ := h_j_oopen
  generalize em0 : outOf _ = m at t1 t5
  vc_step 1
  have ew : word pub_0 9008 = load64_r := (h_load64.1.trans word_slice).symm
  rw [ew] at s0
  vc
  have sx : sxOf (splice sec 85672 sec') = sec' := by
    rw [sxOf, size_splice]; exact slice_splice_same sz_sec' (by omega)
  have zm : (slice sec' o l).size = l := size_slice (by omega)
  have em1 : (slice sec' o l).toList = m := t1 ▸ t5.slice
  have fr : ∀ z, z < w → rd (splice pub w (slice sec' o l)) z = rd pub z := fun z hz => rd_splice_out (.inl hz)
  have rep := s4.live (o := os) lv ky _ _ _ (pub' := splice pub w (slice sec' o l)) (sec' := splice sec 85672 sec')
    ⟨size_splice.trans q1, q2.splice t4.slice⟩ ⟨size_splice, bs.splice t4⟩
    (fun z a b => (fr z (by omega)).trans (q3 z (.inl ⟨a, b⟩))) (fun z hz => rd_splice_out (.inl hz))
    (fun z a b => spared rfl sz_sec' (by omega) (by omega) (t8 _ (.inr (by omega)) (by omega)))
    (ready_push (φ := { I := codesOf c, ms := ms, M := msg.toList, μ := _, th1 := _, th := _ }) rdy cx.ok ec ⟨by omega, size_splice⟩ hJ ⟨by omega, t7⟩
      (q4.keep s0.1 size_splice fun z hz => fr z (by omega))
      ⟨size_splice.trans q1, fun z a b => (fr z (by omega)).trans (q3 z (.inr a))⟩
      (by rw [sx]; exact ⟨t3, t4, fun z _ _ _ hz => hz.elim (fun g => t8 z (.inl (by omega)) (.inl (by omega))) fun g => t8 z (.inr (by omega)) (.inr (by omega))⟩)
      (by rw [sx, ln]; exact t6) rfl)
  have ew' : w = 108800 + word pub_0 9008 := by omega
  refine ⟨⟨[[1], m], by rw [em1]; rfl, ?_⟩, t1.trans (congrArg List.length em0.symm), ?_, rfl, nofun, ?_, word_keep fun z _ _ => ?_, rep⟩
  · rw [← em0]; rcases ha with rfl | rfl <;> exact List.prefix_refl _
  · rw [← ew']
    refine Eq.subst (motive := Has _ w) (em1.trans em0.symm) (Has.splice (by omega))
  · rw [fr 0 (by omega), q3 0 (by omega), h4]
  · rw [fr z (by omega), q3 z (by omega)]
end Threshold.JPf
