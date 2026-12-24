import MoulinProg.OAid
import MoulinProg.OOpen
import MoulinProg.OState
import MoulinProg.OForm7
/-! The entry begin. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem j_begin.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_begin.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have h0 : rd pub 0 = 0 := by rw [← getD_toList]; cases e : pub.toList <;> simp_all
  have r := idle_of (Rp := Rep eng W U o) (s := (pub.toList, sec.toList)) h hr
  vc_start
  vc
  · rw [nil_of_size hc] at r ⊢; exact r
  · exact r
  · omega
theorem mu_eq {o : Ops} (T : Tied O o) (k : Key) (M : Bytes) (hk : k.pk.length = 1952) :
    stream O .shake256 (stream O .shake256 k.pk 64 ++ M) 64 = bytesOf (evalH o.H (muProg k M)) := by
  rw [Pf.stream_64, Pf.stream_64, T.H k.pk (by omega), T.H _ (by simp [bytesOf]; omega)]
  rfl
theorem ready_push {o : Ops} {U : Setup} {P : SP} {rid : Y} {pub sec pub' sec' : Vec} {cs : List Common} {φ : RPhase} {sk : Bytes}
    (r : Ready o U P rid pub sec 75040) (ok : (U.par P.hd).Ok) (hc : P.cs = some cs) (hs : 75040 ≤ sec.size ∧ sec'.size = sec.size)
    (hI : Shape φ.I ∧ ∀ c ∈ φ.I, c ∈ P.unused) (hl : P.phases.length < 24 ∧ sk.length = 48)
    (sh : Shown U { P with unused := P.unused.filter (· ∉ φ.I), phases := P.phases ++ [φ] } ((U.par P.hd).valid cs) pub')
    (hw : pub'.size = pub.size ∧ ∀ z, 104704 ≤ z → z < 104704 + 219168 → rd pub' z = rd pub z)
    (lf : Rests (U.par P.hd) [] [] [] (outEnd (U.par P.hd) - 81920 + 64 * P.phases.length) (2 ^ 41) (sxOf sec) (sxOf sec'))
    (hk : Has (sxOf sec') (outEnd (U.par P.hd) - 81920 + 64 * P.phases.length) sk) :
    Ready o U { P with phases := P.phases ++ [φ], unused := P.unused.filter (· ∉ φ.I), psk := P.psk ++ [sk] } rid pub' sec' 75040 := by
  obtain ⟨hb, cs', k, e1, e2, e3, s0, w0, hx⟩ := r.batch
  cases hc.symm.trans e1
  have K : P.hd.K ≤ 32 := K_le ok hb
  obtain ⟨t1, t2, t3, t4⟩ := lf.stay ok hb nofun nofun nofun (by omega)
  have hs' : 75040 ≤ sec'.size := by omega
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
    have mv : ∀ {b : Bytes}, Has (sxOf sec') (outEnd (U.par P.hd) - 81920 + 64 * t) b → Has sec' (75040 + outEnd (U.par P.hd) - 81920 + 64 * t) b := fun g => by
      rw [show 75040 + outEnd (U.par P.hd) - 81920 + 64 * t = 75040 + (outEnd (U.par P.hd) - 81920 + 64 * t) by omega]; exact (has_sxOf hs').1 g
    by_cases c : t < P.phases.length
    · rw [List.getElem?_append_left c] at hψ
      have e : (P.psk ++ [sk]).getD t [] = P.psk.getD t [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [r.sums.1]; exact c), ← List.getD_eq_getElem?_getD]
      obtain ⟨a, b⟩ := (r.held hs.1 hc ⟨hψ, ov⟩).2.2 r1
      rw [e]
      exact ⟨a, mv (b.keep lf.1 fun z _ h2 => t4 z (by omega) (.inl (by omega)))⟩
    · have l := (List.getElem?_eq_some_iff.1 hψ).1
      rw [List.length_append, List.length_singleton] at l
      obtain rfl : t = P.phases.length := by omega
      have e : (P.psk ++ [sk]).getD P.phases.length [] = sk := by rw [← r.sums.1]; simp
      rw [e]
      exact ⟨hl.2, mv hk⟩
theorem j_begin.some {os : Ops} (T : Tied O os) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U os P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_begin.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U os) .begin (pub.toList, sec.toList) (call os U P .begin inp.toList msg.toList) tr := by
  obtain ⟨rp, p0⟩ := state_rep h
  by_cases h4 : rd pub 0 = 4
  case neg =>
    rw [(h.still4 h4 _ _).1]
    vc_start
    vc
    · omega
    · exact acts_still rp
    · omega
  obtain ⟨s4, hs⟩ := h.four h4
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  have sz := s4.sizes
  have s0 := sz
  unfold Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  rcases hs with ⟨lv, rid, ky, rdy⟩ | ⟨dd, al, ⟨w, hw⟩, V, ph, un, sh⟩
  case inr =>
    have c := s4.pctx hr hw ph un
    rw [over_of_dead dd]
    vc_start
    vc
    · omega
    · exact absurd rfl hc
    vc_call fresh_spec O c sh bi
    clear c sh
    vc
    · exact acts_still rp
    vc_split
    all_goals vc
    · exact acts_still rp
    any_goals omega
    all_goals
      exact acts_of [[0]] (List.prefix_refl _) rfl nofun (killed dd p0 fun n => by first | exact rd_zeros | exact rd_wiped (by first | omega | (rw [size_slice (by omega)]; omega) | simp) n) nofun
        fun pk c => absurd c (not_born (by rw [rd_wr_same p0]; decide) pk)
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have c : PCtx U P k _ pub (hdOf pub) := s4.pctx hr hw P.phases P.unused
  have ce : call os U P .begin inp.toList msg.toList = if inp.toList.length % 2 = 0 then Spec.begin os U P cs k (codesOf inp.toList) msg.toList else Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), ky.rid_eq.1, ec, ek, en]
  rw [ce, length_toList']
  unfold Spec.begin
  have fx := s4.fctx lv ky rdy
  have hr0 := hold_run O fx.toHCtx sz
  vc_start
  vc
  · omega
  · exact absurd rfl hc
  vc_call fresh_spec O c sh bi
  vc
  · rw [h_j_fresh, bit_eq_zero] at hc
    split
    · next ev => rw [if_pos fun g => hc ⟨ev, g.2.2.2⟩]; exact acts_still rp
    · exact acts_still rp
  rw [h_j_fresh, bit_eq_zero, Classical.not_not] at hc
  have hI := hc
  have al := lv.alive.2
  obtain ⟨i4, i10, ip, pu, pv4, c21⟩ := fresh_facts c sh bi hI
  rw [if_pos hI.1]
  vc_split
  all_goals vc
  · rw [if_pos fun g => g.1 (by rw [List.head?_eq_getElem?, ← hc, ← getD_toList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_toList']; omega)]; rfl)]
    exact acts_still rp
  any_goals omega
  all_goals
    have hm : msg.toList.head? ≠ Option.some 255 := fun g => by
      have a : rd msg 0 = 255 := by rw [← getD_toList, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, g]; rfl
      have b : msg.size ≠ 0 := fun z => by rw [nil_of_size z] at g; cases g
      omega
    rw [if_neg (not_not_intro ⟨hm, s4.batch.1, lc, hI.2⟩)]
    have cl := codes_le (b := inp.toList) (fun x hx => bi.mem hx) (by rw [length_toList']; exact hI.1)
    have cl2 : (codesOf inp.toList).length = inp.size / 2 := cl.2.1.trans (by rw [length_toList'])
    have em : mu.toList = bytesOf (evalH os.H (muProg k msg.toList)) := by
      rw [xof_mu, xof_tr, hpk]; exact mu_eq O T k _ (by rw [← hpk, length_toList']; exact size_slice (by have := sz.2.2.1; omega))
    have eth : th.toList = bytesOf (pubH os (.sign P.th (codesOf inp.toList) msg.toList)) := by
      have a := ky.th.slice
      rw [show (bytesOf P.th).length = 64 by simp [bytesOf]] at a
      have b : (slice (wr (wr (zeros 16) 0 67) 3 (inp.size / 2 ^ 1)) 3 1).toList = [(codesOf inp.toList).length] := by
        rw [toList_slice_map (by simp), cl2]; simp [rd_wr]
      rw [xof_th, a, b, show (slice (wr (zeros 16) 0 67) 0 3).toList = [67, 0, 0] by decide +kernel, pubH,
        ← Tied.y T (c := .pub (.sign P.th (codesOf inp.toList) msg.toList)) ⟨by rw [cl2]; omega, cl.2.2, fun x hx => bm.mem hx⟩ rfl]
      simp [input, encPub, cl.1, show Moulin.le 2 0 = [0, 0] from rfl]
    have enx : next.toList = bytesOf (pubH os (.view (pubH os (.sign P.th (codesOf inp.toList) msg.toList)) .nil)) := by
      have a : (slice (wr (wr (wr (zeros 16) 0 67) 3 (inp.size / 2 ^ 1)) 0 66) 0 3).toList = [66, 0, 0] := by
        rw [toList_slice_map (by simp)]; simp [rd_wr, List.range_succ]
      have b : (zeros 12).toList = List.replicate 12 0 := by decide +kernel
      have e0 : encC .nil ++ encAux (Common.nil).aux = List.replicate 12 0 := by
        have : encE (fun _ => E2E.Vec.nil) = [0, 0] := by
          have f : ids.filter (fun j => (E2E.Vec.nil).p ≠ [] ∨ (E2E.Vec.nil).q ≠ []) = [] := List.filter_eq_nil_iff.2 fun _ _ => by simp [E2E.Vec.nil]
          unfold encE; dsimp only; rw [f]; rfl
        unfold encC; rw [show (Common.nil).ents = fun _ => E2E.Vec.nil from rfl, this]; rfl
      rw [xof_next, a, b, eth]
      generalize pubH os (.sign P.th (codesOf inp.toList) msg.toList) = y1
      have v0 : VecOk .nil := ⟨by decide, by decide⟩
      rw [pubH, ← Tied.y T (c := .pub (.view y1 .nil)) ⟨v0, fun _ => v0, trivial, by decide⟩ rfl]
      simp only [input, encPub, List.append_assoc, e0]; rfl
    have eo : word pub 6848 = o := (h_load64.1.trans word_slice).symm
    have zx := size_sxOf s4.base.size.2
    have ct := (sh.count s0.1).1
    have pl := batch_places_of rdy
    have pT : phNo (codesOf inp.toList) < 24 := by omega
    have ex : Ext U P (phNo (codesOf inp.toList)) (sxOf sec) 0 := (att_sx s4.base.size.2).2.2.1 (hx _ (.inl pu)).1
    have ln := sh.phases.1
    rw [eo] at s0 fx
    have N := form1_spec O T (y := outEnd (U.par P.hd) - 81920 + 64 * rd pub 6571) fx pT ex ⟨eth, enx⟩ (by omega)
    have hr1 : j_hold.Does O [] [slice pub 6560 608] fun r _ => r = outEnd (U.par P.hd) - 81920 := hr0
    vc_call hr1
    vc_call Does.args O N
    rotate_left
    · rw [ip, h_j_hold]
    · simp only [sxOf, ksOf, hdOf]
    clear N
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h_j_form1
    vc_call oopen_spec O (M := msg.toList) c sh bi hI em enx
    obtain ⟨q1, q2, q3, q4⟩ := h_j_oopen
    have e0 : form os.E P.out P.share.sec (.psi (codesOf inp.toList) msg.toList) = seedOf P (phNo (codesOf inp.toList)) := rfl
    dsimp only
    rw [e0]
    generalize em0 : outOf _ = m at t1 t5
    vc_step 1
    have ew : word pub_0 6832 = load64_r := (h_load64.1.trans word_slice).symm
    rw [ew] at s0
    vc
    have sx : sxOf (splice sec 75040 sec') = sec' := by
      rw [sxOf, size_splice]; exact slice_splice_same sz_sec' (by omega)
    have zm : (slice sec' o l).size = l := size_slice (by omega)
    have em1 : (slice sec' o l).toList = m := t1 ▸ t5.slice
    have fr : ∀ z, z < w → rd (splice pub w (slice sec' o l)) z = rd pub z := fun z hz => rd_splice_out (.inl hz)
    have rep := s4.live (o := os) lv ky _ _ _ (pub' := splice pub w (slice sec' o l)) (sec' := splice sec 75040 sec')
      ⟨size_splice.trans q1, q2.splice t4.slice⟩ ⟨size_splice, bs.splice t4⟩
      (fun z a b => (fr z (by omega)).trans (q3 z (.inl ⟨a, b⟩))) (fun z hz => rd_splice_out (.inl hz))
      (fun z a b => spared rfl sz_sec' (by omega) (by omega) (t8 _ (.inr (by omega)) (by omega)))
      (ready_push (φ := { I := codesOf inp.toList, M := msg.toList, μ := _, th := _ }) rdy c.ok ec ⟨by omega, size_splice⟩ hI.2 ⟨by omega, t7⟩
        (q4.keep s0.1 size_splice fun z hz => fr z (by omega))
        ⟨size_splice.trans q1, fun z a b => (fr z (by omega)).trans (q3 z (.inr a))⟩
        (by rw [sx]; exact ⟨t3, t4, fun z _ _ _ hz => hz.elim (fun g => t8 z (.inl (by omega)) (.inl (by omega))) fun g => t8 z (.inr (by omega)) (.inr (by omega))⟩)
        (by rw [sx, ln]; exact t6))
    exact acts_of [[1], _] (by rw [em1, ← em0]; exact List.prefix_refl _) (by rw [em1, ← em0]) nofun rep nofun
      fun pk c => absurd c (not_born (by rw [fr 0 (by omega), q3 0 (by omega), h4]; decide) pk)
end Threshold.JPf
