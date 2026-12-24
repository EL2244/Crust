import MoulinProg.SStepEndE
import MoulinProg.SAwait
/-! The entry step on a process that awaits a reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Step
theorem wiped {s : Vec} {a b c x : Nat} (ha : (Lang.zeros a).size = 64) (hb : (Lang.zeros b).size = 28672) (hc : s.size ≤ x + (Lang.zeros c).size)
    (hx : 75040 ≤ x) (bs : Bnd s 256) {t : Vec} (ht : t = splice (splice (splice s 1192 (Lang.zeros a)) 17696 (Lang.zeros b)) x (Lang.zeros c)) :
    Bnd t 256 ∧ (∀ n, n < 1192 ∨ (1256 ≤ n ∧ n < 17696) ∨ (46368 ≤ n ∧ n < x) → rd t n = rd s n) ∧ Nil t 1192 1256 ∧ Nil t 17696 46368 ∧
      ∀ n, x ≤ n → rd t n = 0 := by
  have z : ∀ (u : Vec) (o m n : Nat), o ≤ n → n < o + (Lang.zeros m).size ∨ u.size ≤ n → rd (splice u o (Lang.zeros m)) n = 0 := fun u o m n h1 h2 => by
    rw [rd_splice]; split
    · exact rd_zeros
    · exact rd_of_le (by omega)
  subst ht
  refine ⟨((bs.splice (Bnd.zeros (by decide))).splice (Bnd.zeros (by decide))).splice (Bnd.zeros (by decide)), fun n hn => ?_, fun n p q => ?_,
    fun n p q => ?_, fun n p => z _ _ _ n p ?_⟩
  · rw [rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]
  · rw [rd_splice_out (by omega), rd_splice_out (by omega)]; exact z _ _ _ n p (by omega)
  · rw [rd_splice_out (by omega)]; exact z _ _ _ n p (by omega)
  · rw [size_splice, size_splice]; omega
theorem step_core (O : Oracle) {op : Ops} (T : Tied O op) {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec : Vec} (inp msg priv coins : Vec) {s : Nat}
    (M : Mid W U P rid s pub sec)
    (hA : ∀ (x : Nat) (pl nm fl hd : Vec), x = s → pl = Lang.zeros 2320 → nm.size = 1 → fl.size = 2 → hd = hdOf pub →
      j_await.Does O [x] [pl, nm, fl, hd] fun _ out => ∃ p, Awaits U P s p (out 0) (out 1) (out 2) (hdOf pub))
    (hJ : ∀ (p : Plan) (y : Got) (x : Nat) (hd kt res to ks th nm fl ix pl : Vec), x = s → hd = hdOf pub → kt = ktOf pub → ks = ksOf sec →
      Awaits U P s p pl nm fl (hdOf pub) → Located p y inp ix → th = slice pub 7104 64 → res.size = 4 → to.size = 4 →
      j_judge.Does O [x] [pub, sec, hd, kt, res, to, ks, th, nm, fl, inp, ix, pl] fun v out =>
        Outcome W U op P rid s (reply op U P y.1 y.2.1 y.2.2) v pub sec (out 0) (out 1) (out 2) (out 3) (out 4) (out 5))
    (hR : State eng W U op P pub sec) (bi : Bnd inp 256) :
    j_stepe.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U op) .step (pub.toList, sec.toList) (call op U P .step inp.toList msg.toList) tr := by
  obtain ⟨z1, z2⟩ := M.hp.size
  obtain ⟨b1, b2⟩ := M.hp.bnd
  have hs := M.hs
  have h0 := M.h0
  vc_start
  vc
  · omega
  · omega
  vc_call hA
  obtain ⟨p, ha⟩ := h_j_await
  have ce := call_eq (o := op) (inp := inp.toList) (msg := msg.toList) M.hl.alive.1 ha.1
  vc_call (j_read.spec O p)
  vc
  · have : p.read inp.toList = none := by
      cases e : p.read inp.toList with
      | none => rfl
      | some y => have := h_j_read.2.1; rw [e, bit_pos (p := (some y).isSome = true) rfl] at this; omega
    rw [ce, this]
    exact acts_still hR
  obtain ⟨y, hy⟩ : ∃ y, p.read inp.toList = some y := by
    cases e : p.read inp.toList with
    | none => have := h_j_read.2.1; rw [e, bit_neg nofun] at this; omega
    | some y => exact ⟨y, rfl⟩
  have hl := h_j_read.2.2 y hy
  rw [ce, hy]
  dsimp only
  vc_call (hJ p y)
  clear hA hJ h_j_read ce hy
  generalize reply op U P y.1 y.2.1 y.2.2 = r at h_j_judge ⊢
  have h := h_j_judge
  obtain ⟨h9, fq, fr, fk, fm⟩ := flags M ha h
  have hv : v ≤ 257 := Nat.le_of_not_lt fun c => by
    obtain ⟨j, e, -⟩ := h.complaint (by omega)
    have := j.isLt; omega
  have bh := h.hdr.bnd
  obtain ⟨bp, bs⟩ := h.bnd
  have ho := h.hdr.out
  have he := h.hdr.eng
  rw [size_px (by omega)] at ho
  rw [size_sx (by omega)] at he
  have w1 : Num.le (slice hd 272 8).toList 0 8 = word hd 272 := le_slice_zero (Nat.le_refl _)
  have w0 : Num.le (slice hd 280 8).toList 0 8 = word hd 280 := le_slice_zero (Nat.le_refl _)
  have w2 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  have bq : bit ((s = 3 ∧ rd hd 1 % 2 ^ 1 = 0) ∧ rd fl 0 = 0) ≤ 1 := bit_le
  vc
  · have e : 2 ≤ v := by split at hc <;> omega
    obtain ⟨j, e', hj⟩ := h.complaint e
    rw [if_neg (by omega)]
    refine end_kill (by omega) hj (fun _ => rd_zeros) (.inr ⟨j, rfl, e', ?_⟩)
    refine toList_of_rd (by rw [size_wr]; exact sz_nm) fun n hn => ?_
    obtain rfl : n = 0 := by rw [size_wr] at hn; omega
    rw [rd_wr_same (by omega), e']; simp
  · have v1 : v ≤ 1 := by split at hc_3 <;> omega
    have hq := fq.1 (bit_eq_one.1 hc)
    have hK : P.hd.K ≤ 32 := K_le M.hp.adm.ok hq.2.1
    have h5 : rd hd 5 = P.hd.K := h.hdr.par.2.2.2.2.1
    have hz : ∀ n, 13312 ≤ n → n < 14464 → rd (splice (wr pub 0 4) 6560 hd) n = 0 := fun n a b =>
      (rd_splice_out (.inr (by omega))).trans ((rd_wr_ne (by omega)).trans ((h.low.1 n (by omega)).trans (M.hu.2.2 n (by omega) (by omega))))
    vc_call ready_spec O (K := rd hd 5) (by omega) (by rw [size_splice, size_wr]; omega) ((bp.wr (by omega)).splice bh) hz
    vc
    have tb := h_j_ready
    rw [h5] at tb
    have e0 := (tb.rest 0 (by omega)).trans ((rd_splice_out (.inl (by omega))).trans (rd_wr_same (by omega)))
    rw [show (if v = bit ((s = 3 ∧ rd hd 1 % 2 ^ 1 = 0) ∧ rd fl 0 = 0) then 0 else v) = 0 by split <;> omega]
    have e2 := fun n (hn : n < 608) => (tb.rest (6560 + n) (by omega)).trans (rd_splice_add (by omega) (by rw [size_wr]; omega))
    have cl := ready_clean M.hp M.hc (h0.trans hq.1) (hq.1 ▸ h) e0 e2
    refine end_ready ((ready_end M.hp M.hl M.hk M.hu hq (fm hq).1 (fm hq).2 h v1 tb (by omega) e0 (fun n _ _ => ?_) e2
      fun n _ => ?_).imp_right (And.imp_right fun x => ⟨x, cl⟩)) e0
    · exact (tb.rest n (by omega)).trans ((rd_splice_out (.inl (by omega))).trans (rd_wr_ne (by omega)))
    · exact (rd_splice_out (.inr (by omega))).trans (rd_wr_ne (by omega))
  · have e : v = 0 := by split at hc <;> omega
    rw [hc]
    exact end_kill (by omega) (h.stop e).1 (fun _ => rd_zeros) (.inl ⟨rfl, rfl, rfl⟩)
  · obtain rfl : v = 1 := by split at hc_5 <;> split at hc_3 <;> omega
    rw [if_neg (by omega)]
    exact end_report M h (fr.1 hc) fun _ => rd_zeros
  obtain rfl : v = 1 := by split at hc_5 <;> split at hc_3 <;> omega
  rw [if_neg (show ¬ 1 = bit ((s = 3 ∧ rd hd 1 % 2 ^ 1 = 0) ∧ rd fl 0 = 0) by omega)]
  obtain ⟨P', m, keys, fo, rfl, kin, hth, hfo, hres, text, part⟩ := h.seals rfl (fun c => hc_4 (bit_pos (fq.2 c))) fun c => hc (fr.2 c)
  vc_call (j_passes.spec O (U := U) (P := P) _ _ _ h.hdr.toParams M.hp.adm.ok ⟨h9, by have := M.hr; omega⟩ ⟨h.peers.1, h.peers.2.2.2.2.2⟩)
  vc
  have ff : file = 1 ↔ fo.isSome := by
    rw [hfo, Files, ← h9, ← fk, hfile, h_j_passes]
    by_cases a : rd hd 9 = 27 <;> by_cases b : Passes U P s <;> by_cases c : rd hd 1 = 3 <;> simp [bit, a, b, c]
  have ex : x = 275040 + word hd 288 := by omega
  have eo : o = 104704 + word hd 272 := by omega
  vc_cut Moved hd sec₀ sec fs file
  · vc_split
    · vc
      refine ⟨bs.splice (Bnd.zeros (by decide)), fun n hn => rd_splice_out ?_, fun _ => by rw [ex], fun c => absurd hc c⟩
      rw [size_zeros]
      first | omega | (rw [size_slice (by omega)]; omega)
    · vc
      exact ⟨bs, fun _ _ => rfl, fun c => absurd c hc, fun _ => rfl⟩
  have mv := hcut
  have sz := sz_sec
  vc_call (send_call T M h file (slice _ 0 75040) rfl kin hth h9 hres ⟨text.1, text.2.1, text.2.2.1⟩ ⟨bfile, fun c => text.2.2.2.1 (ff.1 c)⟩ sz mv)
  obtain ⟨hm, ⟨bh', wh'⟩, S⟩ := h_j_send
  subst hm
  have c1 := S.2.2.2.1
  have c2 := S.2.2.2.2.1
  have a3 := S.2.2.2.2.2.1.1
  have hn := S.1
  have w3 := (le_slice_zero (Nat.le_refl _)).trans wh'
  have sS := S.2.2.1
  have short : s = 3 → rd res 1 ≤ 170000 := fun c => hres.2.1 ▸ text.2.2.2.2 c
  clear hres text fq fr fm fk hc_3 hc_4 hc_5 bq hcut hfile hfo h_j_judge
  vc_cut Bnd pub 256 ∧ Bnd sec 256 ∧ rd pub 0 = (if passes = 1 then 3 else rd pub₀ 0) ∧ (∀ n, 1 ≤ n → rd pub n = rd pub₀ n) ∧
    (∀ n, n < 1192 ∨ (1256 ≤ n ∧ n < 17696) ∨ (46368 ≤ n ∧ n < 75040 + word hd 280) → rd sec n = rd sec₀ n) ∧ (passes ≠ 1 → sec = sec₀) ∧
    (passes = 1 → Nil sec 1192 1256 ∧ Nil sec 17696 46368 ∧ ∀ n, 75040 + word hd 280 ≤ n → rd sec n = 0)
  · vc_split
    · vc
      have w := wiped sz_sec'_0 sz_sec'_1 (x := 75040 + load64_r_3) (by rw [sz_sec']; omega) (by omega) c2 rfl
      have e : word hd 280 = load64_r_3 := by omega
      rw [e]
      exact ⟨c1.wr (by decide), w.1, by rw [if_pos hc]; exact rd_wr_same (by omega), fun n hn => rd_wr_ne (by omega), w.2.1,
        fun d => absurd hc d, fun _ => w.2.2⟩
    · vc
      exact ⟨c1, c2, by rw [if_neg hc], fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun c => absurd c hc⟩
  have fin := finish (s₀ := (pub_0.toList, sec_0.toList)) M h kin hth ⟨bfile, ff⟩ part mv sz eo h_j_passes S short ⟨sz_pub, sz_sec⟩ (wh' ▸ hcut)
  clear S hcut part
  vc_split
  · vc
    exact fin.1 hc _ fun _ => rd_zeros
  · vc
    exact fin.2 hc
  all_goals first | rfl | omega | assumption | exact ha.2.1 | (split at hc_3 <;> omega)
end Step
end Threshold.JPf
