import MoulinProg.SSeal
import MoulinProg.SFrame
import MoulinProg.SStepCode
/-! The verdict, and the sealed message. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {U : Setup} {P : SP}

theorem j_verdict.spec (pre bad ok tells : Nat) (h : pre ≤ 1 ∧ bad ≤ 256 ∧ ok ≤ 1 ∧ tells ≤ 1) :
    j_verdict.Does O [pre, bad, ok, tells] [] fun r _ =>
      r = if pre = 1 then (if bad < 256 then (if tells = 1 then 2 + bad else 0) else ok) else 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  vc_start
  vc
  rfl
theorem three_has {a b c d : Vec} {x : Nat} (hb : b.size = 64) (hc : c.size = 8736) (hd : d.size = 13) (h : x + 8813 ≤ a.size) :
    Has (splice (splice (splice a x b) (x + 64) c) (x + 8800) d) x (b.toList ++ c.toList ++ d.toList) := by
  refine has_append.2 ⟨has_append.2 ⟨?_, ?_⟩, ?_⟩
  · exact (Has.splice (a := a) (o := x) (b := b) (by omega)).keep (by simp) fun k h1 h2 => by
      rw [length_toList'] at h2; rw [rd_splice_out (by omega), rd_splice_out (by omega)]
  · rw [length_toList', hb]
    exact (Has.splice (a := splice a x b) (o := x + 64) (b := c) (by rw [size_splice]; omega)).keep (by simp) fun k h1 h2 => by
      rw [length_toList'] at h2; rw [rd_splice_out (by omega)]
  · rw [List.length_append, length_toList', length_toList', hb, hc]
    exact Has.splice (by rw [size_splice, size_splice]; omega)
/-- The stores after the message z has turned public. -/
theorem send_final {p p0 s s' sk hd kt b c v : Vec} {z k f : Bytes} {o x u file A B : Nat} (hp : p.size = p0.size ∧ Bnd p 256)
    (h1 : file = 1 → Has p o f ∧ f.length = 8813) (h2 : ∀ n, n < o → rd p n = rd p0 n) (ho : 108800 ≤ o ∧ o + 8813 * file + z.length ≤ p0.size)
    (hf : file ≤ 1) (hv : v.toList = z ∧ Bnd v 256) (hh : hd.size = 608 ∧ Bnd hd 256 ∧ rd hd 9 < 255) (hkt : kt.size = 8736 ∧ Bnd kt 256)
    (hb : b.toList = Moulin.le 8 A ∧ A < 2 ^ 32) (hc : c.toList = Moulin.le 8 B ∧ B < 2 ^ 32) (hs : 85672 + s'.size = s.size ∧ Bnd s 256 ∧ Bnd s' 256)
    (hk : sk.toList = k ∧ sk.size = 64 ∧ Bnd sk 256) (h3 : ∀ n, n < x ∨ x + u ≤ n → rd s' n = rd s (85672 + n)) (hx : x ≤ s'.size) :
    let q := splice (splice (splice p (o + 8813 * file) v) 8736 (splice (splice (wr hd 9 (rd hd 9 + 1)) 304 b) 312 c)) 1 kt
    let t := splice (splice s 85672 s') 1640 sk
    q.size = p0.size ∧ t.size = s.size ∧ Bnd q 256 ∧ Bnd t 256 ∧ Has q (o + 8813 * file) z ∧ (file = 1 → Has q o f) ∧
      ktOf q = kt ∧ rd q 0 = rd p0 0 ∧ (∀ n, 9344 ≤ n → n < o → rd q n = rd p0 n) ∧ rd q 8745 = rd hd 9 + 1 ∧ word q 9040 = A ∧ word q 9048 = B ∧
      (∀ n, 1 ≤ n → n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd q (8736 + n) = rd hd n) ∧ Has t 1640 k ∧ k.length = 64 ∧
      ∀ n, n < 1640 ∨ (1704 ≤ n ∧ n < 85672 + x) ∨ 85672 + x + u ≤ n → rd t n = rd s n := by
  intro q t
  have sv : v.size = z.length := size_of_toList hv.1
  have sb : b.size = 8 := (size_of_toList hb.1).trans (length_le ..)
  have sc : c.size = 8 := (size_of_toList hc.1).trans (length_le ..)
  have bb : Bnd b 256 := Pf.bnd_of_bytes hb.1 (le_bytes _ _)
  have bc : Bnd c 256 := Pf.bnd_of_bytes hc.1 (le_bytes _ _)
  obtain ⟨g, hg⟩ : ∃ g, g = splice (splice (wr hd 9 (rd hd 9 + 1)) 304 b) 312 c := ⟨_, rfl⟩
  have sg : g.size = 608 := by rw [hg, size_splice, size_splice, size_wr, hh.1]
  have sq : q.size = p0.size := by simp only [q, size_splice, hp.1]
  have qh : ∀ n, 1 ≤ n → n < 608 → rd q (8736 + n) = rd g n := fun n a e => by
    simp only [q, ← hg]
    rw [rd_splice_out (by omega), rd_splice_add (by omega) (by rw [size_splice]; omega)]
  have qo : ∀ n, n < 1 ∨ 9344 ≤ n → rd q n = rd (splice p (o + 8813 * file) v) n := fun n a => by
    simp only [q, ← hg]
    rw [rd_splice_out (by omega), rd_splice_out (by omega)]
  have gb : Has g 304 (Moulin.le 8 A) := by
    rw [hg, ← hb.1]
    exact (Has.splice (a := wr hd 9 (rd hd 9 + 1)) (o := 304) (b := b) (by rw [size_wr]; omega)).keep (by simp) fun k _ e => by rw [length_toList'] at e; rw [rd_splice_out (by omega)]
  have gc : Has g 312 (Moulin.le 8 B) := by rw [hg, ← hc.1]; exact Has.splice (by rw [size_splice, size_wr]; omega)
  refine ⟨sq, by simp only [t, size_splice], ((hp.2.splice hv.2).splice (((hh.2.1.wr (by omega)).splice bb).splice bc)).splice hkt.2,
    (hs.2.1.splice hs.2.2).splice hk.2.2, ?_, fun e => ?_, ?_, ?_, fun n a e => ?_, ?_, ?_, ?_, fun n a e d u => ?_, ?_, ?_, fun n a => ?_⟩
  · rw [← hv.1]
    exact (Has.splice (a := p) (o := o + 8813 * file) (b := v) (by omega)).keep (by rw [sq, size_splice, hp.1]) fun k _ _ => qo k (by omega)
  · exact (h1 e).1.keep (by rw [sq, hp.1]) fun k _ d => by
      rw [(h1 e).2] at d; rw [qo k (by omega), rd_splice_out (by omega)]
  · exact slice_splice_same hkt.1 (by simp only [size_splice]; omega)
  · rw [qo 0 (by omega), rd_splice_out (by omega), h2 0 (by omega)]
  · rw [qo n (by omega), rd_splice_out (by omega), h2 n e]
  · rw [qh 9 (by omega) (by omega), hg, rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_same (by omega)]
  · exact (word_move (a := g) (x := 304) fun k e => qh (304 + k) (by omega) (by omega) ▸ by rw [← Nat.add_assoc]).trans (word_le gb (by omega))
  · exact (word_move (a := g) (x := 312) fun k e => qh (312 + k) (by omega) (by omega) ▸ by rw [← Nat.add_assoc]).trans (word_le gc (by omega))
  · rw [qh n a e, hg, rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne d]
  · rw [← hk.1]; exact Has.splice (by rw [size_splice]; omega)
  · rw [← hk.1, length_toList', hk.2.1]
  · simp only [t]
    rw [rd_splice_out (by omega)]
    by_cases e : n < 85672
    · rw [rd_splice_out (by omega)]
    · by_cases g : n < s.size
      · rw [rd_splice_in (by omega) (by omega) (by omega), h3 _ (by omega), show 85672 + (n - 85672) = n by omega]
      · rw [rd_splice_out (by omega)]
theorem send_head {hd b c : Vec} {A B : Nat} (hh : hd.size = 608 ∧ Bnd hd 256 ∧ rd hd 9 < 255) (hb : b.toList = Moulin.le 8 A) (hc : c.toList = Moulin.le 8 B) :
    Bnd (splice (splice (wr hd 9 (rd hd 9 + 1)) 304 b) 312 c) 256 ∧ word (splice (splice (wr hd 9 (rd hd 9 + 1)) 304 b) 312 c) 280 = word hd 280 :=
  ⟨((hh.2.1.wr (by omega)).splice (Pf.bnd_of_bytes hb (le_bytes _ _))).splice (Pf.bnd_of_bytes hc (le_bytes _ _)),
    word_move fun k _ => by rw [rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne (by omega)]⟩
theorem send_core (z k : Bytes) (mx : Nat) (pub sec hd ks kt res to : Vec) (file : Nat) (hs : 108800 ≤ pub.size ∧ 85672 ≤ sec.size)
    (hb : Bnd pub 256 ∧ Bnd sec 256) (sh : hd.size = 608) (bh : Bnd hd 256) (sk : ks.size = 85672) (hkt : kt.size = 8736 ∧ Bnd kt 256) (hf : file ≤ 1)
    (h9 : rd hd 9 < 255) (ho : word hd 272 + mx + 420000 ≤ pub.size - 108800 ∧ pub.size - 108800 < 2 ^ 40)
    (he : word hd 288 + mx + 420000 ≤ sec.size - 85672 ∧ sec.size - 85672 < 2 ^ 40) (t1 : to.size = 4) (b3 : rd to 3 ≤ 1) (t5 : rd to 2 ≤ 255)
    (r1 : res.size = 4) (r2 : rd res 1 ≤ mx + 225000) (r3 : rd res 2 < 2 ^ 32) (r4 : rd res 3 < 2 ^ 32)
    (S : j_seal.Does O [rd to 0, rd to 1, rd to 2, 0, rd to 3, word hd 288, rd res 1]
      [slice sec 85672 (sec.size - 85672), Lang.zeros 64, ks, hd, slice hd 544 64] fun _ out => Bnd (out 0) 256 ∧ Has (out 0) (word hd 288) z ∧
        z.length = (64 + 64 * rd to 3) * rd to 2 + rd res 1 ∧
        (∀ n, n < word hd 288 ∨ word hd 288 + z.length ≤ n → rd (out 0) n = rd sec (85672 + n)) ∧ (out 1).toList = k ∧ (out 1).size = 64 ∧ Bnd (out 1) 256) :
    j_send.Shows O [file] [pub, sec, hd, ks, kt, res, to] fun r out ms =>
      let x := 108800 + word hd 272
      ms = [.reveal z] ∧ (Bnd (out 2) 256 ∧ word (out 2) 280 = word hd 280) ∧ r = 8813 * file + z.length ∧ (out 0).size = pub.size ∧ (out 1).size = sec.size ∧ Bnd (out 0) 256 ∧ Bnd (out 1) 256 ∧
      Has (out 0) (x + 8813 * file) z ∧ (file = 1 → Has (out 0) x ((slice hd 544 64).toList ++ kt.toList ++ (slice hd 336 13).toList)) ∧
      ktOf (out 0) = kt ∧ rd (out 0) 0 = rd pub 0 ∧ (∀ n, 9344 ≤ n → n < x → rd (out 0) n = rd pub n) ∧
      rd (out 0) 8745 = rd hd 9 + 1 ∧ word (out 0) 9040 = rd res 2 ∧ word (out 0) 9048 = rd res 3 ∧
      (∀ n, 1 ≤ n → n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd (out 0) (8736 + n) = rd hd n) ∧ Has (out 1) 1640 k ∧ k.length = 64 ∧
      ∀ n, n < 1640 ∨ (1704 ≤ n ∧ n < 85672 + word hd 288) ∨ 85672 + word hd 288 + (32640 + rd res 1) ≤ n → rd (out 1) n = rd sec n := by
  have w1 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  have w2 : Num.le (slice hd 272 8).toList 0 8 = word hd 272 := le_slice_zero (Nat.le_refl _)
  have mm : (64 + 64 * rd to 3) * rd to 2 ≤ 128 * 255 := Nat.mul_le_mul (by omega) t5
  have skt := hkt.1
  have bp := hb.1
  have bs := hb.2
  have s1 : (slice hd 544 64).size = 64 := size_slice (by omega)
  have s2 : (slice hd 336 13).size = 13 := size_slice (by omega)
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = pub := ⟨_, rfl⟩
  vc_start
  vc_step 3
  have ex : x = word hd 288 := h_load64_0.1.trans w1
  have eo : o = 108800 + word hd 272 := by rw [ho, h_load64.1, w2]
  rw [← ex] at S
  vc_step 1
  vc_call S
  obtain ⟨q1, q2, zl, q3, q4, q5, q6⟩ := h_j_seal
  vc_step 1
  vc_cut Bnd pub 256 ∧ (file = 1 → Has pub o ((slice hd 544 64).toList ++ kt.toList ++ (slice hd 336 13).toList)) ∧ ∀ n, n < o → rd pub n = rd p0 n
  · vc_split
    · vc
      exact ⟨((bp.splice bh.slice).splice hkt.2).splice bh.slice, fun _ => three_has s1 skt s2 (by omega), fun n h => by
            rw [rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega), hp0]⟩
    · vc
      exact ⟨bp, fun e => absurd e hc, fun n _ => by rw [hp0]⟩
  obtain ⟨c1, c2, c3⟩ := hcut
  vc_step 2
  vc_call (j_put64.spec O _ _ (size_slice (by omega)) (by omega))
  vc_call (j_put64.spec O _ _ (size_slice (by omega)) (by omega))
  vc
  have zn : n = z.length := by omega
  have ev : (slice sec'_0 x n).toList = z := by rw [zn]; exact q2.slice
  dsimp only
  rw [← eo, ← ex, ← hp0]
  rw [← hp0] at hs ho_0 sz_pub
  exact ⟨by rw [ev], send_head ⟨sh, bh, h9⟩ h_j_put64_0 h_j_put64, by omega, send_final ⟨sz_pub, c1⟩ (fun e => ⟨c2 e, by simp only [List.length_append, length_toList']; omega⟩) c3
    ⟨by omega, by omega⟩ hf ⟨ev, q1.slice⟩ ⟨sh, bh, h9⟩ hkt ⟨h_j_put64_0, r3⟩ ⟨h_j_put64, r4⟩ ⟨by omega, bs, q1⟩ ⟨q4, q5, q6⟩ (fun n a => q3 n (by omega)) (by omega)⟩
/-- P is the process with the next th, before emit. The text of the message stands in the scratch after the room for tags. -/
theorem j_send.spec {o : Ops} (T : Tied O o) {ep es mx : Nat} (m : Inner) (keys : List Bytes) (pub sec hd ks kt res to : Vec) (file : Nat)
    (hs : 108800 ≤ pub.size ∧ 85672 ≤ sec.size) (hb : Bnd pub 256 ∧ Bnd sec 256) (h : Hdr (U.par P.hd) P.i ep es mx hd (pxOf pub) (sxOf sec))
    (hk : ks.size = 85672 ∧ Bnd ks 256) (pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt ks j = P.pk j) (ht : Has hd 544 (bytesOf P.th))
    (hkt : kt.size = 8736 ∧ Bnd kt 256) (hf : file ≤ 1) (hr : rd hd 9 = P.round ∧ P.round < 255)
    (hto : to.size = 4 ∧ rd to 0 + rd to 1 ≤ (U.par P.hd).places.length ∧
      peers U P.hd P.i (P.round + 1) = (span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i) ∧
      rd to 2 = (peers U P.hd P.i (P.round + 1)).length ∧ rd to 2 ≤ 255 ∧ rd to 3 = bit (Leaves U P))
    (hres : res.size = 4 ∧ rd res 1 = (plain m keys).length ∧ rd res 2 < 2 ^ 32 ∧ rd res 3 < 2 ^ 32)
    (text : Has (sxOf sec) (word hd 288 + (64 + 64 * rd to 3) * rd to 2) (plain m keys) ∧ (plain m keys).length ≤ mx + 225000 ∧
      (plain m keys).length ≤ 2 ^ 25) :
    j_send.Shows O [file] [pub, sec, hd, ks, kt, res, to] fun r out ms =>
      let a := emit o U P m keys; let z := outOf a.1; let x := 108800 + word hd 272
      ms = [.reveal z] ∧ (Bnd (out 2) 256 ∧ word (out 2) 280 = word hd 280) ∧ r = 8813 * file + z.length ∧ (out 0).size = pub.size ∧ (out 1).size = sec.size ∧ Bnd (out 0) 256 ∧ Bnd (out 1) 256 ∧
      Has (out 0) (x + 8813 * file) z ∧ (file = 1 → Has (out 0) x (bytesOf P.th ++ kt.toList ++ cut hd.toList 336 13)) ∧
      ktOf (out 0) = kt ∧ rd (out 0) 0 = rd pub 0 ∧ (∀ n, 9344 ≤ n → n < x → rd (out 0) n = rd pub n) ∧
      rd (out 0) 8745 = P.round + 1 ∧ word (out 0) 9040 = rd res 2 ∧ word (out 0) 9048 = rd res 3 ∧
      (∀ n, 1 ≤ n → n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd (out 0) (8736 + n) = rd hd n) ∧
      Has (out 1) 1640 a.2.1.sk ∧ a.2.1.sk.length = 64 ∧
      ∀ n, n < 1640 ∨ (1704 ≤ n ∧ n < 85672 + word hd 288) ∨ 85672 + word hd 288 + (32640 + rd res 1) ≤ n → rd (out 1) n = rd sec n := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hto
  obtain ⟨r1, r2, r3, r4⟩ := hres
  have ho := h.out
  have he := h.eng
  rw [size_pxOf hs.1] at ho
  rw [size_sxOf hs.2] at he
  have e3 : rd to 3 = (decide (Leaves U P)).toNat := by rw [t6]; by_cases c : Leaves U P <;> simp [bit, c]
  have e2 : rd to 2 = ((span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i)).length := t4.trans (congrArg _ t3)
  have lt : (bytesOf P.th).length = 64 := E2E.PF.bytesOf_length _
  have et : (slice hd 544 64).toList = bytesOf P.th := by have := ht.slice; rwa [lt] at this
  have l256 := ok_places_le h.ok
  have S := j_seal.spec O T (U.par P.hd) P P.th false (decide (Leaves U P)) m keys (sxOf sec) (Lang.zeros 64) ks hd (slice hd 544 64) (rd to 0)
    (rd to 1) (word hd 288) h.toParams t2 (by omega) hk size_zeros et h.bsx h.eng.2.2.2
    (fun j hj => pk j (List.mem_of_mem_drop (List.mem_of_mem_take hj))) ⟨by rw [← e3, ← e2]; exact text.1, text.2.2⟩
  have ez : outOf (emit o U P m keys).1 = outOf (sealed o P P.th false ((span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i))
      (if decide (Leaves U P) = true then (span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i) else []) m keys) := by
    rw [← t3]; simp only [Spec.emit, decide_eq_true_eq]
  have ek : (emit o U P m keys).2.1.sk = sumKey o P P.th false ((span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i)) := by
    rw [← t3]; rfl
  dsimp only at S
  rw [← ez, ← ek, ← e2, ← e3, ← r2] at S
  have C := send_core O (outOf (emit o U P m keys).1) (emit o U P m keys).2.1.sk mx pub sec hd ks kt res to file hs hb h.size h.bnd hk.1 hkt hf
    (by omega) ho.2 he.2.2 t1 (t6 ▸ bit_le) t5 r1 (r2 ▸ text.2.1) r3 r4
    (S.mono fun _ _ g => ⟨g.2.1, g.2.2.1, g.2.2.2.1, fun n a => (g.2.2.2.2.1 n (a.imp_right fun b => by have := g.2.2.2.1; omega)).trans rd_sxOf, g.2.2.2.2.2⟩)
  rw [et, hr.1, show (slice hd 336 13).toList = cut hd.toList 336 13 from toList_slice] at C
  exact C
end Threshold.JPf
