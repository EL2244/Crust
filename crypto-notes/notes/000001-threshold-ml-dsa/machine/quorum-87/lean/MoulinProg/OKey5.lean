import MoulinProg.OKeyBase
import MoulinProg.LPoly
import MoulinProg.LGauss
import MoulinProg.LStream
/-! Round 24 of key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
namespace KeyP

theorem sgnE (hp : Md p) {x : Nat} {z : Int} (hx : x = enc (2 ^ 64) z ∧ -17082908041805824 ≤ z ∧ z ≤ 17082908041805824) :
    j_sgn.Does O [x, p] [] fun r _ => r = (z : Zp p).val := hx.1 ▸ sgn_spec O hp hx.2
/-- Block b of the late pad over S. -/
theorem lateE {o : Ops} (T : Tied O o) (hp : Md p) {R : Par} {i : Place} {rid : Y} {hd ks a : Vec} {n b : Nat} {f : Nat → Zp p}
    {st : E2E.Lab → Place → Place → Nat → Zp p} (hh : Params R i hd) (hr : Has hd 480 (bytesOf rid)) (hk : ks.size = 85672 ∧ Bnd ks 256)
    (hS : R.places = R.S) (hn : n = R.S.length) (h : PadSrc o i R.S .late rid ks st) (hb : b < 8) (sa : a.size = 4096)
    (ha : ∀ k, k < 4096 → rd a k = (f k + if k < 512 * b then padAt st .late R.S i k else 0).val) :
    j_pad.Does O [37, n, p, b] [slice a (512 * b) 512, hd, ks] fun _ out => ∀ k, k < 4096 →
      rd (splice a (512 * b) (out 0)) k = (f k + if k < 512 * (b + 1) then padAt st .late R.S i k else 0).val := by
  have e : R.places.take n = R.S := by rw [hS, hn, List.take_length]
  have l : n < 256 := by rw [hn, ← hh.par.2.2.2.2.2.2.1]; exact hh.bnd _
  have h1 : IsV (slice a (512 * b) 512) 512 fun t => f (512 * b + t) := isV_of (size_slice (by omega)) fun j hj => by
    rw [rd_slice_lt hj, ha _ (by omega), if_neg (by omega), Lean.Grind.Semiring.add_zero]
  refine (pad_spec O T hp (l := .late) (n := n) hh hr hk.1 hk.2 (by rw [hS]; omega) (by omega) (e ▸ h) h1 (by omega)).mono fun _ out h2 k hk => ?_
  rw [e] at h2
  by_cases c : 512 * b ≤ k ∧ k < 512 * b + 512
  · rw [rd_splice_in c.1 (by rw [h2.size]; omega) (by omega), h2.get (by omega), if_pos (by omega), show 512 * b + (k - 512 * b) = k by omega]
  · rw [rd_splice_out (by rw [h2.size]; omega), ha k hk]
    split <;> split <;> first | rfl | omega
theorem wtE (hp : Md p) {R : Par} {i : Place} {hd : Vec} {n : Nat} (hh : Params R i hd) (ok : R.Ok) (hk : R.kind = .keygen) (hS : R.places = R.S)
    (hn : n = 2 * R.f + 1) : j_wt.Does O [n, p] [hd] fun r _ => r = (sc p * R.wt (ptZ p) i).val := by
  have l : R.S.length < 256 := by rw [← hh.par.2.2.2.2.2.2.1]; exact hh.bnd _
  have nd : R.S.Nodup := ok.S_sorted.imp fun h => Fin.ne_of_lt h
  have e : R.places.take n = R.D := by rw [hS, hn, Par.D, if_neg (by rw [hk]; decide)]
  have := ok.S_len
  refine (wt_spec O hp hh (by rw [hS]; omega) (by rw [hS]; omega) (hS ▸ nd) (distinct_pt hp (hS ▸ nd.sublist (List.take_sublist ..))
    (.inl fun j hj => ok.S_old j (hS ▸ List.mem_of_mem_take hj)))).mono fun r _ h => by rw [h, e]; rfl
theorem cut2 {a : Vec} {x : Nat} (h : x + 2 ≤ a.size) : (slice a x 2).toList = [rd a x, rd a (x + 1)] := by rw [toList_slice_map h]; rfl
theorem cut3 {a : Vec} {x : Nat} (h : x + 3 ≤ a.size) : (slice a x 3).toList = [rd a x, rd a (x + 1), rd a (x + 2)] := by
  rw [toList_slice_map h]; rfl
theorem take0 {O : Oracle} {o : Ops} (T : Tied O o) {c : Call K} (w : Wf c) (u : use c = .bytes) {n : Nat} (hn : n ≤ 4096) :
    stream O .cshake (input c 0) n = (o.ro c).take n := by
  rw [stream_eq_map, Big.take, tab]
  exact List.map_congr_left fun t ht => by
    have := T.bytes c 0 t w u (by decide) (Nat.lt_of_lt_of_le (List.mem_range.1 ht) hn)
    rw [Nat.mul_zero, Nat.zero_add] at this
    exact this
theorem addPad_tab (st : E2E.Lab → Place → Place → Nat → Zp p) (l : E2E.Lab) (G : List Place) (i : Place) (n : Nat) (g : Nat → Zp p) :
    addPad st l G i (tab n g) = tab n fun k => g k + padAt st l G i k := by
  apply List.ext_getElem <;> simp [addPad, tab]
end KeyP
open KeyP

set_option maxRecDepth 8000 in
theorem conv_spec {o : Ops} (T : Tied O o) {R : Par} {me : Place} {rid th : Y} {v : View} {key : E2E.Vec} {z : Sec} {sv : Bytes} {sx hd ks : Vec} {x : Nat}
    (h : Params R me hd) (ok : R.Ok) (hk : R.kind = .keygen) (hy : Keys o R me rid v.s key hd ks) (ht : Has hd 544 (bytesOf th))
    (hv : Has ks 1576 sv ∧ sv.length = 64)
    (hb : ∀ (n : Fin 3840) (u : Fin 21), v.blk 0 n u = ((o.ro (.key (derive o sv (.seed th me 0)) .wide)).2.2.2 (n, u)).val)
    (hs : OutAt R z sx) (bs : Bnd sx 256) (hx : 68728 ≤ x ∧ x + 29445 ≤ sx.size ∧ sx.size < 2 ^ 40) :
    j_conv.Does O [x] [sx, hd, ks] fun _ out => Keeps sx (out 0) x (x + 29445) ∧ Bnd (out 0) 256 ∧ Has (out 0) x (body (R.conv v me z)) := by
  have hS : R.places = R.S := by
    rw [Par.places, ok.N_nil (by rw [hk]; decide) (fun c => by have := c.1; rw [hk] at this; cases this), List.append_nil]
  have hi : me ∈ R.S := hS ▸ h.me
  have late := hy.lates (by rw [hk]; decide) hi
  have hs' : Wd 8 sx 8192 5604 z.p ∧ Wd 4 sx 53024 3926 z.q := by
    have := hs
    simp only [OutAt, outP, outQ, hk] at this
    exact this
  have w1 : Wd 8 (slice sx 8192 30720) 0 3840 z.p := (wcut hs'.1 0 3840 _ _ (by decide) rfl rfl).congr fun i _ => by rw [Nat.zero_add]
  have w2 : Wd 4 (slice sx 53024 15704) 0 3926 z.q := (wcut hs'.2 0 3926 _ _ (by decide) rfl rfl).congr fun i _ => by rw [Nat.zero_add]
  have w3 := wcut hs'.1 5518 86 52336 688 (by decide) rfl rfl
  have esv : (slice ks 1576 64).toList = sv := by rw [← hv.2]; exact hv.1.slice
  have eth : (slice hd 544 64).toList = bytesOf th := by
    have := ht.slice
    rwa [show (bytesOf th).length = 64 by simp [bytesOf]] at this
  have osv : Octs 64 sv := ⟨hv.2, fun _ c => hy.bnd.slice.mem (esv ▸ c)⟩
  have sh := h.size; have bh := h.bnd; have sk := hy.size; have bk := hy.bnd
  have e2 := h.par.2.1; have e3 := h.par.2.2.1; have e7 := h.par.2.2.2.2.2.2.1
  obtain ⟨x1, x2, x3⟩ := hx
  vc_start
  vc_step 3
  have ewk : wk.toList = derive o sv (.seed th me 0) := by
    rw [xof_wk, derive, show (KCall.seed (K := K) th me 0).len = 64 from rfl,
      ← take0 T (c := .key sv (.seed th me 0)) ⟨osv, by decide⟩ rfl (by decide), cut3 (by simp), cut2 (by simp), esv, eth]
    refine congrArg (stream O .cshake · 64) ?_
    show _ = 90 :: ([0, 0] ++ sv ++ (bytesOf th ++ [me.val, 0]))
    generalize bytesOf th = y
    simp [rd_wr, e2]
  have owk : Octs 64 wk.toList := ⟨by simpa using sz_wk, fun _ c => bnd_wk.mem c⟩
  rw [← ewk] at hb
  vc_for ∀ n, n < 256 * i → rd e n = enc (2 ^ 64) (Par.wide v n) ∧ -17082908041805824 ≤ Par.wide v n ∧ Par.wide v n ≤ 17082908041805824
  · intro n hn; omega
  · vc_call wide_spec O T (blk := v.blk 0) (size_slice (by omega)) owk (by omega) hb
    vc
    intro n hn
    by_cases c : n < 256 * i
    · rw [rd_splice_out (.inl c)]; exact inv n c
    · have a := h_j_wide.1.2 (n - 256 * i) (by omega)
      have b := h_j_wide.2 (n - 256 * i) (by omega)
      simp only [show 256 * i + (n - 256 * i) = n by omega] at a b
      rw [rd_splice_in (by omega) (by omega) (by omega)]
      exact ⟨a, b⟩
  have hE : ∀ n, n < 4096 → rd e n = enc (2 ^ 64) (Par.wide v n) ∧ -17082908041805824 ≤ Par.wide v n ∧ Par.wide v n ≤ 17082908041805824 := inv
  clear inv
  vc_call ld_spec O Md.P (by simp [size_slice_eq]) w1 bs.slice (by decide)
  have l1 := h_j_ld
  vc_call ld_spec O Md.P (by simp [size_slice_eq]) w3 bs.slice (by decide)
  have l2 := h_j_ld
  vc_call wtE O Md.P h ok hk hS (by omega)
  vc_call vscale_spec O Md.P (n := 4096) (f := fun n => if n < 3926 then z.p (if n < 3840 then n else 5518 + (n - 3840)) else 0) (by
    refine isV_of (by simp) fun n hn => ?_
    rw [rd_splice, rd_splice, l1.size, l2.size]
    simp only [size_splice, size_zeros, rd_zeros]
    split
    · rw [l2.get (by omega), if_pos (by omega), if_neg (by omega)]
    · split
      · rw [Nat.sub_zero, l1.get (by omega), if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega)]; rfl) h_j_wt
  obtain ⟨F, hF⟩ : ∃ F : Nat → FP, F = fun n => R.wt ptP me * if n < 3926 then z.p (if n < 3840 then n else 5518 + (n - 3840)) else 0 := ⟨_, rfl⟩
  have a1 : IsV a 4096 F := hF ▸ h_j_vscale
  vc_for ∀ k, k < 4096 → rd a k = if k < n then (F k - (Par.wide v k : FP)).val else (F k).val
  · intro k hk; rw [if_neg (by omega)]; exact a1.get hk
  · vc_call sgnE O Md.P (hE n hi_n)
    vc_call subE O Md.P ((inv n hi_n).trans (if_neg (Nat.lt_irrefl _))) h_j_sgn
    vc
    intro k hk
    by_cases c : k = n
    · rw [c, rd_wr_same (by omega), if_pos (by omega)]; exact h_j_sub
    · rw [rd_wr_ne c, inv k hk]; split <;> split <;> first | rfl | omega
  have a2 := inv
  clear inv
  vc_for ∀ k, k < 4096 → rd a k = (F k - (Par.wide v k : FP) + if k < 512 * b then padAt v.s.p .late R.S me k else 0).val
  · intro k hk; rw [a2 k hk, if_pos hk, if_neg (by omega), Lean.Grind.Semiring.add_zero]
  · vc_call lateE O T Md.P h hy.rid_at ⟨sk, bk⟩ hS e7 late.1 hi_b sz_a inv
    vc
    exact h_j_pad
  have a3 : IsV (slice a 0 3926) 3926 fun n =>
      R.wt ptP me * z.p (if n < 3840 then n else 5518 + (n - 3840)) - (Par.wide v n : FP) + padAt v.s.p .late R.S me n :=
    isV_of (size_slice (by omega)) fun n hn => by rw [rd_slice_lt hn, Nat.zero_add, inv n (by omega), if_pos (by omega), hF]; simp only [if_pos hn]
  clear inv a2 a1
  vc_call pack_spec O Md.P a3 (by exact size_slice (n := 17667) (by omega)) (by decide)
  have p1 := h_j_pack
  vc_step 1
  vc_call ld4_spec O Md.q (by simp [size_slice_eq, sz_a]) w2 bs.slice (by decide)
  have l3 := h_j_ld4
  vc_call wtE O Md.q h ok hk hS (by omega)
  vc_call vscale_spec O Md.q (n := 4096) (f := fun n => if n < 3926 then z.q n else 0) (by
    refine isV_of (by simp [sz_a]) fun n hn => ?_
    rw [rd_splice, l3.size]
    simp only [size_zeros, rd_zeros]
    split
    · rw [Nat.sub_zero, l3.get (by omega), if_pos (by omega)]
    · rw [if_neg (by omega)]; rfl) h_j_wt
  obtain ⟨G, hG⟩ : ∃ G : Nat → Fq, G = fun n => R.wt ptQ me * if n < 3926 then z.q n else 0 := ⟨_, rfl⟩
  have b1 : IsV a 4096 G := hG ▸ h_j_vscale
  vc_for ∀ k, k < 4096 → rd a k = if k < n then ((Par.wide v k : Fq) - G k).val else (G k).val
  · intro k hk; rw [if_neg (by omega)]; exact b1.get hk
  · vc_call sgnE O Md.q (hE n hi_n)
    vc_call subE O Md.q h_j_sgn ((inv n hi_n).trans (if_neg (Nat.lt_irrefl _)))
    vc
    intro k hk
    by_cases c : k = n
    · rw [c, rd_wr_same (by omega), if_pos (by omega)]; exact h_j_sub
    · rw [rd_wr_ne c, inv k hk]; split <;> split <;> first | rfl | omega
  have b2 := inv
  clear inv
  vc_for ∀ k, k < 4096 → rd a k = ((Par.wide v k : Fq) - G k + if k < 512 * b then padAt v.s.q .late R.S me k else 0).val
  · intro k hk; rw [b2 k hk, if_pos hk, if_neg (by omega), Lean.Grind.Semiring.add_zero]
  · vc_call lateE O T Md.q h hy.rid_at ⟨sk, bk⟩ hS e7 late.2 hi_b sz_a inv
    vc
    exact h_j_pad
  have b3 : IsV (slice a 0 3926) 3926 fun n => (Par.wide v n : Fq) - R.wt ptQ me * z.q n + padAt v.s.q .late R.S me n :=
    isV_of (size_slice (by omega)) fun n hn => by rw [rd_slice_lt hn, Nat.zero_add, inv n (by omega), if_pos (by omega), hG]; simp only [if_pos hn]
  clear inv b2 b1
  vc_call pack_spec O Md.q b3 (by exact size_slice (n := 11778) (by first | omega | (simp; omega))) (by decide)
  have p2 := h_j_pack
  vc
  have c1 : Bnd sx'_0 256 := by have := Bnd.toArray (by decide) (p1 ▸ encZ_bytes _ : IsBytes sx'_0.toList); simpa using this
  have c2 : Bnd sx' 256 := by have := Bnd.toArray (by decide) (p2 ▸ encZ_bytes _ : IsBytes sx'.toList); simpa using this
  refine ⟨⟨by simp, fun n hn => by rw [rd_splice_out (by omega), rd_splice_out (by omega)]⟩, (bs.splice c1).splice c2, ?_⟩
  rw [Par.conv, if_pos hk, body, addPad_tab, addPad_tab, ← encZ_P, ← encZ_Q, ← p1, ← p2, Has.append, length_toList', sz_sx'_0]
  exact ⟨(Has.splice (by omega)).keep (by simp) fun k _ h2 => rd_splice_out (.inl (by simpa [sz_sx'_0] using h2)), Has.splice (by rw [size_splice]; omega)⟩
end Threshold.JPf
