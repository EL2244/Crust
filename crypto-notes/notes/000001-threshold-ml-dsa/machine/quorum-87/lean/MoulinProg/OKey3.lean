import MoulinProg.OKeyBase
import MoulinProg.OKey2
/-! Tie: the shares of round 27 and the test. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
open KeyP

theorem tee_spec {o : Ops} (T : Tied O o) {vp vq sx rid sd : Vec} {z k : Sec} {y : Y} {s : List FP} (hv : vp.size = 88 ∧ vq.size = 86)
    (hs : W8 sx 8192 5604 z.p ∧ W4 sx 53024 3926 z.q) (bs : Bnd sx 256) (hr : rid.toList = bytesOf y) (hd : sd.toList = encP s ∧ s.length = 12) :
    j_tee.Does O [] [vp, vq, sx, rid, sd] fun _ out => let v := form o.E z k (.tee (tieOf (tieRows o y s)))
      IsV (out 0) 88 (v.p.getD · 0) ∧ IsV (out 1) 86 (v.q.getD · 0) := by
  obtain ⟨V, hV⟩ : ∃ V, V = tieOf (tieRows o y s) := ⟨_, rfl⟩
  have w1 : Wd 8 (slice sx 8192 30720) 0 3840 z.p := (wcut (w8_iff.1 hs.1) 0 3840 _ _ (by decide) rfl rfl).congr fun i _ => by rw [Nat.zero_add]
  have w2 : Wd 4 (slice sx 53024 15704) 0 3926 z.q := (wcut (w4_iff.1 hs.2) 0 3926 _ _ (by decide) rfl rfl).congr fun i _ => by rw [Nat.zero_add]
  have w3 := wcut (w8_iff.1 hs.1) 5518 86 52336 688 (by decide) rfl rfl
  have w4 := wcut (w8_iff.1 hs.1) 5504 2 52224 16 (by decide) rfl rfl
  have sz : 68728 ≤ sx.size := hs.2.1
  have sr := size_y hr
  have sd' : sd.size = 54 := by rw [size_of_toList hd.1, length_encP, hd.2]; rfl
  obtain ⟨s1, s2⟩ := hv
  vc_start
  vc_call ld_spec O Md.P size_zeros w1 bs.slice (by decide)
  have hS := h_j_ld
  vc_call ld4_spec O Md.q size_zeros w2 bs.slice (by decide)
  have hU := h_j_ld4
  vc_call ld_spec O Md.P size_zeros w3 bs.slice (by decide)
  have hM := h_j_ld
  vc_call ld_spec O Md.P (size_slice (by omega)) w4 bs.slice (by decide)
  have hB := h_j_ld
  vc_for (∀ n, n < 2 → rd vp n = (z.p (5504 + n)).val) ∧ ∀ n, n < l →
    rd vp (2 + n) = (rowV V z.p n + z.p (5518 + n)).val ∧ rd vq n = (rowV V z.q n + z.q (3840 + n)).val
  · refine ⟨fun n hn => ?_, fun n hn => by omega⟩
    have := rd_splice_add (a := vp) (b := vp') (o := 0) (j := n) (by omega) (by omega)
    rw [Nat.zero_add] at this
    rw [this]; exact hB.get hn
  · vc_call tie_spec O T sz_b hr hd hi_l
    have hb := h_j_tie
    rw [← hV] at hb
    vc_call weights_spec O Md.P sz_w ⟨hb.1, hb.2.1⟩ hb.2.2
    vc_call dot_spec O Md.P (o := 0) (s := 1) h_j_weights hS (.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
    rw [rowV_eq] at h_j_dot
    vc_call addE O Md.P h_j_dot (hM.get hi_l)
    have e1 := h_j_add
    vc_step 1
    vc_call weights_spec O Md.q sz_w ⟨hb.1, hb.2.1⟩ hb.2.2
    vc_call dot_spec O Md.q (o := 0) (s := 1) h_j_weights hU (.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
    rw [rowV_eq] at h_j_dot
    vc_call addE O Md.q h_j_dot (hU.get (i := 3840 + l) (by omega))
    vc
    refine ⟨fun n hn => by rw [rd_wr_ne (by omega)]; exact inv.1 n hn, fun n hn => ?_⟩
    by_cases c : n = l
    · subst c
      exact ⟨by rw [rd_wr_same (by omega)]; exact e1, by rw [rd_wr_same (by omega)]; exact h_j_add⟩
    · rw [rd_wr_ne (by omega), rd_wr_ne c]; exact inv.2 n (by omega)
  · vc
    rw [← hV]
    refine ⟨⟨by omega, fun n hn => ?_⟩, by omega, fun n hn => ?_⟩
    · show _ = ((tab 2 (fun n => z.p (5504 + n)) ++ tab 86 fun l => rowV V z.p l + z.p (5518 + l)).getD n 0).val
      by_cases c : n < 2
      · rw [Basics.getD_append _ _ _ _ (by rw [tabL]; exact c), tabD _ _ c]; exact inv.1 n c
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [tabL]; omega), ← List.getD_eq_getElem?_getD, tabL, tabD _ _ (by omega), ← (inv.2 (n - 2) (by omega)).1]
        congr 1; omega
    · show _ = ((tab 86 fun l => rowV V z.q l + z.q (3840 + l)).getD n 0).val
      rw [tabD _ _ hn]; exact (inv.2 n hn).2

theorem KeyP.rowV_add (V : List (List Int)) (x x' : Nat → Fq) (l : Nat) : rowV V (fun n => x n + x' n) l = rowV V x l + rowV V x' l := by
  unfold rowV
  rw [← lsum_add]
  exact lsum_congr fun a _ => by grind
theorem keytie_spec {o : Ops} (T : Tied O o) {zp zq px rid sd : Vec} {z u : E2E.Vec} {y : Y} {s : List FP}
    (hz : IsV zp 88 (z.p.getD · 0) ∧ IsV zq 86 (z.q.getD · 0))
    (h : W8 px 32 3926 u.sec.p ∧ W4 px 31440 3926 u.sec.q) (bp : Bnd px 256) (hr : rid.toList = bytesOf y) (hd : sd.toList = encP s ∧ s.length = 12) :
    j_keytie.Does O [] [zp, zq, px, rid, sd] fun r _ => r = bit (KeyTie z u (tieOf (tieRows o y s))) := by
  obtain ⟨V, hV⟩ : ∃ V, V = tieOf (tieRows o y s) := ⟨_, rfl⟩
  rw [← hV]
  have sz : 47144 ≤ px.size := h.2.1
  have sr := size_y hr
  have sd' : sd.size = 54 := by rw [size_of_toList hd.1, length_encP, hd.2]; rfl
  have s2 := hz.1.size
  have s3 := hz.2.size
  obtain ⟨B, hB⟩ : ∃ B : Prop, B ↔ (z.p.getD 0 0 = 1 ∧ z.p.getD 1 0 = 1) := ⟨_, Iff.rfl⟩
  have one : ∀ x : FP, x.val = 1 ↔ x = 1 := fun x => ⟨fun e => val_inj (e.trans (by decide)), fun e => by rw [e]; decide⟩
  vc_start
  vc_step 1
  vc_call shift_spec O size_zeros h bp
  have hD := h_j_shift
  vc_for ok = bit (B ∧ ∀ j, j < l →
    ((cenP (z.p.getD (2 + j) 0 - u.p.getD (3840 + j) 0) : Int) : Fq) - rowV V (fun n => ((cenP (u.p.getD n 0) : Int) : Fq)) j
      = z.q.getD j 0 + rowV V (u.q.getD · 0) j + u.q.getD (3840 + j) 0)
  · exact bit_congr (by rw [hB, hz.1.get (by decide), hz.1.get (by decide), one, one]; simp)
  · vc_call tie_spec O T sz_b hr hd hi_l
    have hb := h_j_tie
    rw [← hV] at hb
    vc_call weights_spec O Md.q sz_w ⟨hb.1, hb.2.1⟩ hb.2.2
    vc_call ld8E O (k := 3840 + l) (w8_iff.1 h.1) bp (by omega) (by omega)
    vc_call subE O Md.P (hz.1.get (i := 2 + l) (by omega)) h_load64
    vc_call cenE O h_j_sub
    vc_call ld4E O (k := 3840 + l) (w4_iff.1 h.2) bp (by omega) (by omega)
    vc_call addE O Md.q (hz.2.get hi_l) h_load32
    have e1 := h_j_add
    vc_call dot_spec O Md.q (o := 0) (s := 1) h_j_weights hD (.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
    rw [rowV_eq V (fun n => ((cenP (u.p.getD n 0) : Int) : Fq) + u.q.getD n 0), rowV_add] at h_j_dot
    vc_call addE O Md.q e1 h_j_dot
    vc
    rw [hok, inv, and_bit]
    refine bit_congr ?_
    rw [forall_lt_succ', and_assoc, h_j_cen, h_j_add]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun e => ?_, fun e => congrArg _ ?_⟩
    · have := val_inj e
      simp only [E2E.Vec.sec] at this
      grind
    · simp only [E2E.Vec.sec]
      grind
  · vc
    rw [inv]
    exact bit_congr (by rw [hB, KeyTie, and_assoc])
end Threshold.JPf
