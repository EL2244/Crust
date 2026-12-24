import MoulinProg.CPS0
import MoulinProg.CPS1
import MoulinProg.CPS2
import MoulinProg.CPS3
import MoulinProg.CPS4
import MoulinProg.CPS5
/-! The check of a packed batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffP} {v : View} {tr : List Reply}
  (hp : R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R.task d)
  (G : LogP R i f (tr.map (·.com)) (R.onS v i tr) (R.onW v i tr) (R.onQ v i tr) hd px sx)
include hp H hr h0 hd' G
theorem ckP0_spec (ht : tr.length = 10) : j_ckP0.Does O [] [sx, res, hd, d] fun _ out =>
    But (fun n => n < 8192 ∨ word hd 288 ≤ n) sx (out 0) ∧ Wrote (R.sendP v i tr) [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨ts, rfl⟩ : ∃ ts, ts = tr := ⟨_, rfl⟩
  have C : Cx R i ep es mx hd px sx d f _ _ _ _ := ⟨hp, H, hd', G⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24⟩ := C.nums
  obtain ⟨d', -, d1, d2, -, -, -, -, -, -, -, d23, d24⟩ := C.offs
  obtain ⟨k1, -⟩ := dealer_iff H.toParams H.ok C.kind
  have bh := H.bnd
  have bs := H.bsx
  vc_start
  vc_split
  · have hi := k1.1 hc
    have e : R.sendP v i ts = { ent := ⟨tab 24 fun t => R.onW v i ts (Packed.Lay.oE R.task + t), tab 32 fun t => R.onQ v i ts (2816 * R.task.Kc + 32 + t)⟩ } := by
      simp only [Par.sendP, ht, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, hi, not_true]
      simp [tab, List.range_succ, Packed.Layout.iel]
    vc_call ld_spec O Md.P size_zeros (wd_cut (w8_iff.1 (G.b (C.sub hi))) (k := Packed.Lay.oE R.task) (n := 24) (by omega) (by omega) rfl) bs.slice (by decide)
    vc_call ld4_spec O Md.q size_zeros (wd_cut (w4_iff.1 (G.q (C.sub hi))) (k := 2816 * R.task.Kc + 32) (n := 32) (by rw [Index.Task.n2]) (by omega) rfl)
      bs.slice (by decide)
    rw [e]
    vc_call list_spec O H hr h0 (v := ⟨tab 24 fun t => R.onW v i ts (Packed.Lay.oE R.task + t), tab 32 fun t => R.onQ v i ts (2816 * R.task.Kc + 32 + t)⟩)
      (h_j_ld.congr fun z hz => by simp [E2E.Vec.sec, tab, show z < 24 from hz]) (h_j_ld4.congr fun z hz => by simp [E2E.Vec.sec, tab, show z < 32 from hz])
      ⟨by simp [tab], by simp [tab]⟩
    vc
    exact h_j_list
  · have e : R.sendP v i ts = { ent := ⟨[], []⟩ } := by
      simp only [Par.sendP, ht, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, show i ∉ R.D from fun c => hc (k1.2 c), not_false_eq_true]; rfl
    rw [e]
    vc_call fun a b ha hb => list_spec O H hr h0 (a := a) (b := b) (v := ⟨[], []⟩) (isV_nil ha) (isV_nil hb) ⟨Nat.zero_le _, Nat.zero_le _⟩
    vc
    exact h_j_list
theorem ckP_spec {o : Ops} (T : Tied O o) {ks inp ix : Vec} {rid : Y} {key : E2E.Vec} {y : Got} {rc : Nat} {x : Reply}
    (K : Keys o R i rid v.s key hd ks) (ht : 10 ≤ tr.length ∧ tr.length ≤ 15) (h9 : rd hd 9 = tr.length + 2)
    (L : Located (runPlan R i tr.length rc) y inp ix) (hx : x.com.sum = y.1.x.com.sum ∧ x.com.ents = y.1.x.com.ents)
    (hm : chkMsg R.task.M2 ≤ mx) (C : CkP R i f (R.onS v i tr) (R.onW v i tr) (tr.map (·.com)) px sx) :
    j_ckP.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out => Leaves f.oc f.pc px sx (out 0) (out 1) ∧ (out 2).size = 4 ∧ (r = 1 ∨ r = 2) ∧
      (r = 2 ↔ R.testP (tr.map (·.com)) x.com) ∧
      (r = 2 → CkP R i f (R.onS v i tr) (R.onW v i tr) ((tr ++ [x]).map (·.com)) (out 0) (out 1) ∧
        Wrote (R.sendP v i (tr ++ [x])) [] (rd res 0) mx hd (out 1) (out 2)) := by
  obtain e | e | e | e | e | e : tr.length = 10 ∨ tr.length = 11 ∨ tr.length = 12 ∨ tr.length = 13 ∨ tr.length = 14 ∨ tr.length = 15 := by omega
  · exact ckP_round0 O hp H hr h0 hd' G T K h9 L hx hm C e
  · exact ckP_round1 O hp H hr h0 hd' G T K h9 L hx hm C e
  · exact ckP_round2 O hp H hr h0 hd' G T K h9 L hx hm C e
  · exact ckP_round3 O hp H hr h0 hd' G T K h9 L hx hm C e
  · exact ckP_round4 O hp H hr h0 hd' G T K h9 L hx hm C e
  · exact ckP_round5 O hp H hr h0 hd' G T K h9 L hx hm C e
end
end Threshold.JPf
