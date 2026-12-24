import MoulinProg.CKS0
import MoulinProg.CKS1
import MoulinProg.CKS2
import MoulinProg.CKS3
import MoulinProg.CKS4
import MoulinProg.CKS5
/-! The check of a key generation or a plain batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
set_option maxRecDepth 4000
theorem CkK.frame {R i f s cs px sx px' sx'} (h : CkK R i f s cs px sx) (hp : px'.size = px.size) (hs : sx'.size = sx.size)
    (ep : ∀ n, f.pc ≤ n → n < f.pc + chkPub → rd px' n = rd px n) (es : ∀ n, f.oc ≤ n → n < f.oc + chkSec R.M2 → rd sx' n = rd sx n) :
    CkK R i f s cs px' sx' := by
  unfold chkPub at ep; unfold chkSec at es
  refine ⟨fun c => ⟨(h.coin c).1.keep hp fun n _ _ => ep n (by omega) (by omega), Wd.keep (h.coin c).2 hp fun n _ _ => ep n (by omega) (by omega)⟩,
    fun a b => (h.h1 a b).keep hs fun n _ _ => es n (by omega) (by omega), fun a b c => ?_, fun a b =>
    ⟨(h.h2 a b).1.keep hs fun n _ _ => es n (by omega) (by omega), (h.h2 a b).2.keep hs fun n _ _ => es n (by omega) (by omega)⟩⟩
  obtain ⟨x, y, z⟩ := h.vec a b c
  have e : vAt f.oc R.M2 = f.oc + 96 * (1944 + 2 * R.M2 + 2) := rfl
  exact ⟨x.keep hs fun n _ _ => es n (by omega) (by omega), y.keep hs fun n _ _ => es n (by omega) (by omega), z.keep hs fun n _ _ => es n (by omega) (by omega)⟩
theorem CkK.start {R i f s cs px sx} (h : cs.length = R.k) : CkK R i f s cs px sx :=
  ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega, fun _ _ => by omega⟩
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffK} {v : View} {ts : List Reply}
  (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R d)
  (G : LogK R i f (R.shP v i ts) (R.shQ v i ts) (R.log ((ts.map (·.com)).take R.k)) hd px sx)
include hk hp H hr h0 hd' G
theorem ck_first (ht : ts.length = R.k) : j_ckK0.Does O [] [sx, res, hd, d] fun _ out =>
    But (fun n => n < 8192 ∨ word hd 288 ≤ n) sx (out 0) ∧ Wrote (R.sendKB v i ts) [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨sd, ⟨d0, d1, d2, -⟩, -, c1, kd, f3, f1, f2, -⟩ := numK hk hp H.ok H.toParams hd'
  have sh := H.size; have bh := H.bnd; have g := G.high; have ro := G.room; have en := H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  have dl := (dealer_iff H.toParams H.ok hk).1
  have k9 : 9 ≤ R.k := by omega
  clear kd
  unfold chkSec at ro
  vc_start
  vc_call rowk_spec O hk hp H hd' G rfl size_zeros
  obtain ⟨-, -, -, -, n4, -⟩ := h_j_rowk
  vc
  · have hi := dl.1 hc
    vc_call ld_spec O Md.P size_zeros (WE.one ((eltsK hk hp H.ok G hi 0 1 (by omega)).pick.cast (by omega))) H.bsx.slice (by decide)
    vc_call ld4_spec O Md.q size_zeros (c_wdcut (G.q0 hi) d2 rfl) H.bsx.slice (by decide)
    have e : R.sendKB v i ts = { ent := ⟨coords XP (R.layout.elt 0 (R.shP v i ts)), tab 32 fun k => R.shQ v i ts (.inl k)⟩ } := by
      unfold Par.sendKB; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (not_not_intro hi), if_pos ht]
    vc_call list_spec O H hr h0 (v := ⟨coords XP (R.layout.elt 0 (R.shP v i ts)), tab 32 fun k => R.shQ v i ts (.inl k)⟩)
      (isE_list (isE_iff.2 h_j_ld)) (h_j_ld4.congr fun t ht => by simp [E2E.Vec.sec, tab, ht])
      (by simp [len_coordsP, tab])
    vc
    rw [e]; exact h_j_list
  · have hi : i ∉ R.D := fun c => hc (dl.2 c)
    have e : R.sendKB v i ts = {} := by
      unfold Par.sendKB; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]
    vc_call list_spec O H hr h0 (v := .nil) (a := #[]) (b := #[]) ⟨rfl, nofun⟩ ⟨rfl, nofun⟩ (by decide)
    vc
    rw [e]; exact h_j_list
end
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx res d : Vec} {f : OffK} {v : View} {tr : List Reply}
  (hk : R.kind ≠ .reshare) (hp : ¬ R.pk) (H : Hdr R i ep es mx hd px sx) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hd' : f.In R d)
  (G : LogK R i f (R.shP v i tr) (R.shQ v i tr) (R.log ((tr.map (·.com)).take R.k)) hd px sx)
include hk hp H hr h0 hd' G
theorem ckK0_spec (ht : tr.length = R.k) : j_ckK0.Does O [] [sx, res, hd, d] fun _ out =>
    But (fun n => n < 8192 ∨ word hd 288 ≤ n) sx (out 0) ∧ Wrote (R.sendKB v i tr) [] (rd res 0) mx hd (out 0) (out 1) :=
  ck_first O hk hp H hr h0 hd' G ht
theorem ckK_spec {o : Ops} (T : Tied O o) {ks inp ix : Vec} {rid : Y} {key : E2E.Vec} {y : Got} {rc : Nat} {x : Reply}
    (K : Keys o R i rid v.s key hd ks) (ht : R.k ≤ tr.length ∧ tr.length ≤ R.k + 5) (h9 : rd hd 9 = tr.length + 2)
    (L : Located (runPlan R i tr.length rc) y inp ix) (hx : x.com.sum = y.1.x.com.sum ∧ x.com.ents = y.1.x.com.ents)
    (hm : chkMsg R.M2 ≤ mx) (C : CkK R i f (R.shP v i tr) (tr.map (·.com)) px sx) :
    j_ckK.Does O [] [px, sx, res, hd, ks, inp, ix, d] fun r out => Leaves f.oc f.pc px sx (out 0) (out 1) ∧ (out 2).size = 4 ∧ (r = 1 ∨ r = 2) ∧
      (r = 2 ↔ R.testKB (tr.map (·.com)) x.com) ∧ (r = 2 → CkK R i f (R.shP v i tr) ((tr ++ [x]).map (·.com)) (out 0) (out 1) ∧
        Wrote (R.sendKB v i (tr ++ [x])) [] (rd res 0) mx hd (out 1) (out 2)) := by
  have c : tr.length = R.k + 0 ∨ tr.length = R.k + 1 ∨ tr.length = R.k + 2 ∨ tr.length = R.k + 3 ∨ tr.length = R.k + 4 ∨ tr.length = R.k + 5 := by omega
  rcases c with c | c | c | c | c | c
  · exact ck_s0 O hk hp H hr h0 hd' G T K c h9 L hx hm C
  · exact ck_s1 O hk hp H hr h0 hd' G T K c h9 L hx hm C
  · exact ck_s2 O hk hp H hr h0 hd' G T K c h9 L hx hm C
  · exact ck_s3 O hk hp H hr h0 hd' G T K c h9 L hx hm C
  · exact ck_s4 O hk hp H hr h0 hd' G T K c h9 L hx hm C
  · exact ck_s5 O hk hp H hr h0 hd' G T K c h9 L hx hm C
end
end Threshold.JPf
