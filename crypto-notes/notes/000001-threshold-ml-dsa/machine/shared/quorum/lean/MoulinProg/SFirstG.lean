import MoulinProg.SFirstE
import MoulinProg.SStartCode
/-! The parts of the entry first. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {o : Ops}

attribute [local irreducible] Par.send encM plain bindsOf in
theorem dealt_spec (T : Tied O o) (R : Par) (i : Place) (rid nonce : Y) (v : View) (key : E2E.Vec) (k : Key) (px sx res hd ks : Vec)
    (hs : R.places.Pairwise (· < ·)) (h : Hdr R i (eng.ep R) (eng.es R) (eng.mx R) hd px sx) (hk : Keys o R i rid v.s key hd ks)
    (hn : Has hd 416 (bytesOf nonce)) (hz : res = Lang.zeros 4) (z1 : ∀ n, n < word hd 272 → rd px n = 0) (z2 : ∀ n, n < word hd 288 → rd sx n = 0) :
    j_dealt.Does O [] [px, sx, res, hd, ks] fun l out => ∃ s, Hdr R i (eng.ep R) (eng.es R) (eng.mx R) hd (out 0) s ∧ eng.St o R i v.s key k [] (out 0) s ∧
      Wrote (R.send v key i []) [] 0 (eng.mx R) hd s (out 2) ∧ s.size = sx.size ∧ Bnd (out 1) 256 ∧ (∀ n, n < word hd 288 → rd (out 1) n = rd s n) ∧
      Has (out 1) (word hd 288 + 64) (encM (R.send v key i [], []) ++ (bindsOf o R i rid nonce ks).flatten) ∧
      l = (encM (R.send v key i [], []) ++ (bindsOf o R i rid nonce ks).flatten).length ∧ l ≤ eng.mx R + 70000 := by
  have sz := h.size
  have bh := h.bnd
  have o2 := h.eng
  have r0 : rd res 0 = 0 := by rw [hz, rd_zeros]
  have w : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  have sr : res.size = 4 := by rw [hz, size_zeros]
  vc_start
  vc_step
  have hx : x = word hd 288 := h_load64.1.trans w
  vc_call (eng.first_spec O o T R i rid v key k _ _ _ _ _ trivial h hk sr (by omega) z1 z2)
  obtain ⟨a, b, c⟩ := h_j_efirst
  rw [r0] at c
  generalize R.send v key i [] = m at *
  have c1 := c.res
  have c2 := c.short
  have a2 := a.eng
  have pl : (plain (m, []) []).length = 64 + (encM (m, [])).length := by
    rw [plain, List.length_append, List.flatten_nil, List.append_nil, List.length_replicate]
  vc_call (j_binds.spec O T R i rid nonce _ _ _ _ a.toParams a.ok hs ⟨hk.size, hk.bnd⟩ hk.rid_at hn a.bsx (by omega))
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h_j_binds
  generalize (bindsOf o R i rid nonce ks).flatten = bl at *
  vc
  have t := c.text
  rw [Nat.add_zero, plain, List.flatten_nil, List.append_nil, Has.append, List.length_replicate] at t
  refine ⟨_, a, b, c, by omega, d4, fun n hn => d6 n (by omega), Has.append.2 ⟨t.2.keep d3 fun n _ hn => d6 n (by omega), ?_⟩, ?_, ?_⟩
  · rw [show word hd 288 + 64 + (encM (m, [])).length = x + rd res 1 by omega]; exact d5
  · rw [List.length_append]; omega
  · omega

end Threshold.JPf
