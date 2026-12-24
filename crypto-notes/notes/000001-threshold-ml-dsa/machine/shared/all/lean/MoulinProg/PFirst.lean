import MoulinProg.PFirst3
/-! The packed batch: round 2. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem pfirst_spec {o : Ops} (hO : Tied O o) {R : Par} {i : Place} {rid : Y} {v : View} {key : E2E.Vec} {px sx res hd ks : Vec} (hp : R.pk)
    (hh : Hdr R i 512 (es R.task) (mx R.task) hd px sx) (hk : Keys o R i rid v.s key hd ks) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000)
    (hz : ∀ n, n < word hd 288 → rd sx n = 0) :
    j_pfirst.Does O [] [px, sx, res, hd, ks] fun _ out => out 0 = px ∧ (out 1).size = sx.size ∧ Bnd (out 1) 256 ∧
      Early R i v.s [] px (out 1) ∧ Wrote (R.send v key i []) [] (rd res 0) (mx R.task) hd (out 1) (out 2) := by
  have hR := hh.ok
  obtain ⟨tm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tb⟩ := task_eq hp hR
  have e0 : word hd 280 = eOf R := hh.eng.1
  have sh := hh.size
  have bh := hh.bnd
  have sk := hk.size
  obtain ⟨-, -, big, ss⟩ := hh.eng
  have es : R.send v key i [] = { give := R.pDeal (vw v.s) i } := by
    unfold Par.send
    rw [if_neg (by rw [tb]; decide), if_pos hp]
    rfl
  have no : ∀ {k : Nat} {Q : Prop}, k + 1 ≤ ([] : List Reply).length → Q := fun h => absurd h (Nat.not_succ_le_zero _)
  vc_start
  vc_call pdims_spec O hp hR (z := Lang.zeros 64) hh.toParams rfl (by have := hh.eng; omega)
  rw [e0] at h_j_pdims
  have D := h_j_pdims
  obtain ⟨-, -, e1, -, -⟩ := (At.mk hp hh D).room
  rw [e1] at hz big
  have C : Cx o R i rid v.s key hd ks z sx.size := ⟨hp, hR, hh.toParams, hk, D, big, ss⟩
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := C.fit
  vc_call args (stage1 O hO C rfl hh.bsx hz) (by (try simp only [D.get, D.places, tm]) <;> rfl)
  obtain ⟨c0, s1⟩ := h_j_pdeal
  have d0 := s1.le
  vc_call args (stage2 O hO C s1) (by (try simp only [D.get, D.places, c0]) <;> rfl)
  obtain ⟨c1', s2, t0, t1⟩ := h_j_pdeal
  have d1 := s2.le
  have lc : (cs0 R v.s i ++ cs1 R v.s i).length = c + c1 := by rw [List.length_append, c0, c1']
  vc_step 1
  vc_call args (stage3 O C s2 t0 t1) (by (try simp only [D.get, D.places]) <;> rfl)
  obtain ⟨s3, tg⟩ := h_j_pmix
  vc_call args (fillZ O hO C true s3.low.size s3.low.bnd) (by (try simp only [D.get, D.places, tm]) <;> rfl)
  obtain ⟨b4, w4⟩ := h_j_pfill
  vc_call args (stage5 O C s3 tg b4 w4) (by (try simp only [D.get, D.places, tm, lc, hc]) <;> rfl)
  obtain ⟨s5, lp, ow⟩ := h_j_pmask
  have d5 := s5.le
  vc_step 1
  have lc' : (R.pDeal (vw v.s) i).p.length = c := by omega
  vc_call args (fillZ O hO C false s5.low.size s5.low.bnd) (by (try simp only [D.get, D.places, tm]) <;> rfl)
  obtain ⟨b6, w6⟩ := h_j_pfill
  vc_call args (stage7 O C s5 ow b6 w6) (by (try simp only [D.get, D.places, tm]) <;> rfl)
  vc_call args (stage8 O hO C h_j_pext) (by (try simp only [D.get, D.places]) <;> rfl)
  obtain ⟨c2', s8, g1, d9, d10⟩ := h_j_pdeal
  clear s1 s2 s3 s5 t0 t1 tg b4 w4 b6 w6 ow h_j_pext hz d0 d1 d5 lp lc c0 c1' q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q12 q13
  have sz8 := s8.low.size
  vc_step 1
  have e2 : load64_r = top R.task (eOf R) := by rw [h_load64.1, le_slice_zero (Nat.le_refl _)]; exact e1
  vc_step 1
  vc_call bzero48 O
  vc_call args (stage9 O C s8 g1 d9 d10 (x := x) (by omega) (by omega) h_bzero sz_sx') (by (try simp only [D.places, lc']) <;> rfl)
  obtain ⟨L, g2, t9, t10⟩ := h_j_packw
  have lP := lenZ_P c
  vc_step 1
  have jb := h_j_bytes.1.trans lP
  vc_call args (stage10 O C L (c2' ▸ g2) (c2' ▸ d9) (c2' ▸ d10) (by omega) (by omega) t9 t10) (by (try simp only [D.places, jb, lc', c2']) <;> rfl)
  obtain ⟨L', t11, ln, ln'⟩ := h_j_packw
  rw [lc', ← c2'] at ln
  vc_step 1
  have jb' := h_j_bytes.1.trans lP
  vc
  refine ⟨rfl, L'.size, L'.bnd, ⟨L'.a, L'.b, L'.q, L'.z, fun h => no (Nat.le_of_eq h.symm), no, no, no, no, no, no, no, no, no, no⟩, ?_⟩
  rw [es]
  refine ⟨?_, ⟨⟨Nat.zero_le _, rfl⟩, Nat.zero_le _⟩, ?_, ln'⟩
  · rw [e1, show top R.task (eOf R) + rd res 0 = x by omega]; exact t11
  · rw [ln]; simp [rd_wr, hr, jb']; exact ⟨rfl, rfl⟩
end Threshold.JPf.Pk
