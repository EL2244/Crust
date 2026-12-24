import MoulinProg.KKeyBase
import MoulinProg.KStepCode
/-! The rows of the table of rounds as numbers. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Par}
/-- The first relation, first mask and number of the relations under working masks in the message on r replies. -/
def maskK (_ : Par) (r : Nat) : Nat × Nat × Nat :=
  (rd j_rowT.data (20 * (r - 2) + 17), rd j_rowT.data (20 * (r - 2) + 18), rd j_rowT.data (20 * (r - 2) + 19))
theorem _root_.Threshold.JCode.j_rowT.size : j_rowT.data.size = 260 := by decide +kernel
theorem _root_.Threshold.JCode.j_rowT.bnd : Bnd j_rowT.data 40000 := Bnd.of_all (by decide) (by decide +kernel)
theorem numG (hg : R.kind = .keygen) (ok : R.Ok) : R.k = 15 ∧ prK R = 22197 ∧ rlK R = 39022 ∧
    (∀ r, r ≤ 15 → rel0 R r = [0, 0, 18728, 28092, 33030, 33831, 34199, 34383, 34475, 34567, 34640, 36976, 38144, 38728, 39020, 39022].getD r 0) ∧
    (∀ r, r < 14 → R.lens.getD r 0 = [18728, 9364, 4938, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2].getD r 0) ∧
    (∀ r, 2 ≤ r → r ≤ 14 → maskK R r = ([26528, 31233, 33030, 33831, 34199, 34383, 0, 0, 34640, 36976, 38144, 38728, 0].getD (r - 2) 0,
      [0, 1564, 3361, 4162, 4530, 4714, 0, 0, 4806, 7142, 8310, 8894, 0].getD (r - 2) 0,
      [1564, 1797, 801, 368, 184, 92, 0, 0, 2336, 1168, 584, 292, 0].getD (r - 2) 0)) ∧
    ∀ r, 2 ≤ r → r ≤ 14 → rd j_rowT.data (20 * (r - 2)) = R.lens.getD (r - 1) 0 := by
  obtain ⟨hl, h9⟩ := lensK hg ok
  have t1 : ∀ n, n < 13 → rd j_rowT.data (20 * n + 17) = [26528, 31233, 33030, 33831, 34199, 34383, 0, 0, 34640, 36976, 38144, 38728, 0].getD n 0 ∧
      rd j_rowT.data (20 * n + 18) = [0, 1564, 3361, 4162, 4530, 4714, 0, 0, 4806, 7142, 8310, 8894, 0].getD n 0 ∧
      rd j_rowT.data (20 * n + 19) = [1564, 1797, 801, 368, 184, 92, 0, 0, 2336, 1168, 584, 292, 0].getD n 0 ∧
      rd j_rowT.data (20 * n) = [18728, 9364, 4938, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2].getD (n + 1) 0 := by decide +kernel
  have nr : R.kind ≠ .reshare := by rw [hg]; exact nofun
  have a : nprod R = 40925 := rfl
  have b : nsq R = 18728 := rfl
  refine ⟨h9, by rw [prK, if_neg nr, a, b], if_neg nr, fun r hr => ?_, fun r _ => by rw [hl], fun r h2 h8 => ?_, fun r h2 h8 => ?_⟩
  · rw [rel0, hl]; revert r; decide +kernel
  · obtain ⟨a, b, c, -⟩ := t1 (r - 2) (by omega)
    rw [maskK, a, b, c]
  · have := (t1 (r - 2) (by omega)).2.2.2
    rw [show r - 2 + 1 = r - 1 by omega] at this; rw [this, hl]

theorem Seg.nil {t p c m : Nat} (h : c = 0) : Seg R t p c m := fun _ _ j hj => by omega
theorem _root_.Threshold.Moulin.Val.Seg.sub {t p c m t' p' c' d : Nat} (h : Seg R t p c m) (e1 : t' = t + d) (e2 : p' = p + m * d) (e3 : d + c' ≤ c) :
    Seg R t' p' c' m := fun cs s j hj => by
  have := h cs s (d + j) (by omega)
  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc] at this
  rw [e1, e2]; exact this
theorem lin_at {cs s a b a' b'} (h : linAt s R cs a = - s (.inl b)) (e1 : a' = a) (e2 : b' = b) : linAt s R cs a' = - s (.inl b') := by rw [e1, e2]; exact h
/-- The row for the message on r replies: its numbers, and what they mean. -/
def TabOk (R : Par) (r : Nat) : Prop := ∃ c t0 p0 c0 m0 t1 p1 c1 m1 t2 p2 c2 m2 t3 p3 c3 m3 tm cm nm : Nat,
  (List.range 20).map (fun k => rd j_rowT.data (20 * (r - 2) + k)) = [c, t0, p0, c0, m0, t1, p1, c1, m1, t2, p2, c2, m2, t3, p3, c3, m3, tm, cm, nm] ∧
  let L := R.lens.getD (r - 1) 0; let r0 := rel0 R r
  (c = L ∧ t0 = r0 ∧ rel0 R (r + 1) = r0 + L ∧ r0 + L ≤ 39022 ∧ L ≤ 9364 ∧ pEnd R r ≤ 22197 ∧
    c0 + c1 + c2 + c3 = L ∧ (t1 = r0 + c0 ∨ c1 = 0 ∧ t1 = r0) ∧ (t2 = r0 + (c0 + c1) ∨ c2 = 0 ∧ t2 = r0) ∧ (t3 = r0 + (c0 + c1 + c2) ∨ c3 = 0 ∧ t3 = r0) ∧
    p0 + m0 * c0 ≤ pEnd R r ∧ p1 + m1 * c1 ≤ pEnd R r ∧ p2 + m2 * c2 ≤ pEnd R r ∧ p3 + m3 * c3 ≤ pEnd R r ∧
    (nm = 0 ∧ tm = 0 ∨ r0 ≤ tm ∧ tm + nm ≤ r0 + L) ∧ 18728 + cm + nm ≤ 59186) ∧
  (m0 ≤ 127 ∧ m1 ≤ 127 ∧ m2 ≤ 127 ∧ m3 ≤ 127) ∧
  Seg R t0 p0 c0 m0 ∧ Seg R t1 p1 c1 m1 ∧ Seg R t2 p2 c2 m2 ∧ Seg R t3 p3 c3 m3 ∧
  ∀ cs s n, n < nm → linAt s R cs (tm + n) = - s (.inl (18728 + cm + n))
theorem rowG (hg : R.kind = .keygen) (ok : R.Ok) {r : Nat} (h2 : 2 ≤ r) (hr : r < 15) : TabOk R r := by
  obtain ⟨-, -, -, r0, ln, -, -⟩ := numG hg ok
  have sg := Val.segK hg ok
  have eL := ln (r - 1) (by omega); have e0 := r0 r (by omega); have e1 := r0 (r + 1) (by omega)
  unfold TabOk pEnd
  dsimp only
  rw [eL, e0, e1]
  clear eL e0 e1 r0 ln
  rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9364, 18728, 0, 9364, 1, 18728, 0, 0, 0, 18728, 0, 0, 0, 18728, 0, 0, 0, 26528, 0, 1564, by decide +kernel, by decide, by decide,
      sg.1.sub (d := 0) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 26528) (c := 0) (j := 1564) (by decide) (n := 0 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨4938, 28092, 9364, 2816, 0, 30908, 9364, 325, 11, 31233, 12939, 325, 5, 31558, 14564, 1472, 1, 31233, 1564, 1797, by decide +kernel, by decide, by decide,
      sg.2.1.sub (d := 0) (by omega) (by omega) (by omega), sg.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), sg.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), sg.2.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega),
      fun cs s n h => lin_at (linWK cs s hg ok (t := 31233) (c := 1564) (j := 3242) (by decide) (n := 0 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨801, 33030, 16036, 64, 2, 33094, 16164, 1, 127, 33095, 16291, 736, 1, 33030, 0, 0, 0, 33030, 3361, 801, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), sg.2.2.2.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), sg.2.2.2.2.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 31233) (c := 1564) (j := 3242) (by decide) (n := 1797 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨368, 33831, 17027, 368, 1, 33831, 0, 0, 0, 33831, 0, 0, 0, 33831, 0, 0, 0, 33831, 4162, 368, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.1.sub (d := 736) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 31233) (c := 1564) (j := 3242) (by decide) (n := 2598 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨184, 34199, 17395, 184, 1, 34199, 0, 0, 0, 34199, 0, 0, 0, 34199, 0, 0, 0, 34199, 4530, 184, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.1.sub (d := 1104) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 31233) (c := 1564) (j := 3242) (by decide) (n := 2966 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨92, 34383, 17579, 92, 1, 34383, 0, 0, 0, 34383, 0, 0, 0, 34383, 0, 0, 0, 34383, 4714, 92, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.1.sub (d := 1288) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 31233) (c := 1564) (j := 3242) (by decide) (n := 3150 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨92, 34475, 17671, 92, 0, 34475, 0, 0, 0, 34475, 0, 0, 0, 34475, 0, 0, 0, 0, 0, 0, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun _ _ _ h => by omega⟩
  · exact ⟨73, 34567, 17671, 73, 0, 34567, 0, 0, 0, 34567, 0, 0, 0, 34567, 0, 0, 0, 0, 0, 0, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.2.1.sub (d := 92) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun _ _ _ h => by omega⟩
  · exact ⟨2336, 34640, 17671, 2336, 1, 34640, 0, 0, 0, 34640, 0, 0, 0, 34640, 0, 0, 0, 34640, 4806, 2336, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 34640) (c := 4806) (j := 4380) (by decide) (n := 0 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨1168, 36976, 20007, 1168, 1, 36976, 0, 0, 0, 36976, 0, 0, 0, 36976, 0, 0, 0, 36976, 7142, 1168, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.2.2.1.sub (d := 2336) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 34640) (c := 4806) (j := 4380) (by decide) (n := 2336 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨584, 38144, 21175, 584, 1, 38144, 0, 0, 0, 38144, 0, 0, 0, 38144, 0, 0, 0, 38144, 8310, 584, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.2.2.1.sub (d := 3504) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 34640) (c := 4806) (j := 4380) (by decide) (n := 3504 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨292, 38728, 21759, 292, 1, 38728, 0, 0, 0, 38728, 0, 0, 0, 38728, 0, 0, 0, 38728, 8894, 292, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.2.2.1.sub (d := 4088) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl, Seg.nil rfl,
      fun cs s n h => lin_at (linWK cs s hg ok (t := 34640) (c := 4806) (j := 4380) (by decide) (n := 4088 + n) (by omega)) (by omega) (by omega)⟩
  · exact ⟨2, 39020, 22051, 1, 74, 39021, 22125, 1, 72, 39020, 0, 0, 0, 39020, 0, 0, 0, 0, 0, 0, by decide +kernel, by decide, by decide,
      sg.2.2.2.2.2.2.2.2.2.2.1.sub (d := 0) (by omega) (by omega) (by omega), sg.2.2.2.2.2.2.2.2.2.2.2.sub (d := 0) (by omega) (by omega) (by omega), Seg.nil rfl, Seg.nil rfl,
      fun _ _ _ h => by omega⟩
theorem cntG (hg : R.kind = .keygen) : R.cntP false = 59186 ∧ R.cntP true = 3253 ∧ R.cntQ false = 32 ∧ R.cntQ true = 2934 :=
  have k := (kNums R).2.2.1 hg
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩
theorem two_kinds (up : ¬ R.pk) (ok : R.Ok) : R.kind = .keygen ∨ R.kind = .reshare := by
  cases h : R.kind
  · exact .inl rfl
  · exact absurd ⟨h, (ok.K_ok h).2⟩ up
  · exact .inr rfl
theorem _root_.Threshold.Moulin.Val.KB.unpacked (kb : KB R) : ¬ R.pk ∧ R.kind ≠ .reshare := by
  rcases kb with h | ⟨h, h'⟩ <;> simp [Par.pk, *]
theorem row_end (R : Par) : 8192 ≤ outEnd R := by
  have : 8192 + 8 * outP R + 4 * outQ R ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  omega
theorem row_eqs (R : Par) : oA R = outEnd R ∧ oB R = oA R + 8 * R.cntP false ∧ oQ0 R = oB R + 8 * R.cntP true ∧
    oQ1 R = oQ0 R + 4 * R.cntQ false ∧ oX R = oQ1 R + 4 * R.cntQ true ∧ oY R = oX R + 8 * prK R ∧ oZ R = oY R + 8 * prK R ∧
    oN R = oZ R + 8 * rlK R ∧ oC R = oN R + 81088 ∧ oC R ≤ oE R := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_add_right ..⟩
theorem row_words {i : Place} {hd px a : Vec} (h : HdrK R i hd px a) : word hd 288 = oE R ∧ oE R + mxK R + 320000 ≤ a.size ∧ 200000 ≤ mxK R := by
  have a := h.eng; have c := row_eqs R
  have d : 200000 ≤ mxK R := Nat.le_max_left ..
  have e : esK R = oE R - oA R := rfl
  omega
/-- The order of the places. -/
theorem row_lay {i : Place} {hd px a : Vec} (up : ¬ R.pk) (hh : HdrK R i hd px a) : 8192 ≤ oA R ∧ oB R = oA R + 8 * R.cntP false ∧
    oQ0 R = oB R + 8 * R.cntP true ∧ oQ1 R = oQ0 R + 4 * R.cntQ false ∧ oX R = oQ1 R + 4 * R.cntQ true ∧ oY R = oX R + 8 * prK R ∧
    oZ R = oY R + 8 * prK R ∧ oN R = oZ R + 8 * rlK R ∧ oN R ≤ oC R ∧ oC R ≤ oE R ∧ word hd 288 = oE R ∧ oE R < 2 ^ 30 ∧
    oE R + mxK R + 320000 ≤ a.size ∧ a.size < 2 ^ 40 ∧ 200000 ≤ mxK R := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := row_eqs R
  obtain ⟨w1, w2, w3⟩ := row_words hh
  exact ⟨c0 ▸ row_end R, c1, c2, c3, c4, c5, c6, c7, c8 ▸ Nat.le_add_right _ _, c9, w1, (places_small up hh.ok hh.toParams).1, w2, hh.eng.2.2.2, w3⟩
theorem IsD.row {d : Vec} (h : IsD R d) : d.size = 18 ∧ rd d 0 = oA R ∧ rd d 1 = oB R ∧ rd d 2 = oQ0 R ∧ rd d 3 = oQ1 R ∧ rd d 4 = oX R ∧
    rd d 5 = oY R ∧ rd d 6 = oZ R ∧ rd d 9 = 972 ∧ rd d 10 = R.M2 ∧ rd d 12 = R.cntP false ∧ rd d 13 = R.cntP true ∧ rd d 14 = R.cntQ false ∧
    rd d 15 = R.cntQ true ∧ rd d 16 = nsq R := by
  have e := fun k => rd_of_toList (i := k) h
  exact ⟨size_of_toList h, e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 9, e 10, e 12, e 13, e 14, e 15, e 16⟩
end Threshold.JPf
