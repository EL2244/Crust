import Nunatak.Band.Proof.SignerKey
/-! # The classes of a signer's refined view

Points with the same refined view share the high bits, the offsets, and each coefficient's type and base; so they share the
shapes and the base points, and the nonce and the commitment of each is its base point plus its hidden offsets. The hidden
offsets fix the point, and every choice of them within the windows is taken by a point of the class, through the one to one
map from hidden draws to views. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

section Class
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

theorem sKey_eq {ω ω' : Draw n × Offsets} (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    (sView H mu A s n ω').1 = (sView H mu A s n ω).1 ∧ ω'.2 = ω.2 ∧
      (∀ i, typeZ H mu A s n ω' i = typeZ H mu A s n ω i ∧ baseZ H mu A s n ω' i = baseZ H mu A s n ω i) ∧
      ∀ k, typeR H mu A s n ω' k = typeR H mu A s n ω k ∧ baseR H mu A s n ω' k = baseR H mu A s n ω k := by
  simp only [sKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, fun i => Prod.mk.inj (congrFun h3 i), fun k => Prod.mk.inj (congrFun h4 k)⟩

variable {H mu A s n}

theorem sChal_congr {ω ω' : Draw n × Offsets} (hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1) :
    sChal H mu A s n ω' = sChal H mu A s n ω := by
  simp only [sChal, hw]

variable (hJ : n.J ≠ 2)
include hJ

theorem tZ_congr {ω ω' : Draw n × Offsets} (hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1) (hz : ω'.2 = ω.2)
    (i : Fin (5 * 256)) : tZ H mu A s n ω' i = tZ H mu A s n ω i := by
  rw [tZ_eq H mu A s n hJ, tZ_eq H mu A s n hJ, sChal_congr hw, hz]

theorem tR_congr {ω ω' : Draw n × Offsets} (hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1) (hz : ω'.2 = ω.2)
    (k : Fin (6 * 256)) : tR H mu A s n ω' k = tR H mu A s n ω k := by
  rw [tR_eq H mu A s n hJ, tR_eq H mu A s n hJ, sChal_congr hw, hz]

theorem nZ_congr {ω ω' : Draw n × Offsets} (hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1) (hz : ω'.2 = ω.2)
    (i : Fin (5 * 256)) (b : ℕ) : nZ H mu A s n ω' i b = nZ H mu A s n ω i b := by
  unfold nZ
  rw [tZ_congr hJ hw hz, sChal_congr hw]

theorem nR_congr {ω ω' : Draw n × Offsets} (hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1) (hz : ω'.2 = ω.2)
    (k : Fin (6 * 256)) (b : ℕ) : nR H mu A s n ω' k b = nR H mu A s n ω k b := by
  unfold nR
  rw [tR_congr hJ hw hz, sChal_congr hw]

theorem cY_congr {ω ω' : Draw n × Offsets} (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    cY H mu A s n ω' = cY H mu A s n ω := by
  obtain ⟨hw, hz, hZ, -⟩ := sKey_eq H mu A s n h
  funext i
  simp only [cY, (hZ i).2, nZ_congr hJ hw hz]

theorem cW_congr {ω ω' : Draw n × Offsets} (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    cW H mu A s n ω' = cW H mu A s n ω := by
  obtain ⟨hw, hz, -, hR⟩ := sKey_eq H mu A s n h
  funext k
  simp only [cW, (hR k).2, nR_congr hJ hw hz, hw]


omit hJ in
theorem vZ_eq_base (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    vZ H mu A s n ω i = baseZ H mu A s n ω i + 8 * hidZ H mu A s n ω i := by
  obtain ⟨h0, h1, h2⟩ := hidZ_of H mu A s n ω i
  unfold baseZ
  by_cases hb : i ∈ (sBand H mu A s n ω).1
  · by_cases hf : FitsZ H mu A s n ω i
    · rw [(h1 hb hf).2]; omega
    · rw [(h2 hb hf).2]; omega
  · rw [(h0 hb).2]; omega

omit hJ in
theorem vR_eq_base (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    vR H mu A s n ω k = baseR H mu A s n ω k + 16 * hidR H mu A s n ω k := by
  obtain ⟨h0, h1, h2⟩ := hidR_of H mu A s n ω k
  unfold baseR
  by_cases hb : k ∈ (sBand H mu A s n ω).2
  · by_cases hf : FitsR H mu A s n ω k
    · rw [(h1 hb hf).2]; omega
    · rw [(h2 hb hf).2]; omega
  · rw [(h0 hb).2]; omega

omit hJ in
theorem natCast_mem_span {h L : ℕ} (hh : h < L) : ((h : ℕ) : Fq) ∈ Regularity.span 0 L :=
  Regularity.mem_span.2 ⟨h, by positivity, by push_cast; omega, rfl⟩

variable (hs : Gyre.Online.Short s)
include hs

theorem open_maps (ω ω' : Draw n × Offsets) (h : sKey H mu A s n ω' = sKey H mu A s n ω) :
    drawY n ω'.1 - cY H mu A s n ω ∈ Fintype.piFinset ((openRun H mu A s n).Y ω) ∧
      drawW A n ω'.1 - cW H mu A s n ω ∈ Fintype.piFinset ((openRun H mu A s n).W ω) := by
  obtain ⟨hw, hz, hZ, hR⟩ := sKey_eq H mu A s n h
  constructor
  · rw [Fintype.mem_piFinset]
    intro i
    have e : drawY n ω'.1 i - cY H mu A s n ω i = (hidZ H mu A s n ω' i : Fq) := by
      rw [y_split H mu A s n hs ω' i, cY_congr hJ h]; ring
    simp only [Pi.sub_apply, e, Run.Y, openRun, shapeZ_eq]
    rw [← (hZ i).1, ← (hZ i).2]
    exact natCast_mem_span (hidZ_lt H mu A s n ω' i)
  · rw [Fintype.mem_piFinset]
    intro k
    have e : drawW A n ω'.1 k - cW H mu A s n ω k = (hidR H mu A s n ω' k : Fq) := by
      rw [w_split H mu A s n hs ω' k, cW_congr hJ h]; ring
    simp only [Pi.sub_apply, e, Run.W, openRun, shapeR_eq]
    rw [← (hR k).1, ← (hR k).2]
    exact natCast_mem_span (hidR_lt H mu A s n ω' k)


omit hJ hs in
theorem natCast_inj_lt {a b : ℕ} (ha : a < q) (hb : b < q) (h : (a : Fq) = (b : Fq)) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem open_inj (ω₁ ω₂ : Draw n × Offsets) (h : sKey H mu A s n ω₂ = sKey H mu A s n ω₁)
    (hy : drawY n ω₁.1 = drawY n ω₂.1) (hw : drawW A n ω₁.1 = drawW A n ω₂.1) : ω₁ = ω₂ := by
  obtain ⟨hw1, hz, hZ, hR⟩ := sKey_eq H mu A s n h
  have vZe : ∀ i, vZ H mu A s n ω₁ i = vZ H mu A s n ω₂ i := fun i => by
    have e1 := y_split H mu A s n hs ω₁ i
    have e2 := y_split H mu A s n hs ω₂ i
    rw [congrFun hy i, e2, cY_congr hJ h] at e1
    have hh : (hidZ H mu A s n ω₂ i : Fq) = (hidZ H mu A s n ω₁ i : Fq) := add_left_cancel e1
    have q1 := vZ_lt H mu A s n ω₁ i
    have q2 := vZ_lt H mu A s n ω₂ i
    have b1 := vZ_eq_base (H := H) (mu := mu) (A := A) (s := s) ω₁ i
    have b2 := vZ_eq_base (H := H) (mu := mu) (A := A) (s := s) ω₂ i
    have hh' := natCast_inj_lt (by omega) (by omega) hh
    rw [b1, b2, hh', (hZ i).2]
  have vRe : ∀ k, vR H mu A s n ω₁ k = vR H mu A s n ω₂ k := fun k => by
    have e1 := w_split H mu A s n hs ω₁ k
    have e2 := w_split H mu A s n hs ω₂ k
    rw [congrFun hw k, e2, cW_congr hJ h] at e1
    have hh : (hidR H mu A s n ω₂ k : Fq) = (hidR H mu A s n ω₁ k : Fq) := add_left_cancel e1
    have q1 := vR_lt H mu A s n ω₁ k
    have q2 := vR_lt H mu A s n ω₂ k
    have b1 := vR_eq_base (H := H) (mu := mu) (A := A) (s := s) ω₁ k
    have b2 := vR_eq_base (H := H) (mu := mu) (A := A) (s := s) ω₂ k
    have hh' := natCast_inj_lt (by omega) (by omega) hh
    rw [b1, b2, hh', (hR k).2]
  have hv : sView H mu A s n ω₁ = sView H mu A s n ω₂ := by
    refine Prod.ext hw1.symm (Prod.ext (funext fun k => ?_) (funext fun i => ?_))
    · rw [← sent_sub_t' H mu A s n ω₁ k, ← sent_sub_t' H mu A s n ω₂ k, vRe k, tR_congr hJ hw1 hz k]
    · rw [← sent_sub_t H mu A s n ω₁ i, ← sent_sub_t H mu A s n ω₂ i, vZe i, tZ_congr hJ hw1 hz i]
  have h1 : ω₁.1 = ω₂.1 := (idealView_bij H mu A s n).1 hv
  exact Prod.ext h1 hz.symm


omit hs hJ in
theorem sParts_known (ω : Draw n × Offsets) (K : Piece) (hK : K ≠ n.J) :
    sParts H mu A s n ω K = part A n.g K (n.X K) (n.u K) (sChal H mu A s n ω) (n.key K) := by
  simp only [sParts, Named.parts, complete, update_of_ne hK]

omit hs in
/-- Two points with the same high bits and offsets share the test's shared values and the other signer's sent value. -/
theorem shared_congr {ω ω' : Draw n × Offsets} (hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1) (hz : ω'.2 = ω.2) :
    sShared H mu A s n ω' = sShared H mu A s n ω ∧ ∀ o : Signer, pieceOf o ≠ n.J →
      sSent H mu A s n ω' o = sSent H mu A s n ω o := by
  have h2 : sParts H mu A s n ω' 2 = sParts H mu A s n ω 2 := by
    rw [sParts_known ω' 2 (Ne.symm hJ), sParts_known ω 2 (Ne.symm hJ), sChal_congr hw]
  refine ⟨?_, fun o ho => ?_⟩
  · simp only [sShared, sharedOf, h2, sChal_congr hw, hw, hz]
  · simp only [sSent, sentOf, sParts_known ω' _ ho, sParts_known ω _ ho, sChal_congr hw, hz]


omit hJ hs in
theorem off0 (v h : ℕ) (hq : v < q) (hh : h < winZ0 (v - 8 * (v % 2 ^ 18 / 8))) :
    v - 8 * (v % 2 ^ 18 / 8) + 8 * h < q ∧ (v - 8 * (v % 2 ^ 18 / 8) + 8 * h) / 2 ^ 18 = v / 2 ^ 18 ∧
      (v - 8 * (v % 2 ^ 18 / 8) + 8 * h) % 2 ^ 18 / 8 = h := by
  unfold winZ0 at hh; simp only [q] at *; omega
omit hJ hs in
theorem off1 (v h : ℕ) (hq : v < q) (hh : h < winZ1 (v - 8 * (v % 64 / 8))) :
    v - 8 * (v % 64 / 8) + 8 * h < q ∧ (v - 8 * (v % 64 / 8) + 8 * h) / 2 ^ 18 = v / 2 ^ 18 ∧
      (v - 8 * (v % 64 / 8) + 8 * h) / 64 = v / 64 ∧ (v - 8 * (v % 64 / 8) + 8 * h) % 64 / 8 = h := by
  unfold winZ1 at hh; simp only [q] at *; omega
omit hJ hs in
theorem off0R (v h : ℕ) (hq : v < q) (hh : h < winR0 (v - 16 * (v % 2 ^ 17 / 16))) :
    v - 16 * (v % 2 ^ 17 / 16) + 16 * h < q ∧ (v - 16 * (v % 2 ^ 17 / 16) + 16 * h) / 2 ^ 17 = v / 2 ^ 17 ∧
      (v - 16 * (v % 2 ^ 17 / 16) + 16 * h) % 2 ^ 17 / 16 = h := by
  unfold winR0 at hh; simp only [q] at *; omega
omit hJ hs in
theorem off1R (v h : ℕ) (hq : v < q) (hh : h < winR1 (v - 16 * (v % 64 / 16))) :
    v - 16 * (v % 64 / 16) + 16 * h < q ∧ (v - 16 * (v % 64 / 16) + 16 * h) / 2 ^ 17 = v / 2 ^ 17 ∧
      (v - 16 * (v % 64 / 16) + 16 * h) / 64 = v / 64 ∧ (v - 16 * (v % 64 / 16) + 16 * h) % 64 / 16 = h := by
  unfold winR1 at hh; simp only [q] at *; omega

omit hs hJ in
theorem offsetZ (ω : Draw n × Offsets) (i : Fin (5 * 256)) (h : ℕ)
    (hh : h < lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i)) :
    baseZ H mu A s n ω i + 8 * h < q ∧ (baseZ H mu A s n ω i + 8 * h) / 2 ^ 18 = vZ H mu A s n ω i / 2 ^ 18 ∧
      (i ∈ (sBand H mu A s n ω).1 → (baseZ H mu A s n ω i + 8 * h) / 64 = vZ H mu A s n ω i / 64) ∧
      (if typeZ H mu A s n ω i = 0 then (baseZ H mu A s n ω i + 8 * h) % 2 ^ 18 / 8
        else if typeZ H mu A s n ω i = 1 then (baseZ H mu A s n ω i + 8 * h) % 64 / 8 else 0) = h := by
  obtain ⟨h0, h1, h2⟩ := hidZ_of H mu A s n ω i
  have hq := vZ_lt H mu A s n ω i
  have hb' : baseZ H mu A s n ω i = vZ H mu A s n ω i - 8 * hidZ H mu A s n ω i := rfl
  by_cases hb : i ∈ (sBand H mu A s n ω).1
  · by_cases hf : FitsZ H mu A s n ω i
    · obtain ⟨t, e⟩ := h1 hb hf
      rw [hb', e] at hh ⊢
      simp only [t, lenZ, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true] at hh ⊢
      obtain ⟨a1, a2, a3, a4⟩ := off1 _ h hq hh
      exact ⟨a1, a2, fun _ => a3, a4⟩
    · obtain ⟨t, e⟩ := h2 hb hf
      rw [hb', e] at hh ⊢
      simp only [t, lenZ, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false] at hh ⊢
      refine ⟨by omega, by omega, fun _ => by omega, by omega⟩
  · obtain ⟨t, e⟩ := h0 hb
    rw [hb', e] at hh ⊢
    simp only [t, lenZ, if_true] at hh ⊢
    obtain ⟨a1, a2, a3⟩ := off0 _ h hq hh
    exact ⟨a1, a2, fun h => absurd h hb, a3⟩

omit hs hJ in
theorem offsetR (ω : Draw n × Offsets) (k : Fin (6 * 256)) (h : ℕ)
    (hh : h < lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k)) :
    baseR H mu A s n ω k + 16 * h < q ∧ (baseR H mu A s n ω k + 16 * h) / 2 ^ 17 = vR H mu A s n ω k / 2 ^ 17 ∧
      (k ∈ (sBand H mu A s n ω).2 → (baseR H mu A s n ω k + 16 * h) / 64 = vR H mu A s n ω k / 64) ∧
      (if typeR H mu A s n ω k = 0 then (baseR H mu A s n ω k + 16 * h) % 2 ^ 17 / 16
        else if typeR H mu A s n ω k = 1 then (baseR H mu A s n ω k + 16 * h) % 64 / 16 else 0) = h := by
  obtain ⟨h0, h1, h2⟩ := hidR_of H mu A s n ω k
  have hq := vR_lt H mu A s n ω k
  have hb' : baseR H mu A s n ω k = vR H mu A s n ω k - 16 * hidR H mu A s n ω k := rfl
  by_cases hb : k ∈ (sBand H mu A s n ω).2
  · by_cases hf : FitsR H mu A s n ω k
    · obtain ⟨t, e⟩ := h1 hb hf
      rw [hb', e] at hh ⊢
      simp only [t, lenR, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true] at hh ⊢
      obtain ⟨a1, a2, a3, a4⟩ := off1R _ h hq hh
      exact ⟨a1, a2, fun _ => a3, a4⟩
    · obtain ⟨t, e⟩ := h2 hb hf
      rw [hb', e] at hh ⊢
      simp only [t, lenR, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false] at hh ⊢
      refine ⟨by omega, by omega, fun _ => by omega, by omega⟩
  · obtain ⟨t, e⟩ := h0 hb
    rw [hb', e] at hh ⊢
    simp only [t, lenR, if_true] at hh ⊢
    obtain ⟨a1, a2, a3⟩ := off0R _ h hq hh
    exact ⟨a1, a2, fun h => absurd h hb, a3⟩


omit hs in
theorem signer_cases (j : Signer) : j = jS n ∨ pieceOf j ≠ n.J := by
  unfold jS
  obtain h | h | h := Nunatak.piece_cases n.J
  · rw [if_pos h, h]; fin_cases j <;> simp
  · rw [if_neg (by rw [h]; decide), h]; fin_cases j <;> simp
  · exact absurd h hJ

omit hs hJ in
theorem fine_of_div {a b : ℕ} (h : a / 64 = b / 64) : fineStart a = fineStart b ∧ fineLen a = fineLen b := by
  unfold fineLen fineStart; rw [h]; exact ⟨rfl, rfl⟩

omit hs in
/-- **Every choice of the hidden offsets within the windows is taken by a point of the class.** -/
theorem open_surj (ω : Draw n × Offsets) (hz : Fin (5 * 256) → ℕ) (hr : Fin (6 * 256) → ℕ)
    (hzl : ∀ i, hz i < lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i))
    (hrl : ∀ k, hr k < lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k)) :
    ∃ ω' : Draw n × Offsets, sKey H mu A s n ω' = sKey H mu A s n ω ∧ (∀ i, hidZ H mu A s n ω' i = hz i) ∧
      ∀ k, hidR H mu A s n ω' k = hr k := by
  let v' : View := ((sView H mu A s n ω).1,
    fun k => ((baseR H mu A s n ω k + 16 * hr k : ℕ) : Fq) - tR H mu A s n ω k,
    fun i => ((baseZ H mu A s n ω i + 8 * hz i : ℕ) : Fq) - tZ H mu A s n ω i)
  obtain ⟨p', hp'⟩ := (idealView_bij H mu A s n).2 v'
  set ω' : Draw n × Offsets := (p', ω.2) with hω'
  have hv : sView H mu A s n ω' = v' := hp'
  have hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1 := by rw [hv]
  have hz' : ω'.2 = ω.2 := rfl
  have vZ' : ∀ i, vZ H mu A s n ω' i = baseZ H mu A s n ω i + 8 * hz i := fun i => by
    have e := sent_sub_t H mu A s n ω' i
    rw [hv, tZ_congr hJ hw hz' i] at e
    exact natCast_inj_lt (vZ_lt H mu A s n ω' i) (offsetZ ω i (hz i) (hzl i)).1 (sub_left_inj.1 e)
  have vR' : ∀ k, vR H mu A s n ω' k = baseR H mu A s n ω k + 16 * hr k := fun k => by
    have e := sent_sub_t' H mu A s n ω' k
    rw [hv, tR_congr hJ hw hz' k] at e
    exact natCast_inj_lt (vR_lt H mu A s n ω' k) (offsetR ω k (hr k) (hrl k)).1 (sub_left_inj.1 e)
  obtain ⟨hsh, hoth⟩ := shared_congr hJ hw hz'
  have tops : topsOf (sSent H mu A s n ω') = topsOf (sSent H mu A s n ω) := by
    funext j
    rcases signer_cases hJ j with hj | hj
    · subst hj
      simp only [topsOf, topOf]
      refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
      · have e1 : ((sSent H mu A s n ω' (jS n)).1 i).val = vZ H mu A s n ω' i := rfl
        have e2 : ((sSent H mu A s n ω (jS n)).1 i).val = vZ H mu A s n ω i := rfl
        dsimp only
        rw [e1, e2, vZ', (offsetZ ω i (hz i) (hzl i)).2.1]
      · have e1 : ((sSent H mu A s n ω' (jS n)).2 k).val = vR H mu A s n ω' k := rfl
        have e2 : ((sSent H mu A s n ω (jS n)).2 k).val = vR H mu A s n ω k := rfl
        dsimp only
        rw [e1, e2, vR', (offsetR ω k (hr k) (hrl k)).2.1]
    · simp only [topsOf, hoth j hj]
  have band : sBand H mu A s n ω' = sBand H mu A s n ω := by
    simp only [sBand, bandAt, hsh, tops]
  have tZ' : ∀ i, typeZ H mu A s n ω' i = typeZ H mu A s n ω i := fun i => by
    unfold typeZ
    rw [band]
    by_cases hb : i ∈ (sBand H mu A s n ω).1
    · have hf : FitsZ H mu A s n ω' i ↔ FitsZ H mu A s n ω i := by
        unfold FitsZ
        have e := fine_of_div ((offsetZ ω i (hz i) (hzl i)).2.2.1 hb)
        rw [vZ' i, e.1, e.2, nZ_congr hJ hw hz']
      simp only [if_pos hb, hf]
    · simp only [if_neg hb]
  have tR' : ∀ k, typeR H mu A s n ω' k = typeR H mu A s n ω k := fun k => by
    unfold typeR
    rw [band]
    by_cases hb : k ∈ (sBand H mu A s n ω).2
    · have hf : FitsR H mu A s n ω' k ↔ FitsR H mu A s n ω k := by
        unfold FitsR
        have e := fine_of_div ((offsetR ω k (hr k) (hrl k)).2.2.1 hb)
        rw [vR' k, e.1, e.2, nR_congr hJ hw hz']
      simp only [if_pos hb, hf]
    · simp only [if_neg hb]
  have hidZ' : ∀ i, hidZ H mu A s n ω' i = hz i := fun i => by
    have := (offsetZ ω i (hz i) (hzl i)).2.2.2
    unfold hidZ
    rw [tZ' i, vZ' i]
    exact this
  have hidR' : ∀ k, hidR H mu A s n ω' k = hr k := fun k => by
    have := (offsetR ω k (hr k) (hrl k)).2.2.2
    unfold hidR
    rw [tR' k, vR' k]
    exact this
  refine ⟨ω', ?_, hidZ', hidR'⟩
  simp only [sKey, hw, hz', Prod.mk.injEq, true_and]
  refine ⟨funext fun i => ?_, funext fun k => ?_⟩
  · rw [tZ' i]
    refine Prod.ext rfl ?_
    show vZ H mu A s n ω' i - 8 * hidZ H mu A s n ω' i = baseZ H mu A s n ω i
    rw [vZ' i, hidZ' i]; omega
  · rw [tR' k]
    refine Prod.ext rfl ?_
    show vR H mu A s n ω' k - 16 * hidR H mu A s n ω' k = baseR H mu A s n ω k
    rw [vR' k, hidR' k]; omega


omit hs hJ in
theorem lenZ_le (τ : Fin 3) (b : ℕ) : lenZ τ b ≤ q := by
  have hq : (1 : ℕ) ≤ q := by norm_num [q]
  unfold lenZ winZ0 winZ1
  split_ifs
  · have := min_le_right (2 ^ 18 * (b / 2 ^ 18 + 1)) q; omega
  · have := min_le_right (64 * (b / 64 + 1)) q; omega
  · omega
omit hs hJ in
theorem lenR_le (τ : Fin 3) (b : ℕ) : lenR τ b ≤ q := by
  have hq : (1 : ℕ) ≤ q := by norm_num [q]
  unfold lenR winR0 winR1
  split_ifs
  · have := min_le_right (2 ^ 17 * (b / 2 ^ 17 + 1)) q; omega
  · have := min_le_right (64 * (b / 64 + 1)) q; omega
  · omega

omit hs hJ in
theorem openY_eq (ω : Draw n × Offsets) :
    (openRun H mu A s n).Y ω = fun i => Regularity.span 0 (lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i)) := by
  funext i; exact shapeZ_eq H mu A s n ω i
omit hs hJ in
theorem openW_eq (ω : Draw n × Offsets) :
    (openRun H mu A s n).W ω = fun k => Regularity.span 0 (lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k)) := by
  funext k; exact shapeR_eq H mu A s n ω k

/-- **The classes of a signer's refined view.** -/
theorem openClassed : Classed (sKey H mu A s n) (fun ω => drawY n ω.1) (fun ω => drawW A n ω.1)
    (openRun H mu A s n).Y (openRun H mu A s n).W (cY H mu A s n) (cW H mu A s n) where
  fixed ω ω' h := by
    obtain ⟨-, -, hZ, hR⟩ := sKey_eq H mu A s n h
    refine ⟨?_, ?_, cY_congr hJ h, cW_congr hJ h⟩
    · rw [openY_eq, openY_eq]; funext i; rw [(hZ i).1, (hZ i).2]
    · rw [openW_eq, openW_eq]; funext k; rw [(hR k).1, (hR k).2]
  maps ω ω' h := open_maps hJ hs ω ω' (mem_keyClass.1 h)
  inj ω ω₁ h₁ ω₂ h₂ hy hw := open_inj hJ hs ω₁ ω₂ ((mem_keyClass.1 h₂).trans (mem_keyClass.1 h₁).symm) hy hw
  card ω := by
    rw [openY_eq, openW_eq, Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [Regularity.card_span 0 (lenZ_le _ _), Regularity.card_span 0 (lenR_le _ _)]
    have hbox : #(Fintype.piFinset (fun i => range (lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i))) ×ˢ
        Fintype.piFinset (fun k => range (lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k)))) =
        (∏ i, lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i)) * ∏ k, lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k) := by
      simp only [card_product, Fintype.card_piFinset, card_range]
    rw [← hbox]
    refine card_bij (fun ω' _ => (fun i => hidZ H mu A s n ω' i, fun k => hidR H mu A s n ω' k)) ?_ ?_ ?_
    · intro ω' h'
      obtain ⟨-, -, hZ, hR⟩ := sKey_eq H mu A s n (mem_keyClass.1 h')
      refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, Fintype.mem_piFinset.2 fun k => mem_range.2 ?_⟩
      · rw [← (hZ i).1, ← (hZ i).2]; exact hidZ_lt H mu A s n ω' i
      · rw [← (hR k).1, ← (hR k).2]; exact hidR_lt H mu A s n ω' k
    · intro ω₁ h₁ ω₂ h₂ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have k₁ := mem_keyClass.1 h₁
      have k₂ := mem_keyClass.1 h₂
      have k12 : sKey H mu A s n ω₂ = sKey H mu A s n ω₁ := k₂.trans k₁.symm
      refine open_inj hJ hs ω₁ ω₂ k12 (funext fun i => ?_) (funext fun k => ?_)
      · rw [y_split H mu A s n hs ω₁ i, y_split H mu A s n hs ω₂ i, cY_congr hJ k12, congrFun e1 i]
      · rw [w_split H mu A s n hs ω₁ k, w_split H mu A s n hs ω₂ k, cW_congr hJ k12, congrFun e2 k]
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      obtain ⟨ω', hk, hz, hr⟩ := open_surj hJ ω p.1 p.2
        (fun i => mem_range.1 (Fintype.mem_piFinset.1 hp1 i)) (fun k => mem_range.1 (Fintype.mem_piFinset.1 hp2 k))
      exact ⟨ω', mem_keyClass.2 hk, Prod.ext (funext hz) (funext hr)⟩

end Class
end Nunatak.Band
