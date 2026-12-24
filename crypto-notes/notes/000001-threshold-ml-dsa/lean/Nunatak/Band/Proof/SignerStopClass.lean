import Nunatak.Band.Proof.SignerStopKey
import Nunatak.Band.Proof.SignerClass
/-! # The classes of a stopped attempt's refined view

Points with the same refined view share the high bits, the offsets, the base of each coefficient of `ψ` and the type and
base of each coefficient of `ψ'`; so they share the shapes and the base points, the nonce of each is its base point plus the
offset of its step, and the commitment its base point plus its hidden offset. The hidden offsets fix the point, and every
choice of them within the windows is taken by a point of the class. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

section StopClass
variable {H : Bytes → Out} {mu : Bytes} {A : Mat} {s : Pair} {n : Named}

theorem stopKey_eq {ω ω' : Draw n × Offsets} (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    (sView H mu A s n ω').1 = (sView H mu A s n ω).1 ∧ ω'.2 = ω.2 ∧
      (∀ i, baseZs H mu A s n ω' i = baseZs H mu A s n ω i) ∧
      ∀ k, typeS H mu A s n ω' k = typeS H mu A s n ω k ∧ baseRs H mu A s n ω' k = baseRs H mu A s n ω k := by
  simp only [stopKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, congrFun h3, fun k => Prod.mk.inj (congrFun h4 k)⟩

/-- Where the coefficient of `ψ'` is not opened whole, its base is the cell's start plus its residue. -/
theorem baseRs_of (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    (¬ CrossS H mu A s n ω k → baseRs H mu A s n ω k = baseR0 H mu A s n ω k ∧
      hidRs H mu A s n ω k = hidR0 H mu A s n ω k) ∧
    (CrossS H mu A s n ω k → baseRs H mu A s n ω k = vR H mu A s n ω k ∧ hidRs H mu A s n ω k = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : hidRs H mu A s n ω k = hidR0 H mu A s n ω k := if_neg h
    exact ⟨by unfold baseRs baseR0; rw [e], e⟩
  · have e : hidRs H mu A s n ω k = 0 := if_pos h
    exact ⟨by unfold baseRs; rw [e]; simp, e⟩

theorem typeS_iff (ω : Draw n × Offsets) (k : Fin (6 * 256)) : typeS H mu A s n ω k = 1 ↔ CrossS H mu A s n ω k := by
  unfold typeS; split_ifs with h <;> simp [h]

variable (hJ : n.J ≠ 2)
include hJ

theorem n0Z_congr {ω ω' : Draw n × Offsets} (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) (i : Fin (5 * 256)) :
    n0Z H mu A s n ω' i = n0Z H mu A s n ω i := by
  obtain ⟨hw, hz, hZ, -⟩ := stopKey_eq h
  unfold n0Z; rw [hZ i, nZ_congr hJ hw hz]

theorem zZs_congr {ω ω' : Draw n × Offsets} (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    zZs H mu A s n ω' = zZs H mu A s n ω := by
  obtain ⟨-, -, hZ, -⟩ := stopKey_eq h
  funext i; simp only [zZs, hZ i, n0Z_congr hJ h i]

theorem cYs_congr {ω ω' : Draw n × Offsets} (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    cYs H mu A s n ω' = cYs H mu A s n ω := by
  funext i; simp only [cYs, n0Z_congr hJ h i]

theorem cWs_congr {ω ω' : Draw n × Offsets} (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    cWs H mu A s n ω' = cWs H mu A s n ω := by
  obtain ⟨hw, hz, -, hR⟩ := stopKey_eq h
  funext k; simp only [cWs, (hR k).2, nR_congr hJ hw hz, hw]

omit hJ in
/-- The shape of a coefficient of the commitment reads its type and base. -/
theorem stopW_eq (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    (stoppedRun H mu A s n).W ω k =
      Regularity.span 0 (if typeS H mu A s n ω k = 0 then winR0 (baseRs H mu A s n ω k) else 1) := by
  simp only [Run.W, stoppedRun, zS]
  by_cases hc : CrossS H mu A s n ω k
  · have t : typeS H mu A s n ω k = 1 := (typeS_iff ω k).2 hc
    rw [t, if_neg (by decide : ¬((1 : Fin 2) = 0)), if_neg (by decide : ¬((1 : Fin 2) = 0))]
  · have t : typeS H mu A s n ω k = 0 := by unfold typeS; rw [if_neg hc]
    rw [t, ((baseRs_of ω k).1 hc).1]


omit hJ in
theorem stopY_eq (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    (stoppedRun H mu A s n).Y ω i = twoShape (zZs H mu A s n ω i) := by
  simp only [Run.Y, stoppedRun, zS, ↓reduceIte]

omit hJ in
theorem shift_zZs (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    (zZs H mu A s n ω i).1 ≤ 32768 ∧ ((zZs H mu A s n ω i).2.2 = -1047552 ∨ (zZs H mu A s n ω i).2.2 = -1047553) :=
  ⟨winZ0_le _, shiftZ_cases _⟩

omit hJ in
theorem hidRs_lt (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    hidRs H mu A s n ω k < (if typeS H mu A s n ω k = 0 then winR0 (baseRs H mu A s n ω k) else 1) := by
  by_cases hc : CrossS H mu A s n ω k
  · have t : typeS H mu A s n ω k = 1 := (typeS_iff ω k).2 hc
    rw [t, if_neg (by decide), ((baseRs_of ω k).2 hc).2]; exact Nat.one_pos
  · have t : typeS H mu A s n ω k = 0 := by unfold typeS; rw [if_neg hc]
    obtain ⟨b, h⟩ := (baseRs_of ω k).1 hc
    rw [t, if_pos rfl, b, h]
    exact hidR0_lt H mu A s n ω k

variable (hs : Gyre.Online.Short s)
include hs

theorem stop_maps (ω ω' : Draw n × Offsets) (h : stopKey H mu A s n ω' = stopKey H mu A s n ω) :
    drawY n ω'.1 - cYs H mu A s n ω ∈ Fintype.piFinset ((stoppedRun H mu A s n).Y ω) ∧
      drawW A n ω'.1 - cWs H mu A s n ω ∈ Fintype.piFinset ((stoppedRun H mu A s n).W ω) := by
  obtain ⟨-, -, -, hR⟩ := stopKey_eq h
  constructor
  · rw [Fintype.mem_piFinset]
    intro i
    have e : drawY n ω'.1 i - cYs H mu A s n ω i = offZ (zZs H mu A s n ω' i) (hidZs H mu A s n ω' i) := by
      rw [y_split_s H mu A s n ω' i, cYs_congr hJ h]; ring
    simp only [Pi.sub_apply, e, stopY_eq, ← zZs_congr hJ h]
    exact offZ_mem (hidZs_lt H mu A s n ω' i)
  · rw [Fintype.mem_piFinset]
    intro k
    have e : drawW A n ω'.1 k - cWs H mu A s n ω k = (hidRs H mu A s n ω' k : Fq) := by
      rw [w_split_s H mu A s n ω' k, cWs_congr hJ h]; ring
    rw [Pi.sub_apply, e, stopW_eq ω k, ← (hR k).1, ← (hR k).2]
    exact natCast_mem_span (hidRs_lt ω' k)

theorem stop_inj (ω₁ ω₂ : Draw n × Offsets) (h : stopKey H mu A s n ω₂ = stopKey H mu A s n ω₁)
    (hy : drawY n ω₁.1 = drawY n ω₂.1) (hw : drawW A n ω₁.1 = drawW A n ω₂.1) : ω₁ = ω₂ := by
  obtain ⟨hw1, hz, hZ, hR⟩ := stopKey_eq h
  have vZe : ∀ i, vZ H mu A s n ω₁ i = vZ H mu A s n ω₂ i := fun i => by
    have e1 := y_split_s H mu A s n ω₁ i
    have e2 := y_split_s H mu A s n ω₂ i
    rw [congrFun hy i, e2, cYs_congr hJ h, zZs_congr hJ h] at e1
    have hh := add_left_cancel e1
    obtain ⟨l1, l2⟩ := shift_zZs ω₁ i
    have hi := offZ_injOn l1 l2 (mem_coe.2 (mem_range.2 (by rw [← zZs_congr hJ h]; exact hidZs_lt H mu A s n ω₂ i)))
      (mem_coe.2 (mem_range.2 (hidZs_lt H mu A s n ω₁ i))) hh
    rw [vZ_eq_baseZs H mu A s n ω₁ i, vZ_eq_baseZs H mu A s n ω₂ i, hi, hZ i]
  have vRe : ∀ k, vR H mu A s n ω₁ k = vR H mu A s n ω₂ k := fun k => by
    have e1 := w_split_s H mu A s n ω₁ k
    have e2 := w_split_s H mu A s n ω₂ k
    rw [congrFun hw k, e2, cWs_congr hJ h] at e1
    have hh : (hidRs H mu A s n ω₂ k : Fq) = (hidRs H mu A s n ω₁ k : Fq) := add_left_cancel e1
    have q1 := vR_lt H mu A s n ω₁ k
    have q2 := vR_lt H mu A s n ω₂ k
    have b1 := vR_eq_baseRs H mu A s n ω₁ k
    have b2 := vR_eq_baseRs H mu A s n ω₂ k
    have hh' := natCast_inj_lt (by omega) (by omega) hh
    rw [b1, b2, hh', (hR k).2]
  have hv : sView H mu A s n ω₁ = sView H mu A s n ω₂ := by
    refine Prod.ext hw1.symm (Prod.ext (funext fun k => ?_) (funext fun i => ?_))
    · rw [← sent_sub_t' H mu A s n ω₁ k, ← sent_sub_t' H mu A s n ω₂ k, vRe k, tR_congr hJ hw1 hz k]
    · rw [← sent_sub_t H mu A s n ω₁ i, ← sent_sub_t H mu A s n ω₂ i, vZe i, tZ_congr hJ hw1 hz i]
  exact Prod.ext ((idealView_bij H mu A s n).1 hv) hz.symm


omit hs in
/-- **Every choice of the hidden offsets within the windows is taken by a point of the stopped class.** -/
theorem stop_surj (ω : Draw n × Offsets) (hz : Fin (5 * 256) → ℕ) (hr : Fin (6 * 256) → ℕ)
    (hzl : ∀ i, hz i < winZ0 (baseZs H mu A s n ω i))
    (hrl : ∀ k, hr k < (if typeS H mu A s n ω k = 0 then winR0 (baseRs H mu A s n ω k) else 1)) :
    ∃ ω' : Draw n × Offsets, stopKey H mu A s n ω' = stopKey H mu A s n ω ∧
      (∀ i, hidZs H mu A s n ω' i = hz i) ∧ ∀ k, hidRs H mu A s n ω' k = hr k := by
  let v' : View := ((sView H mu A s n ω).1,
    fun k => ((baseRs H mu A s n ω k + 16 * hr k : ℕ) : Fq) - tR H mu A s n ω k,
    fun i => ((baseZs H mu A s n ω i + 8 * hz i : ℕ) : Fq) - tZ H mu A s n ω i)
  obtain ⟨p', hp'⟩ := (idealView_bij H mu A s n).2 v'
  set ω' : Draw n × Offsets := (p', ω.2) with hω'
  have hv : sView H mu A s n ω' = v' := hp'
  have hw : (sView H mu A s n ω').1 = (sView H mu A s n ω).1 := by rw [hv]
  have hz' : ω'.2 = ω.2 := rfl
  have oz : ∀ i, baseZs H mu A s n ω i + 8 * hz i < q ∧
      (baseZs H mu A s n ω i + 8 * hz i) / 2 ^ 18 = vZ H mu A s n ω i / 2 ^ 18 ∧
      (baseZs H mu A s n ω i + 8 * hz i) % 2 ^ 18 / 8 = hz i := fun i =>
    off0 _ _ (vZ_lt H mu A s n ω i) (hzl i)
  -- the commitment side, by the type
  have orr : ∀ k, baseRs H mu A s n ω k + 16 * hr k < q ∧
      (¬ CrossS H mu A s n ω k → (baseRs H mu A s n ω k + 16 * hr k) % 2 ^ 17 / 16 = hr k ∧
        baseRs H mu A s n ω k = baseR0 H mu A s n ω k) ∧
      (CrossS H mu A s n ω k → hr k = 0 ∧ baseRs H mu A s n ω k = vR H mu A s n ω k) := fun k => by
    by_cases hc : CrossS H mu A s n ω k
    · have t : typeS H mu A s n ω k = 1 := (typeS_iff ω k).2 hc
      have h0 : hr k = 0 := by have := hrl k; rw [t, if_neg (by decide)] at this; omega
      have b := ((baseRs_of ω k).2 hc).1
      refine ⟨by rw [h0, b]; simpa using vR_lt H mu A s n ω k, fun h => absurd hc h, fun _ => ⟨h0, b⟩⟩
    · have t : typeS H mu A s n ω k = 0 := by unfold typeS; rw [if_neg hc]
      obtain ⟨b, -⟩ := (baseRs_of ω k).1 hc
      have hh := hrl k
      rw [t, if_pos rfl, b] at hh
      have o := off0R _ _ (vR_lt H mu A s n ω k) hh
      refine ⟨by rw [b]; exact o.1, fun _ => ⟨by rw [b]; exact o.2.2, b⟩, fun h => absurd h hc⟩
  have vZ' : ∀ i, vZ H mu A s n ω' i = baseZs H mu A s n ω i + 8 * hz i := fun i => by
    have e := sent_sub_t H mu A s n ω' i
    rw [hv, tZ_congr hJ hw hz' i] at e
    exact natCast_inj_lt (vZ_lt H mu A s n ω' i) (oz i).1 (sub_left_inj.1 e)
  have vR' : ∀ k, vR H mu A s n ω' k = baseRs H mu A s n ω k + 16 * hr k := fun k => by
    have e := sent_sub_t' H mu A s n ω' k
    rw [hv, tR_congr hJ hw hz' k] at e
    exact natCast_inj_lt (vR_lt H mu A s n ω' k) (orr k).1 (sub_left_inj.1 e)
  have hidZ' : ∀ i, hidZs H mu A s n ω' i = hz i := fun i => by
    unfold hidZs; rw [vZ' i]; exact (oz i).2.2
  have baseZ' : ∀ i, baseZs H mu A s n ω' i = baseZs H mu A s n ω i := fun i => by
    show vZ H mu A s n ω' i - 8 * hidZs H mu A s n ω' i = baseZs H mu A s n ω i
    rw [hidZ' i, vZ' i]; omega
  have R' : ∀ k, (CrossS H mu A s n ω' k ↔ CrossS H mu A s n ω k) ∧ hidRs H mu A s n ω' k = hr k ∧
      baseRs H mu A s n ω' k = baseRs H mu A s n ω k := fun k => by
    by_cases hc : CrossS H mu A s n ω k
    · obtain ⟨h0, b⟩ := (orr k).2.2 hc
      have ev : vR H mu A s n ω' k = vR H mu A s n ω k := by rw [vR' k, h0, b]; simp
      have e0 : baseR0 H mu A s n ω' k = baseR0 H mu A s n ω k := by unfold baseR0 hidR0; rw [ev]
      have hc' : CrossS H mu A s n ω' k := by
        unfold CrossS at hc ⊢; rw [e0, nR_congr hJ hw hz']; exact hc
      refine ⟨iff_of_true hc' hc, by rw [((baseRs_of ω' k).2 hc').2, h0], ?_⟩
      rw [((baseRs_of ω' k).2 hc').1, ev, b]
    · obtain ⟨hm, b⟩ := (orr k).2.1 hc
      have hid0 : hidR0 H mu A s n ω' k = hr k := by unfold hidR0; rw [vR' k]; exact hm
      have e0 : baseR0 H mu A s n ω' k = baseR0 H mu A s n ω k := by
        show vR H mu A s n ω' k - 16 * hidR0 H mu A s n ω' k = baseR0 H mu A s n ω k
        rw [hid0, vR' k, b]; omega
      have hc' : ¬ CrossS H mu A s n ω' k := by
        unfold CrossS at hc ⊢; rw [e0, nR_congr hJ hw hz']; exact hc
      obtain ⟨b', h'⟩ := (baseRs_of ω' k).1 hc'
      exact ⟨iff_of_false hc' hc, by rw [h', hid0], by rw [b', e0, b]⟩
  refine ⟨ω', ?_, hidZ', fun k => (R' k).2.1⟩
  simp only [stopKey, hw, hz', Prod.mk.injEq, true_and]
  refine ⟨funext baseZ', funext fun k => Prod.ext ?_ (R' k).2.2⟩
  unfold typeS
  by_cases hc : CrossS H mu A s n ω k
  · rw [if_pos hc, if_pos ((R' k).1.2 hc)]
  · rw [if_neg hc, if_neg fun h => hc ((R' k).1.1 h)]


omit hs hJ in
theorem lenS_le (τ : Fin 2) (b : ℕ) : (if τ = 0 then winR0 b else 1) ≤ q := by
  have := winR0_le b
  have hq : 8192 ≤ q := by norm_num [q]
  split_ifs <;> omega

/-- **The classes of a stopped attempt's refined view.** -/
theorem stopClassed : Classed (stopKey H mu A s n) (fun ω => drawY n ω.1) (fun ω => drawW A n ω.1)
    (stoppedRun H mu A s n).Y (stoppedRun H mu A s n).W (cYs H mu A s n) (cWs H mu A s n) where
  fixed ω ω' h := by
    obtain ⟨-, -, -, hR⟩ := stopKey_eq h
    refine ⟨?_, ?_, cYs_congr hJ h, cWs_congr hJ h⟩
    · funext i; rw [stopY_eq, stopY_eq, zZs_congr hJ h]
    · funext k; rw [stopW_eq, stopW_eq, (hR k).1, (hR k).2]
  maps ω ω' h := stop_maps hJ hs ω ω' (mem_keyClass.1 h)
  inj ω ω₁ h₁ ω₂ h₂ hy hw := stop_inj hJ hs ω₁ ω₂ ((mem_keyClass.1 h₂).trans (mem_keyClass.1 h₁).symm) hy hw
  card ω := by
    have eY : (stoppedRun H mu A s n).Y ω = fun i => twoShape (zZs H mu A s n ω i) := funext (stopY_eq ω)
    have eW : (stoppedRun H mu A s n).W ω = fun k => Regularity.span 0
        (if typeS H mu A s n ω k = 0 then winR0 (baseRs H mu A s n ω k) else 1) := funext (stopW_eq ω)
    rw [eY, eW, Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [Regularity.card_span 0 (lenS_le _ _)]
    have cY : ∀ i, #(twoShape (zZs H mu A s n ω i)) = winZ0 (baseZs H mu A s n ω i) := fun i =>
      card_twoShape (shift_zZs ω i).1 (shift_zZs ω i).2
    simp only [cY]
    have hbox : #(Fintype.piFinset (fun i => range (winZ0 (baseZs H mu A s n ω i))) ×ˢ
        Fintype.piFinset (fun k => range (if typeS H mu A s n ω k = 0 then winR0 (baseRs H mu A s n ω k) else 1))) =
        (∏ i, winZ0 (baseZs H mu A s n ω i)) *
          ∏ k, (if typeS H mu A s n ω k = 0 then winR0 (baseRs H mu A s n ω k) else 1) := by
      simp only [card_product, Fintype.card_piFinset, card_range]
    rw [← hbox]
    refine card_bij (fun ω' _ => (fun i => hidZs H mu A s n ω' i, fun k => hidRs H mu A s n ω' k)) ?_ ?_ ?_
    · intro ω' h'
      obtain ⟨-, -, hZ, hR⟩ := stopKey_eq (mem_keyClass.1 h')
      refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, Fintype.mem_piFinset.2 fun k => mem_range.2 ?_⟩
      · rw [← hZ i]; exact hidZs_lt H mu A s n ω' i
      · rw [← (hR k).1, ← (hR k).2]; exact hidRs_lt ω' k
    · intro ω₁ h₁ ω₂ h₂ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have k₁ := mem_keyClass.1 h₁
      have k₂ := mem_keyClass.1 h₂
      have k12 : stopKey H mu A s n ω₂ = stopKey H mu A s n ω₁ := k₂.trans k₁.symm
      refine stop_inj hJ hs ω₁ ω₂ k12 (funext fun i => ?_) (funext fun k => ?_)
      · rw [y_split_s H mu A s n ω₁ i, y_split_s H mu A s n ω₂ i, cYs_congr hJ k12, zZs_congr hJ k12, congrFun e1 i]
      · rw [w_split_s H mu A s n ω₁ k, w_split_s H mu A s n ω₂ k, cWs_congr hJ k12, congrFun e2 k]
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      obtain ⟨ω', hk, hz, hr⟩ := stop_surj hJ ω p.1 p.2
        (fun i => mem_range.1 (Fintype.mem_piFinset.1 hp1 i)) (fun k => mem_range.1 (Fintype.mem_piFinset.1 hp2 k))
      exact ⟨ω', mem_keyClass.2 hk, Prod.ext (funext hz) (funext hr)⟩

end StopClass
end Nunatak.Band
