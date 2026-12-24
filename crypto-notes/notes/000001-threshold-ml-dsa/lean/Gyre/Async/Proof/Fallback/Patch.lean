import Gyre.Async.Proof.Fallback.Twin
import Gyre.Async.Proof.Signing.MapStepPatch
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Gap
open Gyre.Async Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]
variable (c : Ctx K A P) (B : BoxP A P) (a : K) (δ : Sid P A → Shape → List (Step × List A) → ℕ → ℕ → A)
variable (s : Sid P A) (ys : List Shape) (pub : Pub P A) (k j : ℕ)

def mulGap (hs : List (List A × ℕ)) (ts : List A) : A :=
  ∑ t ∈ Finset.range (c.circ.prods s (.first ys) pub.vals k).length,
    mulW c B s ys pub (.pre k) j hs ts t * δ s (.first ys) pub.vals k t
theorem shift_thirdSum (η : Shape) (vals : List (Step × List A)) (w : ℕ → A) :
    thirdSum w (listOf (shiftCtx c a δ) s η vals (.pre k)) = thirdSum w (listOf c s η vals (.pre k)) +
      constF (-(a • ∑ t ∈ Finset.range (c.circ.prods s η vals k).length, w t * δ s η vals k t)) := by
  have hlen : (listOf c s η vals (.pre k)).length = (c.circ.prods s η vals k).length := by simp [listOf]
  have hlen' : (listOf (shiftCtx c a δ) s η vals (.pre k)).length = (c.circ.prods s η vals k).length := by
    simp [listOf, shiftCtx, shiftCirc]
  have hw : ∀ t ∈ Finset.range (c.circ.prods s η vals k).length,
      w t • (tripleAt (listOf (shiftCtx c a δ) s η vals (.pre k)) t).2.2 =
        w t • (tripleAt (listOf c s η vals (.pre k)) t).2.2 + constF (-(a • (w t * δ s η vals k t))) := by
    intro t htl
    rw [shift_listOf, tripleAt, tripleAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_mapIdx, List.getElem?_eq_getElem (by rw [hlen]; exact Finset.mem_range.1 htl)]
    simp [constF, smul_add, Prod.smul_mk, smul_eq_mul, mul_comm]
  simp only [thirdSum, hlen, hlen']
  rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [constF, Prod.fst_sum]
  · simp [constF, Prod.snd_sum, Finset.smul_sum]
theorem shift_mulSum (hs : List (List A × ℕ)) (ts : List A) : mulSum (shiftCtx c a δ) B s ys pub (.pre k) j hs ts =
    mulSum c B s ys pub (.pre k) j hs ts + constF (-(a • mulGap c B δ s ys pub k j hs ts)) := by
  have hlen : (listOf (shiftCtx c a δ) s (.first ys) pub.vals (.pre k)).length =
      (listOf c s (.first ys) pub.vals (.pre k)).length := by simp [listOf, shiftCtx, shiftCirc]
  rw [mulSum, mulSum, shift_thirdSum, hlen, ← add_assoc]
  rfl
theorem shift_mulMasked (hs : List (List A × ℕ)) (ts : List A) :
    mulMaskedP (shiftCtx c a δ) B s ys pub (.pre k) j hs ts = mulMaskedP c B s ys pub (.pre k) j hs ts := by
  simp only [mulMaskedP, (shift_triple c a δ s _ pub.vals k _).1, (shift_triple c a δ s _ pub.vals k _).2]
  rfl
def mulEndGap (pf : Proof P A) (W : A) : A :=
  throughThree (half c) 0 (sumAfter (half c) (B.rounds s ys (.pre k) 2)
    (chal (B.mulCalls s ys pub (.pre k) j pf.hashes pf.ts).rnd pf.masked) W (fun _ => 0) (B.rounds s ys (.pre k) 2)) 0
    ((B.mulCalls s ys pub (.pre k) j pf.hashes pf.ts).zeta pf.masked)
theorem mulEndGap_smul (pf : Proof P A) (W : A) :
    mulEndGap c B s ys pub k j pf (-(a • W)) = -(a • mulEndGap c B s ys pub k j pf W) := by
  have e : ∀ y : A, -(a • y) = LinearMap.mulLeft A (-algebraMap K A a) y := fun y => by simp [Algebra.smul_def]
  simp only [mulEndGap, e, throughThree_map, sumAfter_map, map_zero]
theorem shift_mulForms (pf : Proof P A) (e : ℕ) (x : Wire → A) :
    (mulFormsP (shiftCtx c a δ) B s ys pub (.pre k) j pf e).ev x = (mulFormsP c B s ys pub (.pre k) j pf e).ev x +
      if e < 2 then 0 else a • -mulEndGap c B s ys pub k j pf (mulGap c B δ s ys pub k j pf.hashes pf.ts) := by
  have hh : half (shiftCtx c a δ) = half c := rfl
  have hw : mulW (shiftCtx c a δ) B = mulW c B := rfl
  simp only [mulFormsP, (shift_triple c a δ s _ pub.vals k _).1, (shift_triple c a δ s _ pub.vals k _).2, shift_mulSum,
    hh, hw, Form.ev, (chainForm_addConst _ _ _ _ _ _ _ _ _ _ _).1, (chainForm_addConst _ _ _ _ _ _ _ _ _ _ _).2,
    add_assoc]
  congr 2
  split_ifs
  · rfl
  · rw [smul_neg]
    exact mulEndGap_smul c B a s ys pub k j pf _
theorem mul_ends_of_lin (pf : Proof P A) (Δ : Wire → A) {e : ℕ} (hl : (mulFormsP c B s ys pub (.pre k) j pf e).lin Δ =
      if e < 2 then 0 else mulEndGap c B s ys pub k j pf (mulGap c B δ s ys pub k j pf.hashes pf.ts)) (x : Wire → A) :
    (mulFormsP (shiftCtx c a δ) B s ys pub (.pre k) j pf e).ev (x + a • Δ) = (mulFormsP c B s ys pub (.pre k) j pf e).ev x := by
  rw [shift_mulForms, Form.ev, Form.ev, map_add, map_smul, hl]
  split_ifs
  · simp
  · rw [smul_neg]
    abel
theorem mul_held_lin (h2 : 2 * half c = 1) (pf : Proof P A)
    (hζ : ∀ v, IsUnit (1 - (B.mulCalls s ys pub (.pre k) j pf.hashes pf.ts).zeta v)) (Δ : Wire → A)
    (hδ : ∀ n < 2 * B.rounds s ys (.pre k) 2 + 4, Δ (B.mask s ys (.pre k) 2 j n) =
      endShift (half c) (B.rounds s ys (.pre k) 2) (B.mulCalls s ys pub (.pre k) j pf.hashes pf.ts).rnd
        (B.mulCalls s ys pub (.pre k) j pf.hashes pf.ts).zeta
        (fun t => linL Δ (mulW c B s ys pub (.pre k) j pf.hashes pf.ts t • (tripleAt (listOf c s (.first ys) pub.vals (.pre k)) t).1))
        (fun t => linL Δ (tripleAt (listOf c s (.first ys) pub.vals (.pre k)) t).2.1)
        (linL Δ (mulSum c B s ys pub (.pre k) j pf.hashes pf.ts) - mulGap c B δ s ys pub k j pf.hashes pf.ts) pf.masked n) :
    ∀ e < 3, (mulFormsP c B s ys pub (.pre k) j pf e).lin Δ =
      if e < 2 then 0 else mulEndGap c B s ys pub k j pf (mulGap c B δ s ys pub k j pf.hashes pf.ts) :=
  fun e he => ends_shift_gap _ _ _ _ _ _ _ _ h2 hζ pf.masked Δ _ hδ e he
structure ReadAlike (hs hs' : List (List A × ℕ)) : Prop where
  weight : c.weight s pub.deals (.pre k) j hs' = c.weight s pub.deals (.pre k) j hs
  theta : B.mulTheta s ys pub (.pre k) j hs' = B.mulTheta s ys pub (.pre k) j hs
  calls : B.mulCalls s ys pub (.pre k) j hs' = B.mulCalls s ys pub (.pre k) j hs
variable {c B s ys pub k j}
theorem ReadAlike.masked {hs hs'} (h : ReadAlike c B s ys pub k j hs hs') (ts : List A) :
    mulMaskedP c B s ys pub (.pre k) j hs' ts = mulMaskedP c B s ys pub (.pre k) j hs ts := by
  unfold mulMaskedP mulW omegaAt
  simp only [h.weight, h.theta, h.calls]
theorem ReadAlike.forms {pf : Proof P A} {hs'} (h : ReadAlike c B s ys pub k j pf.hashes hs') :
    mulFormsP c B s ys pub (.pre k) j { pf with hashes := hs' } = mulFormsP c B s ys pub (.pre k) j pf := by
  unfold mulFormsP mulSum mulW omegaAt
  simp only [h.weight, h.theta, h.calls]
theorem mul_honest_lin {a' : K} (ha : a' * a = 1) (x Δ : Wire → A) (pf : Proof P A)
    (g1 : (mulFormsP c B s ys pub (.pre k) j pf 0).ev x * (mulFormsP c B s ys pub (.pre k) j pf 1).ev x =
      (mulFormsP c B s ys pub (.pre k) j pf 2).ev x)
    (g2 : (mulFormsP (shiftCtx c a δ) B s ys pub (.pre k) j pf 0).ev (x + a • Δ) *
      (mulFormsP (shiftCtx c a δ) B s ys pub (.pre k) j pf 1).ev (x + a • Δ) =
      (mulFormsP (shiftCtx c a δ) B s ys pub (.pre k) j pf 2).ev (x + a • Δ))
    (he : ∀ e < 2, (mulFormsP c B s ys pub (.pre k) j pf e).ev (x + a • Δ) = (mulFormsP c B s ys pub (.pre k) j pf e).ev x) :
    ∀ e < 3, (mulFormsP c B s ys pub (.pre k) j pf e).lin Δ =
      if e < 2 then 0 else mulEndGap c B s ys pub k j pf (mulGap c B δ s ys pub k j pf.hashes pf.ts) := by
  have cancel : ∀ y : A, a • y = 0 → y = 0 := fun y hy => by rw [← one_smul K y, ← ha, mul_smul, hy, smul_zero]
  rw [shift_mulForms, shift_mulForms, shift_mulForms, if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero,
    add_zero, he 0 (by omega), he 1 (by omega), g1] at g2
  intro e he3
  split_ifs with h2e
  · have := he e h2e
    simp only [Form.ev, map_add, map_smul] at this
    exact cancel _ (by linear_combination (exp := 1) this)
  · obtain rfl : e = 2 := by omega
    simp only [Form.ev, map_add, map_smul] at g2
    refine sub_eq_zero.1 (cancel _ ?_)
    rw [smul_sub]
    rw [smul_neg] at g2
    linear_combination (exp := 1) -g2

variable [DecidableEq A] [DecidableEq P] {μ : Move₂ K A P} {st : Step} {cols cols' : List (List A)} {ms ms' : List A}
def Differs (μ : Move₂ K A P) (s : Sid P A) (st : Step) (j : ℕ) (cols cols' : List (List A)) (ms ms' : List A) : Prop :=
  cols'.length = cols.length ∧ ∀ l, (μ.hon s j && μ.hon s l) = true → ∀ u,
    μ.δ s st j l u = (Ctx.vecFor cols' ms' l).getD u 0 - (Ctx.vecFor cols ms l).getD u 0
theorem Differs.vec (h : Differs μ s st j cols cols' ms ms') {l : ℕ}
    (hl : (μ.hon s j && μ.hon s l) = false → Ctx.vecFor cols' ms' l = Ctx.vecFor cols ms l) :
    μ.vec s st j l (Ctx.vecFor cols ms l) = Ctx.vecFor cols' ms' l := by
  unfold Move₂.vec
  split_ifs with hh
  · have hlen : (Ctx.vecFor cols ms l).length = (Ctx.vecFor cols' ms' l).length := by simp [Ctx.vecFor, h.1]
    refine List.ext_getElem (by simpa using hlen) fun u h1 h2 => ?_
    rw [List.getElem_mapIdx, h.2 l hh, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ (hlen ▸ h2)]
    abel
  · exact (hl (by simpa using hh)).symm
theorem Differs.hashes (h : Differs μ s st j cols cols' ms ms') (salts : List ℕ) (hn : salts.length = s.n)
    (hl : ∀ l ∈ s.positions, (μ.hon s j && μ.hon s l) = false → Ctx.vecFor cols' ms' l = Ctx.vecFor cols ms l)
    (hs : ∀ l ∈ s.positions, (μ.hon s j && μ.hon s l) = true → salts.getD (l - 1) 0 = μ.salt s st j l) :
    (s.positions.map fun l => (Ctx.vecFor cols' ms' l,
      (salts.mapIdx fun k v => if μ.hon s j && μ.hon s (k + 1) then 0 else v).getD (l - 1) 0)) =
    μ.hashes s st j (s.positions.map fun l => (Ctx.vecFor cols ms l, salts.getD (l - 1) 0)) := by
  refine List.ext_getElem (by simp [Move₂.hashes]) fun u h1 h2 => ?_
  have hu : u < s.n := by simpa [Sid.positions] using h1
  have hm : u + 1 ∈ s.positions := by simp [Sid.positions]; omega
  have e : s.positions[u]'(by simpa using h1) = u + 1 := by simp [Sid.positions, Nat.add_comm]
  simp only [Move₂.hashes, List.getElem_mapIdx, List.getElem_map, e, Move₂.entry, h.vec (hl _ hm), Nat.add_sub_cancel]
  congr 1
  have ne : (Ctx.vecFor cols ms (u + 1)).isEmpty = false := by simp [Ctx.vecFor]
  rw [List.getD_eq_getElem _ _ (by simpa [hn] using hu), List.getElem_mapIdx, ne]
  cases hh : (μ.hon s j && μ.hon s (u + 1))
  · simp [List.getElem?_eq_getElem (show u < salts.length from hn ▸ hu)]
  · have := hs _ hm hh
    rw [Nat.add_sub_cancel] at this
    rw [this]
    simp
theorem sum_same {f : ℕ} (l : ℕ) (w : ℕ → A) (hc : ∀ col ∈ cols, col.length = f + 1) (hc' : ∀ col ∈ cols', col.length = f + 1)
    (hm : ms.length = f + 1) (hm' : ms'.length = f + 1) (ht : tsOf f w cols' ms' = tsOf f w cols ms) :
    weighted w (Ctx.vecFor cols' ms' l).dropLast + (Ctx.vecFor cols' ms' l).getLastD 0 =
      weighted w (Ctx.vecFor cols ms l).dropLast + (Ctx.vecFor cols ms l).getLastD 0 := by
  simp only [Ctx.vecFor, List.dropLast_concat, List.getLastD_concat]
  rw [lastEntry_eq l w cols hc ms hm, lastEntry_eq l w cols' hc' ms' hm', ht]
  abel
end Gyre.Async.Base.Gap
