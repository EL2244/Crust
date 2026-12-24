import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintGoodAvg`, cut to what is used here, with no constant changed.
open Common Common.Smoothing Rime.Lemmas.Smoothing

open scoped BigOperators ENNReal
open Real Finset Matrix

namespace Rime.Lemmas.GaussianHints.Good
open Common (Fq)
open Common.Smoothing (Rq nega rmul)
open Common.Smoothing (th dualVar epsM slots)
open Rime.Lemmas.Smoothing (SJ IJ WJ)
open Rime.Lemmas.Ring

noncomputable def avgB (k l : ℕ) (f1 f2 : Fq → ℝ) : ℝ :=
  (f1 0 ^ (256 * l) * f2 0 ^ (256 * k) - 1) +
    ∑ J ∈ univ.filter (fun J : Finset (Fin 256) => J ≠ univ),
      (Smoothing.SJ f2 J ^ k - 1) * (Smoothing.SJ f1 J / (q : ℝ) ^ (256 - #J)) ^ l

theorem avg_generic_kl {k l : ℕ} {R σ : Type*} [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype σ]
    [DecidableEq σ] (W : Finset σ → Finset R) (Jf : (Fin k → R) → Finset σ)
    (φ : (Fin k → R) → (Fin k → R) →+ R)
    (hrange : ∀ v h, h ∈ W (Jf v) ↔ h ∈ Set.range (φ v))
    (hmem : ∀ v i, v i ∈ W (Jf v)) (hzero : ∀ v, v ≠ 0 → Jf v ≠ univ)
    (h0W : ∀ J, (0 : R) ∈ W J) (hφ0 : ∀ x, φ 0 x = 0)
    (F1 F2 : R → ℝ) (h1 : ∀ x, 0 ≤ F1 x) (h2 : ∀ x, 0 ≤ F2 x) (h20 : 1 ≤ F2 0) :
    (∑ B : Fin l → Fin k → R,
        (∑ v : Fin k → R, (∏ c, F1 (φ v (B c))) * ∏ r, F2 (v r) - 1)) /
      (Fintype.card (Fin l → Fin k → R) : ℝ) ≤
    (F1 0 ^ l * F2 0 ^ k - 1) + ∑ J ∈ univ.filter (fun J : Finset σ => J ≠ univ),
      ((∑ x ∈ W J, F2 x) ^ k - 1) * ((∑ x ∈ W J, F1 x) / (#(W J) : ℝ)) ^ l := by
  set C : ℝ := ((Fintype.card (Fin l → Fin k → R) : ℕ) : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  set m : Finset σ → ℝ := fun J => ((∑ x ∈ W J, F1 x) / (#(W J) : ℝ)) ^ l with hm
  have hm0 : ∀ J, 0 ≤ m J := fun J =>
    pow_nonneg (div_nonneg (Finset.sum_nonneg fun x _ => h1 x) (Nat.cast_nonneg _)) _
  have havg : ∀ v, (∑ B : Fin l → Fin k → R, ∏ c, F1 (φ v (B c))) / C = m (Jf v) := by
    intro v
    rw [hC, avg_pow l (fun x => F1 (φ v x)), avg_hom (φ v) (W (Jf v)) (hrange v) F1]
  have havg0 : (∑ B : Fin l → Fin k → R, ∏ c, F1 (φ 0 (B c))) / C = F1 0 ^ l := by
    simp only [hφ0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      nsmul_eq_mul]
    rw [← hC]; field_simp
  have hL : (∑ B : Fin l → Fin k → R,
        (∑ v : Fin k → R, (∏ c, F1 (φ v (B c))) * ∏ r, F2 (v r) - 1)) / C =
      ∑ v : Fin k → R, ((∑ B : Fin l → Fin k → R, ∏ c, F1 (φ v (B c))) / C) * ∏ r, F2 (v r) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← hC, sub_div, div_self hCpos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]; ring
  rw [hL, ← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : Fin k → R)), havg0]
  have hP0 : ∏ r : Fin k, F2 ((0 : Fin k → R) r) = F2 0 ^ k := by simp
  rw [hP0]
  have hrest : ∑ v ∈ univ.erase (0 : Fin k → R),
      ((∑ B : Fin l → Fin k → R, ∏ c, F1 (φ v (B c))) / C) * ∏ r, F2 (v r) ≤
      ∑ J ∈ univ.filter (fun J : Finset σ => J ≠ univ),
        ((∑ x ∈ W J, F2 x) ^ k - 1) * m J := by
    simp only [havg]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.erase (0 : Fin k → R))
      (t := univ.filter (fun J : Finset σ => J ≠ univ)) (g := Jf)
      (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hzero v (Finset.mem_erase.1 hv).1⟩)]
    refine Finset.sum_le_sum fun J _ => ?_
    have e1 : ∑ v ∈ (univ.erase (0 : Fin k → R)).filter (fun v => Jf v = J),
        m (Jf v) * ∏ r, F2 (v r) =
        (∑ v ∈ (univ.erase (0 : Fin k → R)).filter (fun v => Jf v = J), ∏ r, F2 (v r)) * m J := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.1 hv).2, mul_comm]
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (hm0 J)
    have e2 := Finset.prod_univ_sum (fun _ : Fin k => W J) (fun _ x => F2 x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e2
    have h0mem : (0 : Fin k → R) ∈ Fintype.piFinset (fun _ : Fin k => W J) :=
      Fintype.mem_piFinset.2 fun _ => h0W J
    rw [e2, ← Finset.add_sum_erase _ _ h0mem, hP0]
    have e3 : ∑ v ∈ (univ.erase (0 : Fin k → R)).filter (fun v => Jf v = J), ∏ r, F2 (v r) ≤
        ∑ v ∈ (Fintype.piFinset (fun _ : Fin k => W J)).erase 0, ∏ r, F2 (v r) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun v _ _ => Finset.prod_nonneg fun r _ => h2 _)
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hv1).1, Fintype.mem_piFinset.2 fun r => ?_⟩
      rw [← hv2]; exact hmem v r
    have e4 : (1 : ℝ) ≤ F2 0 ^ k := one_le_pow₀ h20
    linarith
  linarith

def colMapK {k : ℕ} (v : Fin k → Rq) : (Fin k → Rq) →+ Rq where
  toFun col := ∑ r, rmul (cj (col r)) (v r)
  map_zero' := by simp [Smoothing.cj_zero, rmul_zero_left]
  map_add' a b := by
    simp only [Pi.add_apply, Smoothing.cj_add, rmul_add_left, Finset.sum_add_distrib]

theorem colMapK_apply {k : ℕ} (v col : Fin k → Rq) : colMapK v col = ∑ r, rmul (cj (col r)) (v r) := rfl

theorem slots_colMapK {k : ℕ} (v col : Fin k → Rq) (j : Fin 256) :
    slots (colMapK v col) j = ∑ r, slots (cj (col r)) j * slots (v r) j := by
  rw [colMapK_apply, Smoothing.slots_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [Smoothing.slots_rmul]; rfl

def JofK {k : ℕ} (v : Fin k → Rq) : Finset (Fin 256) := univ.filter (fun j => ∀ r, slots (v r) j = 0)

theorem mem_JofK {k : ℕ} {v : Fin k → Rq} {j : Fin 256} : j ∈ JofK v ↔ ∀ r, slots (v r) j = 0 := by
  unfold JofK; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem range_colMapK {k : ℕ} (v : Fin k → Rq) (x : Rq) : x ∈ Smoothing.IJ (JofK v) ↔ x ∈ Set.range (colMapK v) := by
  constructor
  · intro hx
    have hch : ∀ j : Fin 256, ∃ y : Fin k → Fq, ∑ r, y r * slots (v r) j = slots x j := by
      intro j
      by_cases hj : j ∈ JofK v
      · exact ⟨0, by rw [Smoothing.mem_IJ.1 hx j hj]; simp⟩
      · rw [mem_JofK, not_forall] at hj
        obtain ⟨k0, hk0⟩ := hj
        refine ⟨Pi.single k0 (slots x j / slots (v k0) j), ?_⟩
        rw [Finset.sum_eq_single k0]
        · rw [Pi.single_eq_same, div_mul_cancel₀ _ hk0]
        · intro r _ hr; rw [Pi.single_eq_of_ne hr, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    choose y hy using hch
    have hc : ∀ r, ∃ c : Rq, slots c = fun j => y j r := fun r => slots_bijective.2 _
    choose c hc using hc
    refine ⟨fun r => cj (c r), slots_injective ?_⟩
    funext j
    rw [slots_colMapK, ← hy j]
    exact Finset.sum_congr rfl fun r _ => by rw [cj_cj, hc r]
  · rintro ⟨col, rfl⟩
    refine Smoothing.mem_IJ.2 fun j hj => ?_
    rw [slots_colMapK]
    exact Finset.sum_eq_zero fun r _ => by rw [mem_JofK.1 hj r, mul_zero]

theorem JofK_ne_univ {k : ℕ} (v : Fin k → Rq) (hv : v ≠ 0) : JofK v ≠ univ := by
  intro h
  apply hv
  funext r
  apply slots_injective
  funext j
  have : j ∈ JofK v := h ▸ Finset.mem_univ j
  rw [mem_JofK.1 this r, Pi.zero_apply, Smoothing.slots_zero, Pi.zero_apply]

theorem colMapK_zero {k : ℕ} (x : Fin k → Rq) : colMapK 0 x = 0 := by
  rw [colMapK_apply]
  exact Finset.sum_eq_zero fun r _ => by simp [rmul]

theorem barA_inl {k l : ℕ} (A : Ring.Mat k l) (a : Fin k × Fin 256 → Fq) (c : Fin l) (i : Fin 256) :
    ((Ring.barA A)ᵀ *ᵥ a) (Sum.inl (c, i)) = colMapK (fun r j => a (r, j)) (fun r => A r c) i := by
  rw [colMapK_apply, Finset.sum_apply]
  simp only [rmul, ← nega_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  rfl

theorem barA_inr {k l : ℕ} (A : Ring.Mat k l) (a : Fin k × Fin 256 → Fq) (p : Fin k × Fin 256) :
    ((Ring.barA A)ᵀ *ᵥ a) (Sum.inr p) = a p := by
  have h : ∀ i, Ring.barA A i (Sum.inr p) = if i = p then 1 else 0 := fun i => Matrix.one_apply
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ p, if_pos (Finset.mem_univ _)]

end Rime.Lemmas.GaussianHints.Good
