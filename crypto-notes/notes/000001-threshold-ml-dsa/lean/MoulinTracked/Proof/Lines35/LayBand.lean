import MoulinTracked.Proof.Lines35.LayNorm
import MoulinTracked.Proof.Lines35.QuadHold

open Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35.Lay

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines35.Quad

variable {Pt L X : Type} [Fintype Pt] [DecidableEq Pt] [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] {D : ℕ}

lemma dirs_le (pt : L → X → Pt) (dr : L → Fin D) (h : ∀ l k l' k', dr l = dr l' → pt l k = pt l' k' → l = l' ∧ k = k')
    (p : Fin D → Prop) [DecidablePred p] {w : Pt → ℝ} (h0 : ∀ P, 0 ≤ w P) :
    ∑ l ∈ univ.filter fun l => p (dr l), ∑ k, w (pt l k) ≤ (univ.filter p).card * ∑ P, w P := by
  have inj : Set.InjOn (fun e : L × X => (dr e.1, pt e.1 e.2)) ((univ.filter fun l => p (dr l)) ×ˢ (univ : Finset X) : Finset _) :=
    fun e _ e' _ g => Prod.ext (h _ _ _ _ (Prod.mk.inj g).1 (Prod.mk.inj g).2).1 (h _ _ _ _ (Prod.mk.inj g).1 (Prod.mk.inj g).2).2
  have := sum_le_sum_of_subset_of_nonneg (f := fun e : Fin D × Pt => w e.2) (t := univ.filter p ×ˢ univ)
    ((image_subset_iff (f := fun e : L × X => (dr e.1, pt e.1 e.2))).2 fun e (he : e ∈ (univ.filter fun l => p (dr l)) ×ˢ (univ : Finset X)) => mem_product.2
      ⟨mem_filter.2 ⟨mem_univ (dr e.1), (mem_filter.1 (mem_product.1 he).1).2⟩, mem_univ (pt e.1 e.2)⟩) fun b _ _ => h0 _
  rw [sum_image inj, sum_product, sum_product] at this
  simpa only [sum_const, nsmul_eq_mul] using this

lemma all_le (pt : L → X → Pt) (dr : L → Fin D) (h : ∀ l k l' k', dr l = dr l' → pt l k = pt l' k' → l = l' ∧ k = k')
    {w : Pt → ℝ} (h0 : ∀ P, 0 ≤ w P) : ∑ l, ∑ k, w (pt l k) ≤ D * ∑ P, w P := by
  simpa using dirs_le pt dr h (fun _ => True) h0

lemma dirs_sq (pt : L → X → Pt) (dr : L → Fin D) (h : ∀ l k l' k', dr l = dr l' → pt l k = pt l' k' → l = l' ∧ k = k')
    (p : Fin D → Prop) [DecidablePred p] (a : L → X → ℝ) {u : ℝ} (u0 : 0 ≤ u) (hu : ∀ l, ∑ k, a l k ^ 2 ≤ u) (z : Pt → ℝ) :
    ∑ l ∈ univ.filter fun l => p (dr l), (∑ k, a l k * z (pt l k)) ^ 2 ≤ (univ.filter p).card * u * ∑ P, z P * z P := by
  refine (sum_le_sum fun l _ => (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right (hu l)
    (sum_nonneg fun _ _ => sq_nonneg _))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (dirs_le pt dr h p (w := fun P => z P ^ 2) fun P => sq_nonneg _) u0).trans_eq ?_
  simp only [pow_two]; ring

lemma lines_sq (pt : L → X → Pt) (dr : L → Fin D) (h : ∀ l k l' k', dr l = dr l' → pt l k = pt l' k' → l = l' ∧ k = k')
    (p : Fin D → Prop) [DecidablePred p] (a : L → X → ℝ) {u : ℝ} (u0 : 0 ≤ u) (hu : ∀ l, ∑ k, a l k ^ 2 ≤ u) (z : Pt → ℝ)
    {I : Type} [Fintype I] (F : I → ℝ) (F0 : ∀ i, 0 ≤ F i) (e : ∀ l, ¬ p (dr l) → I)
    (he : ∀ l hl m hm, e l hl = e m hm → l = m) (hF : ∀ l hl, (∑ k, a l k * z (pt l k)) ^ 2 = F (e l hl)) :
    ∑ l, (∑ k, a l k * z (pt l k)) ^ 2 ≤ (univ.filter p).card * u * ∑ P, z P * z P + ∑ i, F i := by
  rw [← sum_filter_add_sum_filter_not univ fun l => p (dr l)]
  refine add_le_add (dirs_sq pt dr h p a u0 hu z) ?_
  rw [sum_subtype (p := fun l => ¬ p (dr l)) _ (by simp), sum_congr rfl fun (l : {l // ¬ p (dr l)}) _ => hF l.1 l.2]
  exact sum_inj (e := fun l : {l // ¬ p (dr l)} => e l.1 l.2) (fun l m g => Subtype.ext (he _ _ _ _ g)) F0

theorem split2 (pt : L → X → Pt) (dr : L → Fin D) (h : ∀ l k l' k', dr l = dr l' → pt l k = pt l' k' → l = l' ∧ k = k')
    (G : L → (X → Bool) → ℝ) (G0 : ∀ l ζ, 0 ≤ G l ζ) (Z : (Pt → Bool) → ℝ) (Z0 : ∀ ζ, 0 ≤ Z ζ) {f q : ℝ} {Φ : L → ℝ}
    (hf : (D : ℝ) ≤ f) (f0 : 0 < f) (hZ : avg Z ≤ Real.exp q) (hL : ∀ l, avg (G l) ≤ Real.exp (Φ l)) :
    avg (fun ζ : Pt → Bool => Z ζ ^ (1 - D / f) * ∏ l, G l (fun k => ζ (pt l k)) ^ (1 / f)) ≤
      Real.exp ((1 - D / f) * q + (∑ l, Φ l) / f) := by
  have key := hoelder (I := Option (Fin D)) (fun i => i.elim (1 - D / f) fun _ => 1 / f)
    (fun i => i.elim q fun d => ∑ l : {l // dr l = d}, Φ l)
    (fun i ζ => i.elim (Z ζ) fun d => ∏ l : {l // dr l = d}, G l fun k => ζ (pt l k))
    (fun i => by cases i <;> simp only [Option.elim] <;> [exact sub_nonneg.2 ((div_le_one f0).2 hf); positivity])
    (by rw [Fintype.sum_option]; simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    (fun i ζ => by cases i; exacts [Z0 ζ, prod_nonneg fun l _ => G0 _ _])
    (fun i => by
      cases i with
      | none => exact hZ
      | some d =>
        refine (avg_prod (fun (l : {l // dr l = d}) k => pt l k) (fun l k m j e => ?_) fun l => G l).trans_le ?_
        · have := h _ _ _ _ (l.2.trans m.2.symm) e
          exact ⟨Subtype.ext this.1, this.2⟩
        · show _ ≤ Real.exp (∑ l : {l // dr l = d}, Φ l)
          rw [Real.exp_sum]
          exact prod_le_prod₀ (fun l _ => div_nonneg (sum_nonneg fun ζ _ => G0 _ _) (by positivity)) fun l _ => hL l)
  refine le_trans (le_of_eq (congrArg avg (funext fun ζ => ?_))) (key.trans (le_of_eq (congrArg Real.exp ?_)))
  · rw [Fintype.prod_option]
    simp only [Option.elim]
    rw [Real.finsetProd_rpow _ _ (fun d _ => prod_nonneg fun l _ => G0 _ _),
      Fintype.prod_fiberwise dr fun l => G l fun k => ζ (pt l k), ← Real.finsetProd_rpow _ _ fun l _ => G0 _ _]
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← mul_sum, Fintype.sum_fiberwise dr Φ]
    ring

theorem band (pt : L → X → Pt) (dr : L → Fin D) (h : ∀ l k l' k', dr l = dr l' → pt l k = pt l' k' → l = l' ∧ k = k')
    (y r o : L → (X → Bool) → ℝ) (y0 : ∀ l ζ, 0 ≤ y l ζ) (S : (Pt → Bool) → ℝ) {f : ℕ} {t κ c N α β δ q s s' e : ℝ} {Φ : L → ℝ}
    (hf : D ≤ f) (f0 : 0 < f) (hκ : κ = (1 - D / f) * t) (κ0 : 0 ≤ κ * c) (β0 : 0 ≤ β)
    (ho : ∀ ζ, D * S ζ - δ ≤ ∑ l, o l fun k => ζ (pt l k))
    (hZ : avg (fun ζ : Pt → Bool => Real.exp (t * (∑ l, r l (fun k => ζ (pt l k)) - c * S ζ ^ 2 + c * N) + α * S ζ)) ≤ Real.exp q)
    (hL : ∀ l, avg (fun ζ => y l ζ ^ f * Real.exp (-(f * κ * r l ζ)) * Real.exp (β * o l ζ)) ≤ Real.exp (Φ l))
    (h1 : κ * c * s ^ 2 - ((1 - D / f) * α + D / f * β) * s ≤ e) (h2 : κ * c * s' ^ 2 - ((1 - D / f) * α + D / f * β) * s' ≤ e) :
    avg (fun ζ : Pt → Bool => if s ≤ S ζ ∧ S ζ ≤ s' then ∏ l, y l fun k => ζ (pt l k) else 0) ≤
      Real.exp (e - κ * c * N + β * δ / f + ((1 - D / f) * q + (∑ l, Φ l) / f)) := by
  have f1 : (0 : ℝ) < f := by exact_mod_cast f0
  have key := split2 pt dr h (fun l ζ => y l ζ ^ f * Real.exp (-(f * κ * r l ζ)) * Real.exp (β * o l ζ))
    (fun l ζ => by have := y0 l ζ; positivity) _ (fun _ => (Real.exp_pos _).le) (by exact_mod_cast hf) f1 hZ hL
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (Real.exp_pos _).le)
  unfold avg
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun ζ _ => ?_) (by positivity)
  have e1 : ∀ l, (y l (fun k => ζ (pt l k)) ^ f * Real.exp (-(f * κ * r l fun k => ζ (pt l k))) *
      Real.exp (β * o l fun k => ζ (pt l k))) ^ (1 / (f : ℝ)) = y l (fun k => ζ (pt l k)) *
        Real.exp (-(κ * r l fun k => ζ (pt l k)) + β / f * o l fun k => ζ (pt l k)) := fun l => by
    rw [mul_assoc, ← Real.exp_add, Real.mul_rpow (pow_nonneg (y0 _ _) _) (Real.exp_pos _).le, ← Real.exp_mul, one_div,
      Real.pow_rpow_inv_natCast (y0 _ _) f0.ne']
    congr 2; field_simp
  simp only [e1]
  have p0 : 0 ≤ ∏ l, y l fun k => ζ (pt l k) := prod_nonneg fun l _ => y0 _ _
  rw [prod_mul_distrib, ← Real.exp_sum, ← Real.exp_mul, mul_left_comm _ (∏ l, _), mul_left_comm _ (∏ l, _), ← Real.exp_add,
    ← Real.exp_add]
  split_ifs with hs
  · refine le_mul_of_one_le_right p0 (Real.one_le_exp ?_)
    rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum]
    have a1 := mul_le_mul_of_nonneg_left (ho ζ) (div_nonneg β0 f1.le)
    have a2 : κ * c * S ζ ^ 2 - ((1 - D / f) * α + D / f * β) * S ζ ≤ e := by
      generalize (1 - D / f) * α + D / f * β = θ at h1 h2
      rcases le_total θ (κ * c * (s + S ζ)) with g | g
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 g), mul_nonneg κ0 (mul_nonneg (sub_nonneg.2 hs.2)
          (sub_nonneg.2 (hs.1.trans hs.2)))]
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 g)]
    generalize ∑ l, r l (fun k => ζ (pt l k)) = R at *
    generalize ∑ l, o l (fun k => ζ (pt l k)) = O at *
    have a3 : β * δ / f + β / f * (D * S ζ - δ) = D / f * β * S ζ := by ring
    have a4 : (t * (R - c * S ζ ^ 2 + c * N) + α * S ζ) * (1 - D / f) =
        κ * R - κ * c * S ζ ^ 2 + κ * c * N + (1 - D / f) * α * S ζ := by rw [hκ]; ring
    rw [a4]
    linarith
  · positivity

lemma cut_exists {s : ℕ → ℝ} {x : ℝ} (h0 : s 0 ≤ x) : ∀ n, x ≤ s (n + 1) → ∃ i < n + 1, s i ≤ x ∧ x ≤ s (i + 1)
  | 0, h => ⟨0, one_pos, h0, h⟩
  | n + 1, h => by
    rcases le_total x (s (n + 1)) with g | g
    · obtain ⟨i, hi, e⟩ := cut_exists h0 n g
      exact ⟨i, by omega, e⟩
    · exact ⟨n + 1, by omega, g, h⟩

theorem bands {P S : (Pt → Bool) → ℝ} (P0 : ∀ ζ, 0 ≤ P ζ) (hP : ∀ ζ, P (fun k => !ζ k) = P ζ)
    (hS : ∀ ζ, S (fun k => !ζ k) = -S ζ) {s E : ℕ → ℝ} {n : ℕ} (h0 : s 0 ≤ 0) (hN : ∀ ζ, S ζ ≤ s (n + 1))
    (h : ∀ i < n + 1, avg (fun ζ => if s i ≤ S ζ ∧ S ζ ≤ s (i + 1) then P ζ else 0) ≤ E i) :
    avg P ≤ 2 * ∑ i ∈ range (n + 1), E i := by
  let nt : (Pt → Bool) ≃ (Pt → Bool) := ⟨fun ζ k => !ζ k, fun ζ k => !ζ k, fun ζ => by simp, fun ζ => by simp⟩
  let B : (Pt → Bool) → ℝ := fun ζ => ∑ i ∈ range (n + 1), if s i ≤ S ζ ∧ S ζ ≤ s (i + 1) then P ζ else 0
  have B0 : ∀ ζ, 0 ≤ B ζ := fun ζ => sum_nonneg fun i _ => by split_ifs; exacts [P0 ζ, le_rfl]
  have b : ∀ ζ, 0 ≤ S ζ → P ζ ≤ B ζ := fun ζ hζ => by
    obtain ⟨i, hi, e⟩ := cut_exists (h0.trans hζ) n (hN ζ)
    refine le_trans (le_of_eq (if_pos e).symm) (single_le_sum (f := fun i => if s i ≤ S ζ ∧ S ζ ≤ s (i + 1) then P ζ else 0)
      (fun i _ => by split_ifs; exacts [P0 ζ, le_rfl]) (mem_range.2 hi))
  have b2 : ∀ ζ, P ζ ≤ B ζ + B (nt ζ) := fun ζ => by
    rcases le_total 0 (S ζ) with g | g
    · exact (b ζ g).trans (le_add_of_nonneg_right (B0 _))
    · exact ((hP ζ).symm.le.trans (b (nt ζ) ((neg_nonneg.2 g).trans (hS ζ).ge))).trans (le_add_of_nonneg_left (B0 _))
  have a : avg B ≤ ∑ i ∈ range (n + 1), E i := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i hi => h i (mem_range.1 hi))
    simp only [avg, B]
    rw [sum_comm, sum_div]
  unfold avg at a ⊢
  refine (div_le_div_of_nonneg_right (sum_le_sum fun ζ _ => b2 ζ) (by positivity)).trans ?_
  rw [sum_add_distrib, nt.sum_comp B, add_div]
  linarith

end MoulinTracked.Proof.Lines35.Lay
