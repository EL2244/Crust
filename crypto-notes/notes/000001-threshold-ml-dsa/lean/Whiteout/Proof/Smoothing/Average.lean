import Whiteout.Proof.Smoothing.Slots
/-! # The dual sum in the mean over the matrix -/

namespace Whiteout.Smoothing
open Real Finset Matrix
section

theorem sum_hom {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [DecidableEq H]
    (φ : G →+ H) (W : Finset H) (hW : ∀ h, h ∈ W ↔ h ∈ Set.range φ) (F : H → ℝ) :
    ∑ g, F (φ g) = (#(univ.filter (fun g => φ g = 0)) : ℝ) * ∑ h ∈ W, F h := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := W) (g := fun g => φ g)
    (fun g _ => (hW _).2 ⟨g, rfl⟩), Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have h1 : ∑ g ∈ univ.filter (fun g => φ g = h), F (φ g) =
      ∑ g ∈ univ.filter (fun g => φ g = h), F h :=
    Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have := AddMonoidHom.card_fiber_eq_of_mem_range φ ((hW h).1 hh) (⟨0, map_zero φ⟩ : (0 : H) ∈ Set.range φ)
  exact_mod_cast this

theorem avg_hom {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [DecidableEq H]
    (φ : G →+ H) (W : Finset H) (hW : ∀ h, h ∈ W ↔ h ∈ Set.range φ) (F : H → ℝ) :
    (∑ g, F (φ g)) / (Fintype.card G : ℝ) = (∑ h ∈ W, F h) / (#W : ℝ) := by
  have h1 := sum_hom φ W hW F
  have h2 := sum_hom φ W hW (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  have hK : (#(univ.filter (fun g => φ g = 0)) : ℝ) ≠ 0 := by
    have : 0 < #(univ.filter (fun g => φ g = 0)) :=
      Finset.card_pos.2 ⟨0, by simp⟩
    exact_mod_cast this.ne'
  rw [h1, h2, mul_div_mul_left _ _ hK]

theorem avg_pow {X : Type*} [Fintype X] (m : ℕ) (G : X → ℝ) :
    (∑ B : Fin m → X, ∏ l, G (B l)) / (Fintype.card (Fin m → X) : ℝ) =
      ((∑ x, G x) / (Fintype.card X : ℝ)) ^ m := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset X)) (fun _ x => G x)
  rw [Fintype.piFinset_univ] at h
  rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, div_pow]
  push_cast
  rfl

theorem avg_generic {R σ : Type*} [AddCommGroup R] [Fintype R] [DecidableEq R] [Fintype σ]
    [DecidableEq σ] (W : Finset σ → Finset R) (Jof : (Fin 6 → R) → Finset σ)
    (φ : (Fin 6 → R) → (Fin 6 → R) →+ R)
    (hrange : ∀ v h, h ∈ W (Jof v) ↔ h ∈ Set.range (φ v))
    (hmem : ∀ v k, v k ∈ W (Jof v)) (hzero : ∀ v, v ≠ 0 → Jof v ≠ univ)
    (h0W : ∀ J, (0 : R) ∈ W J) (hφ0 : ∀ x, φ 0 x = 0)
    (F1 F2 : R → ℝ) (h1 : ∀ x, 0 ≤ F1 x) (h2 : ∀ x, 0 ≤ F2 x) (h20 : 1 ≤ F2 0) :
    (∑ B : Fin 5 → Fin 6 → R,
        (∑ v : Fin 6 → R, (∏ l, F1 (φ v (B l))) * ∏ k, F2 (v k) - 1)) /
      (Fintype.card (Fin 5 → Fin 6 → R) : ℝ) ≤
    (F1 0 ^ 5 * F2 0 ^ 6 - 1) + ∑ J ∈ univ.filter (fun J : Finset σ => J ≠ univ),
      ((∑ x ∈ W J, F2 x) ^ 6 - 1) * ((∑ x ∈ W J, F1 x) / (#(W J) : ℝ)) ^ 5 := by
  set C : ℝ := ((Fintype.card (Fin 5 → Fin 6 → R) : ℕ) : ℝ) with hC
  have hCpos : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  set m : Finset σ → ℝ := fun J => ((∑ x ∈ W J, F1 x) / (#(W J) : ℝ)) ^ 5 with hm
  have hm0 : ∀ J, 0 ≤ m J := fun J =>
    pow_nonneg (div_nonneg (Finset.sum_nonneg fun x _ => h1 x) (Nat.cast_nonneg _)) _
  have havg : ∀ v, (∑ B : Fin 5 → Fin 6 → R, ∏ l, F1 (φ v (B l))) / C = m (Jof v) := by
    intro v
    rw [hC, avg_pow 5 (fun x => F1 (φ v x)), avg_hom (φ v) (W (Jof v)) (hrange v) F1]
  have havg0 : (∑ B : Fin 5 → Fin 6 → R, ∏ l, F1 (φ 0 (B l))) / C = F1 0 ^ 5 := by
    simp only [hφ0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      nsmul_eq_mul]
    rw [← hC]; field_simp
  have hL : (∑ B : Fin 5 → Fin 6 → R,
        (∑ v : Fin 6 → R, (∏ l, F1 (φ v (B l))) * ∏ k, F2 (v k) - 1)) / C =
      ∑ v : Fin 6 → R, ((∑ B : Fin 5 → Fin 6 → R, ∏ l, F1 (φ v (B l))) / C) * ∏ k, F2 (v k) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← hC, sub_div, div_self hCpos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]; ring
  rw [hL, ← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : Fin 6 → R)), havg0]
  have hP0 : ∏ k : Fin 6, F2 ((0 : Fin 6 → R) k) = F2 0 ^ 6 := by simp
  rw [hP0]
  have hrest : ∑ v ∈ univ.erase (0 : Fin 6 → R),
      ((∑ B : Fin 5 → Fin 6 → R, ∏ l, F1 (φ v (B l))) / C) * ∏ k, F2 (v k) ≤
      ∑ J ∈ univ.filter (fun J : Finset σ => J ≠ univ),
        ((∑ x ∈ W J, F2 x) ^ 6 - 1) * m J := by
    simp only [havg]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.erase (0 : Fin 6 → R))
      (t := univ.filter (fun J : Finset σ => J ≠ univ)) (g := Jof)
      (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hzero v (Finset.mem_erase.1 hv).1⟩)]
    refine Finset.sum_le_sum fun J _ => ?_
    have e1 : ∑ v ∈ (univ.erase (0 : Fin 6 → R)).filter (fun v => Jof v = J),
        m (Jof v) * ∏ k, F2 (v k) =
        (∑ v ∈ (univ.erase (0 : Fin 6 → R)).filter (fun v => Jof v = J), ∏ k, F2 (v k)) * m J := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.1 hv).2, mul_comm]
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (hm0 J)
    have e2 := Finset.prod_univ_sum (fun _ : Fin 6 => W J) (fun _ x => F2 x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e2
    have h0mem : (0 : Fin 6 → R) ∈ Fintype.piFinset (fun _ : Fin 6 => W J) :=
      Fintype.mem_piFinset.2 fun _ => h0W J
    rw [e2, ← Finset.add_sum_erase _ _ h0mem, hP0]
    have e3 : ∑ v ∈ (univ.erase (0 : Fin 6 → R)).filter (fun v => Jof v = J), ∏ k, F2 (v k) ≤
        ∑ v ∈ (Fintype.piFinset (fun _ : Fin 6 => W J)).erase 0, ∏ k, F2 (v k) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun v _ _ => Finset.prod_nonneg fun k _ => h2 _)
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hv1).1, Fintype.mem_piFinset.2 fun k => ?_⟩
      rw [← hv2]; exact hmem v k
    have e4 : (1 : ℝ) ≤ F2 0 ^ 6 := one_le_pow₀ h20
    linarith
  linarith

end
def cj (a : Base.Negacyclic.Rq) : Base.Negacyclic.Rq := fun i => if i = 0 then a 0 else -a (-i)

theorem cj_cj (a : Base.Negacyclic.Rq) : cj (cj a) = a := by
  funext i
  by_cases h : i = 0
  · simp [cj, h]
  · have h' : -i ≠ 0 := neg_ne_zero.2 h
    simp [cj, h, h']

theorem nega_transpose (a : Base.Negacyclic.Rq) : (Base.Negacyclic.nega a)ᵀ = Base.Negacyclic.nega (cj a) := by
  ext i j
  simp only [Matrix.transpose_apply, Base.Negacyclic.nega, cj]
  rcases lt_trichotomy i j with h | h | h
  · have h1 : i - j ≠ 0 := sub_ne_zero.2 h.ne
    rw [if_pos h.le, if_neg (not_le.2 h), if_neg h1, neg_neg, neg_sub]
  · subst h; simp
  · have h1 : i - j ≠ 0 := sub_ne_zero.2 h.ne'
    rw [if_neg (not_le.2 h), if_pos h.le, if_neg h1, neg_sub]

theorem cj_add (a b : Base.Negacyclic.Rq) : cj (a + b) = cj a + cj b := by
  funext i
  by_cases h : i = 0
  · simp [cj, h]
  · simp only [cj, if_neg h, Pi.add_apply]; ring
theorem cj_zero : cj 0 = 0 := by funext i; simp [cj]

def colMap (v : Fin 6 → Base.Negacyclic.Rq) : (Fin 6 → Base.Negacyclic.Rq) →+ Base.Negacyclic.Rq where
  toFun col := ∑ k, Base.Negacyclic.rmul (cj (col k)) (v k)
  map_zero' := by simp [cj_zero, Base.Negacyclic.rmul_zero_left]
  map_add' a b := by
    simp only [Pi.add_apply, cj_add, Base.Negacyclic.rmul_add_left, Finset.sum_add_distrib]
theorem colMap_apply (v col : Fin 6 → Base.Negacyclic.Rq) : colMap v col = ∑ k, Base.Negacyclic.rmul (cj (col k)) (v k) := rfl

theorem slots_colMap (v col : Fin 6 → Base.Negacyclic.Rq) (j : Fin 256) :
    slots (colMap v col) j = ∑ k, slots (cj (col k)) j * slots (v k) j := by
  rw [colMap_apply, slots_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [slots_rmul]; rfl
def Jof (v : Fin 6 → Base.Negacyclic.Rq) : Finset (Fin 256) := univ.filter (fun j => ∀ k, slots (v k) j = 0)

theorem mem_Jof {v : Fin 6 → Base.Negacyclic.Rq} {j : Fin 256} : j ∈ Jof v ↔ ∀ k, slots (v k) j = 0 := by
  unfold Jof; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem range_colMap (v : Fin 6 → Base.Negacyclic.Rq) (x : Base.Negacyclic.Rq) : x ∈ IJ (Jof v) ↔ x ∈ Set.range (colMap v) := by
  constructor
  · intro hx
    have hch : ∀ j : Fin 256, ∃ y : Fin 6 → Base.Negacyclic.Fq, ∑ k, y k * slots (v k) j = slots x j := by
      intro j
      by_cases hj : j ∈ Jof v
      · exact ⟨0, by rw [mem_IJ.1 hx j hj]; simp⟩
      · rw [mem_Jof, not_forall] at hj
        obtain ⟨k0, hk0⟩ := hj
        refine ⟨Pi.single k0 (slots x j / slots (v k0) j), ?_⟩
        rw [Finset.sum_eq_single k0]
        · rw [Pi.single_eq_same, div_mul_cancel₀ _ hk0]
        · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    choose y hy using hch
    have hc : ∀ k, ∃ c : Base.Negacyclic.Rq, slots c = fun j => y j k := fun k => slots_bijective.2 _
    choose c hc using hc
    refine ⟨fun k => cj (c k), slots_injective ?_⟩
    funext j
    rw [slots_colMap, ← hy j]
    exact Finset.sum_congr rfl fun k _ => by rw [cj_cj, hc k]
  · rintro ⟨col, rfl⟩
    refine mem_IJ.2 fun j hj => ?_
    rw [slots_colMap]
    exact Finset.sum_eq_zero fun k _ => by rw [mem_Jof.1 hj k, mul_zero]

theorem Jof_ne_univ (v : Fin 6 → Base.Negacyclic.Rq) (hv : v ≠ 0) : Jof v ≠ univ := by
  intro h
  apply hv
  funext k
  apply slots_injective
  funext j
  have : j ∈ Jof v := h ▸ Finset.mem_univ j
  rw [mem_Jof.1 this k, Pi.zero_apply, slots_zero, Pi.zero_apply]

theorem colMap_zero (x : Fin 6 → Base.Negacyclic.Rq) : colMap 0 x = 0 := by
  rw [colMap_apply]
  exact Finset.sum_eq_zero fun k _ => by simp [Base.Negacyclic.rmul]

theorem barA_inl (A : Base.Negacyclic.Mat) (a : Fin 6 × Fin 256 → Base.Negacyclic.Fq) (l : Fin 5) (i : Fin 256) :
    ((barA A)ᵀ *ᵥ a) (Sum.inl (l, i)) = colMap (fun k j => a (k, j)) (fun k => A k l) i := by
  rw [colMap_apply, Finset.sum_apply]
  simp only [Base.Negacyclic.rmul, ← nega_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  rfl

theorem barA_inr (A : Base.Negacyclic.Mat) (a : Fin 6 × Fin 256 → Base.Negacyclic.Fq) (p : Fin 6 × Fin 256) :
    ((barA A)ᵀ *ᵥ a) (Sum.inr p) = a p := by
  have h : ∀ i, barA A i (Sum.inr p) = if i = p then 1 else 0 := fun i => Matrix.one_apply
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ p, if_pos (Finset.mem_univ _)]

theorem term_eq' (f1 f2 : Base.Negacyclic.Fq → ℝ) (A : Base.Negacyclic.Mat) (a : Fin 6 × Fin 256 → Base.Negacyclic.Fq) :
    ∏ i, (Sum.elim (fun _ => f1) (fun _ => f2) i : Base.Negacyclic.Fq → ℝ) (((barA A)ᵀ *ᵥ a) i) =
      (∏ l : Fin 5, ∏ i, f1 (colMap (fun k j => a (k, j)) (fun k => A k l) i)) *
        ∏ k : Fin 6, ∏ j, f2 (a (k, j)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, barA_inl, barA_inr]

theorem sum_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    (G : (β → α → γ) → ℝ) :
    ∑ A : α → β → γ, G (fun l k => A k l) = ∑ B : β → α → γ, G B :=
  Fintype.sum_equiv (Equiv.piComm _) _ _ (fun _ => rfl)

theorem card_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] :
    Fintype.card (α → β → γ) = Fintype.card (β → α → γ) :=
  Fintype.card_congr (Equiv.piComm _)

theorem sum_curry {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    (G : (α → β → γ) → ℝ) :
    ∑ a : α × β → γ, G (fun k j => a (k, j)) = ∑ v : α → β → γ, G v :=
  Fintype.sum_equiv (Equiv.curry _ _ _) _ _ (fun _ => rfl)

theorem mem_filter_univ' {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (x : α) :
    x ∈ univ.filter P ↔ P x := by simp

open Classical in
noncomputable def WJ (J : Finset (Fin 256)) : Finset Base.Negacyclic.Rq := univ.filter (fun x : Base.Negacyclic.Rq => x ∈ IJ J)

open Classical in
theorem mem_WJ (J : Finset (Fin 256)) (x : Base.Negacyclic.Rq) : x ∈ WJ J ↔ x ∈ IJ J :=
  mem_filter_univ' (fun x : Base.Negacyclic.Rq => x ∈ IJ J) x
theorem card_WJ (J : Finset (Fin 256)) : #(WJ J) = Base.Negacyclic.Q ^ (256 - #J) := card_IJ J

theorem SJ_eq_avg (f : Base.Negacyclic.Fq → ℝ) (J : Finset (Fin 256)) :
    SJ f J = ∑ x ∈ WJ J, ∏ i, f (x i) := by
  unfold SJ subSum WJ
  simp only [Pi.zero_apply, add_zero]

attribute [irreducible] WJ

theorem hrange_WJ (v : Fin 6 → Base.Negacyclic.Rq) (h : Base.Negacyclic.Rq) : h ∈ WJ (Jof v) ↔ h ∈ Set.range (colMap v) :=
  (mem_WJ (Jof v) h).trans (range_colMap v h)

theorem hmem_WJ (v : Fin 6 → Base.Negacyclic.Rq) (k : Fin 6) : v k ∈ WJ (Jof v) :=
  (mem_WJ (Jof v) (v k)).2 (mem_IJ.2 fun _ hj => mem_Jof.1 hj k)
theorem zero_mem_WJ (J : Finset (Fin 256)) : (0 : Base.Negacyclic.Rq) ∈ WJ J := (mem_WJ J 0).2 (IJ J).zero_mem

theorem prod_zero_eq (f : Base.Negacyclic.Fq → ℝ) : ∏ i, f ((0 : Base.Negacyclic.Rq) i) = f 0 ^ 256 := by
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem lhs_eq (f1 f2 : Base.Negacyclic.Fq → ℝ) :
    (∑ A : Base.Negacyclic.Mat, (∑ a : Fin 6 × Fin 256 → Base.Negacyclic.Fq,
        ∏ i, (Sum.elim (fun _ => f1) (fun _ => f2) i : Base.Negacyclic.Fq → ℝ) (((barA A)ᵀ *ᵥ a) i) - 1)) =
      ∑ B : Fin 5 → Fin 6 → Base.Negacyclic.Rq,
        (∑ v : Fin 6 → Base.Negacyclic.Rq, (∏ l, ∏ i, f1 (colMap v (B l) i)) * ∏ k, ∏ i, f2 (v k i) - 1) := by
  refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_)
    (sum_swap (α := Fin 6) (β := Fin 5) (γ := Base.Negacyclic.Rq) (fun B =>
      ∑ v : Fin 6 → Base.Negacyclic.Rq, (∏ l, ∏ i, f1 (colMap v (B l) i)) * ∏ k, ∏ i, f2 (v k i) - 1))
  refine congrArg (· - (1 : ℝ)) ?_
  refine Eq.trans (Finset.sum_congr rfl fun a _ => term_eq' f1 f2 A a)
    (sum_curry (α := Fin 6) (β := Fin 256) (γ := Base.Negacyclic.Fq) (fun v =>
      (∏ l : Fin 5, ∏ i, f1 (colMap v (fun k => A k l) i)) * ∏ k, ∏ i, f2 (v k i)))

theorem avg_le (f1 f2 : Base.Negacyclic.Fq → ℝ) (h1 : ∀ t, 0 ≤ f1 t) (h2 : ∀ t, 0 ≤ f2 t) (h20 : 1 ≤ f2 0) :
    (∑ A : Base.Negacyclic.Mat, (∑ a : Fin 6 × Fin 256 → Base.Negacyclic.Fq,
        ∏ i, (Sum.elim (fun _ => f1) (fun _ => f2) i : Base.Negacyclic.Fq → ℝ) (((barA A)ᵀ *ᵥ a) i) - 1)) /
      (Fintype.card Base.Negacyclic.Mat : ℝ) ≤ avgBound f1 f2 := by
  have h20' : 1 ≤ ∏ i, f2 ((0 : Base.Negacyclic.Rq) i) := by rw [prod_zero_eq]; exact one_le_pow₀ h20
  have hg := avg_generic (R := Base.Negacyclic.Rq) (σ := Fin 256) WJ Jof colMap hrange_WJ hmem_WJ
    Jof_ne_univ zero_mem_WJ colMap_zero
    (fun x => ∏ i, f1 (x i)) (fun x => ∏ i, f2 (x i))
    (fun x => Finset.prod_nonneg fun i _ => h1 _) (fun x => Finset.prod_nonneg fun i _ => h2 _)
    h20'
  have hC : Fintype.card Base.Negacyclic.Mat = Fintype.card (Fin 5 → Fin 6 → Base.Negacyclic.Rq) := card_swap
  rw [lhs_eq, hC]
  refine hg.trans (le_of_eq ?_)
  unfold avgBound
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun J _ => ?_)
  · rw [prod_zero_eq, prod_zero_eq, ← pow_mul, ← pow_mul]
  · rw [SJ_eq_avg, SJ_eq_avg, card_WJ, Nat.cast_pow]

end Whiteout.Smoothing
