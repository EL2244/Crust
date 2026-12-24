import Ml87.Glaze.Common.Smoothing.Proof.Slots
-- A copy of a part of `Common.Smoothing.Proof.Average` at the constants of ML-DSA-87.
/-! # Averages over uniform matrices and columns of A -/
namespace Common.Smoothing
open Real Finset Matrix

section Generic

/-- The image of a uniform element under an additive map is uniform on the range. -/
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

end Generic

/-- The involution X ↦ X⁻¹ on coefficient vectors. -/
def cj (a : Rq) : Rq := fun i => if i = 0 then a 0 else -a (-i)

theorem cj_cj (a : Rq) : cj (cj a) = a := by
  funext i
  by_cases h : i = 0
  · simp [cj, h]
  · have h' : -i ≠ 0 := neg_ne_zero.2 h
    simp [cj, h, h']

theorem nega_transpose (a : Rq) : (nega a)ᵀ = nega (cj a) := by
  ext i j
  simp only [Matrix.transpose_apply, nega, cj]
  rcases lt_trichotomy i j with h | h | h
  · have h1 : i - j ≠ 0 := sub_ne_zero.2 h.ne
    rw [if_pos h.le, if_neg (not_le.2 h), if_neg h1, neg_neg, neg_sub]
  · subst h; simp
  · have h1 : i - j ≠ 0 := sub_ne_zero.2 h.ne'
    rw [if_neg (not_le.2 h), if_pos h.le, if_neg h1, neg_sub]

theorem cj_add (a b : Rq) : cj (a + b) = cj a + cj b := by
  funext i
  by_cases h : i = 0
  · simp [cj, h]
  · simp only [cj, if_neg h, Pi.add_apply]; ring

theorem cj_zero : cj 0 = 0 := by funext i; simp [cj]

/-- One column of A against v: the l-th component of Aᵀ v. -/
def colMap (v : Fin 8 → Rq) : (Fin 8 → Rq) →+ Rq where
  toFun col := ∑ k, rmul (cj (col k)) (v k)
  map_zero' := by simp [cj_zero, rmul_zero_left]
  map_add' a b := by
    simp only [Pi.add_apply, cj_add, rmul_add_left, Finset.sum_add_distrib]

theorem colMap_apply (v col : Fin 8 → Rq) : colMap v col = ∑ k, rmul (cj (col k)) (v k) := rfl

theorem slots_colMap (v col : Fin 8 → Rq) (j : Fin 256) :
    slots (colMap v col) j = ∑ k, slots (cj (col k)) j * slots (v k) j := by
  rw [colMap_apply, slots_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [slots_rmul]; rfl

/-- The slots where all eight components of v vanish. -/
def Jof (v : Fin 8 → Rq) : Finset (Fin 256) := univ.filter (fun j => ∀ k, slots (v k) j = 0)

theorem mem_Jof {v : Fin 8 → Rq} {j : Fin 256} : j ∈ Jof v ↔ ∀ k, slots (v k) j = 0 := by
  unfold Jof; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem range_colMap (v : Fin 8 → Rq) (x : Rq) : x ∈ IJ (Jof v) ↔ x ∈ Set.range (colMap v) := by
  constructor
  · intro hx
    have hch : ∀ j : Fin 256, ∃ y : Fin 8 → Fq, ∑ k, y k * slots (v k) j = slots x j := by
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
    have hc : ∀ k, ∃ c : Rq, slots c = fun j => y j k := fun k => slots_bijective.2 _
    choose c hc using hc
    refine ⟨fun k => cj (c k), slots_injective ?_⟩
    funext j
    rw [slots_colMap, ← hy j]
    exact Finset.sum_congr rfl fun k _ => by rw [cj_cj, hc k]
  · rintro ⟨col, rfl⟩
    refine mem_IJ.2 fun j hj => ?_
    rw [slots_colMap]
    exact Finset.sum_eq_zero fun k _ => by rw [mem_Jof.1 hj k, mul_zero]

theorem Jof_ne_univ (v : Fin 8 → Rq) (hv : v ≠ 0) : Jof v ≠ univ := by
  intro h
  apply hv
  funext k
  apply slots_injective
  funext j
  have : j ∈ Jof v := h ▸ Finset.mem_univ j
  rw [mem_Jof.1 this k, Pi.zero_apply, slots_zero, Pi.zero_apply]

theorem barA_inl (A : Mat) (a : Fin 8 × Fin 256 → Fq) (l : Fin 7) (i : Fin 256) :
    ((barA A)ᵀ *ᵥ a) (Sum.inl (l, i)) = colMap (fun k j => a (k, j)) (fun k => A k l) i := by
  rw [colMap_apply, Finset.sum_apply]
  simp only [rmul, ← nega_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  rfl

theorem barA_inr (A : Mat) (a : Fin 8 × Fin 256 → Fq) (p : Fin 8 × Fin 256) :
    ((barA A)ᵀ *ᵥ a) (Sum.inr p) = a p := by
  have h : ∀ i, barA A i (Sum.inr p) = if i = p then 1 else 0 := fun i => Matrix.one_apply
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ p, if_pos (Finset.mem_univ _)]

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
/-- I_J as a finite set. -/
noncomputable def WJ (J : Finset (Fin 256)) : Finset Rq := univ.filter (fun x : Rq => x ∈ IJ J)

open Classical in
theorem mem_WJ (J : Finset (Fin 256)) (x : Rq) : x ∈ WJ J ↔ x ∈ IJ J :=
  mem_filter_univ' (fun x : Rq => x ∈ IJ J) x

theorem card_WJ (J : Finset (Fin 256)) : #(WJ J) = q ^ (256 - #J) := card_IJ J

attribute [irreducible] WJ

theorem hrange_WJ (v : Fin 8 → Rq) (h : Rq) : h ∈ WJ (Jof v) ↔ h ∈ Set.range (colMap v) :=
  (mem_WJ (Jof v) h).trans (range_colMap v h)

theorem hmem_WJ (v : Fin 8 → Rq) (k : Fin 8) : v k ∈ WJ (Jof v) :=
  (mem_WJ (Jof v) (v k)).2 (mem_IJ.2 fun _ hj => mem_Jof.1 hj k)

end Common.Smoothing
