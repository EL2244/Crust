import Whiteout.Proof.Smoothing.Cosets
/-! # The dual sum -/

namespace Whiteout.Smoothing
open Real Finset Matrix MeasureTheory
set_option linter.unusedSectionVars false
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
theorem Qr_ne : (Base.Negacyclic.Q : ℝ) ≠ 0 := by norm_num [Base.Negacyclic.Q]

theorem val_div_add_inj {t t' : Base.Negacyclic.Fq} {k k' : ℤ} (h : (t.val : ℝ) / Base.Negacyclic.Q + k = (t'.val : ℝ) / Base.Negacyclic.Q + k') :
    t = t' ∧ k = k' := by
  have h1 : (t.val : ℝ) + Base.Negacyclic.Q * k = t'.val + Base.Negacyclic.Q * k' := by
    have := Qr_ne
    field_simp at h
    linarith
  have h2 : (t.val : ℤ) + Base.Negacyclic.Q * k = t'.val + Base.Negacyclic.Q * k' := by exact_mod_cast h1
  have h3 : t = t' := by
    have := congrArg (Int.cast : ℤ → Base.Negacyclic.Fq) h2
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] using this
  subst h3
  exact ⟨rfl, mul_left_cancel₀ lift_Q_pos.ne' (add_left_cancel h2)⟩

theorem tr_inr (B : Matrix κ ι Base.Negacyclic.Fq) (a : κ → Base.Negacyclic.Fq) (p : κ) :
    ((Matrix.fromCols B (1 : Matrix κ κ Base.Negacyclic.Fq))ᵀ *ᵥ a) (Sum.inr p) = a p := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem tr_inl (B : Matrix κ ι Base.Negacyclic.Fq) (a : κ → Base.Negacyclic.Fq) (l : ι) :
    ((Matrix.fromCols B (1 : Matrix κ κ Base.Negacyclic.Fq))ᵀ *ᵥ a) (Sum.inl l) = ∑ p, B p l * a p := by
  simp [Matrix.mulVec, dotProduct]

theorem dualVec_injective (B : Matrix κ ι Base.Negacyclic.Fq) :
    Function.Injective (dualVec (Matrix.fromCols B (1 : Matrix κ κ Base.Negacyclic.Fq))) := by
  intro p p' h
  have hi := fun i => val_div_add_inj (congrFun h i)
  refine Prod.ext (funext fun q => ?_) (funext fun i => (hi i).2)
  have := (hi (Sum.inr q)).1
  rwa [tr_inr, tr_inr] at this

theorem exists_rep {r : ℝ} {m : ℤ} {t : Base.Negacyclic.Fq} (h : (Base.Negacyclic.Q : ℝ) * r = m) (ht : (m : Base.Negacyclic.Fq) = t) :
    ∃ k : ℤ, r = (t.val : ℝ) / Base.Negacyclic.Q + k := by
  refine ⟨m / Base.Negacyclic.Q, ?_⟩
  have h1 : (Base.Negacyclic.Q : ℤ) * (m / Base.Negacyclic.Q) + (t.val : ℤ) = m := by
    rw [← ht, ZMod.val_intCast]; exact Int.mul_ediv_add_emod _ _
  have h2 : (Base.Negacyclic.Q : ℝ) * ((m / Base.Negacyclic.Q : ℤ) : ℝ) + (t.val : ℝ) = m := by exact_mod_cast h1
  apply mul_left_cancel₀ Qr_ne
  rw [h, mul_add, mul_div_cancel₀ _ Qr_ne, add_comm]
  exact h2.symm

theorem mem_dual_iff (B : Matrix κ ι Base.Negacyclic.Fq) (ξ : ι ⊕ κ → ℝ) :
    (∀ x : ι ⊕ κ → ℤ, Matrix.fromCols B (1 : Matrix κ κ Base.Negacyclic.Fq) *ᵥ red x = 0 →
      ∃ n : ℤ, ∑ i, ξ i * x i = n) ↔
      ∃ p, ξ = dualVec (Matrix.fromCols B (1 : Matrix κ κ Base.Negacyclic.Fq)) p := by
  constructor
  · intro h
    have hq : ∀ i, ∃ m : ℤ, (Base.Negacyclic.Q : ℝ) * ξ i = m := by
      intro i
      obtain ⟨n, hn⟩ := h (Pi.single i (Base.Negacyclic.Q : ℤ)) (by
        have : red (Pi.single i (Base.Negacyclic.Q : ℤ) : ι ⊕ κ → ℤ) = 0 := by
          funext j
          by_cases hj : j = i
          · subst hj
            rw [red, Pi.single_eq_same, Int.cast_natCast, ZMod.natCast_self]; rfl
          · rw [red, Pi.single_eq_of_ne hj, Int.cast_zero]; rfl
        rw [this, Matrix.mulVec_zero])
      refine ⟨n, ?_⟩
      rw [← hn, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Int.cast_natCast, mul_comm]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, Int.cast_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    choose m hm using hq
    let a : κ → Base.Negacyclic.Fq := fun p => (m (Sum.inr p) : Base.Negacyclic.Fq)
    have hk : ∀ i, ∃ k : ℤ,
        ξ i = ((((Matrix.fromCols B (1 : Matrix κ κ Base.Negacyclic.Fq))ᵀ *ᵥ a) i).val : ℝ) / Base.Negacyclic.Q + k := by
      rintro (l | p)
      · obtain ⟨n, hn⟩ := h (Sum.elim (Pi.single l 1) fun p => -((B p l).val : ℤ)) (by
          rw [Matrix.fromCols_mulVec, Matrix.one_mulVec]
          have : (red (Sum.elim (Pi.single l 1) fun p => -((B p l).val : ℤ)) ∘ Sum.inl) =
              (Pi.single l 1 : ι → Base.Negacyclic.Fq) := by
            funext j
            by_cases hj : j = l
            · subst hj; simp [red]
            · simp [red, Pi.single_eq_of_ne hj]
          rw [this]
          funext p
          simp [red])
        refine exists_rep (hm _) ?_
        rw [tr_inl]
        have h1 : ξ (Sum.inl l) - ∑ p, ξ (Sum.inr p) * ((B p l).val : ℝ) = n := by
          rw [← hn, Fintype.sum_sum_type, Finset.sum_eq_single l]
          · simp [sub_eq_add_neg]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi; exact absurd (Finset.mem_univ l) hi
        have h2 : (m (Sum.inl l) : ℝ) = ∑ p, ((B p l).val : ℝ) * m (Sum.inr p) + Base.Negacyclic.Q * n := by
          rw [← hm, ← h1, mul_sub, Finset.mul_sum]
          have : ∀ p, (Base.Negacyclic.Q : ℝ) * (ξ (Sum.inr p) * ((B p l).val : ℝ)) =
              ((B p l).val : ℝ) * m (Sum.inr p) := fun p => by rw [← hm]; ring
          simp only [this]; ring
        have h3 : m (Sum.inl l) = ∑ p, ((B p l).val : ℤ) * m (Sum.inr p) + Base.Negacyclic.Q * n := by
          exact_mod_cast h2
        rw [h3]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
          add_zero, Int.cast_sum, ZMod.natCast_zmod_val, a]
      · exact exists_rep (hm _) (tr_inr B a p).symm
    choose k hk using hk
    exact ⟨(a, k), funext hk⟩
  · rintro ⟨⟨a, k⟩, rfl⟩ x hx
    set M := Matrix.fromCols B (1 : Matrix κ κ Base.Negacyclic.Fq)
    have h0 : ((∑ i, (((Mᵀ *ᵥ a) i).val : ℤ) * x i : ℤ) : Base.Negacyclic.Fq) = 0 := by
      have : a ⬝ᵥ (M *ᵥ red x) = 0 := by rw [hx, dotProduct_zero]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact this
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
    refine ⟨c + ∑ i, k i * x i, ?_⟩
    have hc' : ∑ i, (((Mᵀ *ᵥ a) i).val : ℝ) * x i = Base.Negacyclic.Q * c := by exact_mod_cast hc
    have e : ∀ i, dualVec M (a, k) i * x i =
        (((Mᵀ *ᵥ a) i).val : ℝ) * x i / Base.Negacyclic.Q + (k i : ℝ) * x i := fun i => by
      unfold dualVec; ring
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hc', mul_div_cancel_left₀ _ Qr_ne]
    push_cast; rfl

end Whiteout.Smoothing
