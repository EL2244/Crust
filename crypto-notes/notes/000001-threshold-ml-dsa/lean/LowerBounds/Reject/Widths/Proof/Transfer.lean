import LowerBounds.Reject.Widths.Proof.Compare
/-! # Transfers between two widths, and the way to equal widths -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function Finset
open scoped ENNReal

theorem box_eq_Icc {n : ℕ} (x : Fin n → ℝ) : box x = Set.Icc (-x) x := by
  ext v; simp only [box, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩

theorem mass_univ {n : ℕ} (x : Fin n → ℝ) : mass x Set.univ = ∏ j, ENNReal.ofReal (2 * x j) := by
  rw [mass, cut_univ, box_eq_Icc, Real.volume_Icc_pi]
  congr 1; funext j; congr 1; simp; ring

theorem mass_le_univ {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) : mass x D ≤ mass x Set.univ :=
  measure_mono fun v hv => by simp only [cut, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hv ⊢; exact hv.1

theorem mass_ne_top {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) : mass x D ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [mass_univ]; exact ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top)
    (mass_le_univ x D)

/-- Two coordinates: the mass of a slab is the closed-form area. -/
theorem mass_two (x : Fin 2 → ℝ) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) {l : ℝ} (hl : 0 ≤ l) :
    mass x (Ioo (-l) l) = ENNReal.ofReal (pairArea (x 0) (x 1) l) := by
  have hx : mass x (Ioo (-l) l) = mass ((1 : Fin 2).insertNth (x 1) ((1 : Fin 2).removeNth x)) (Ioo (-l) l) := by
    rw [Fin.insertNth_self_removeNth]
  rw [hx, mass_insertNth _ _ _ measurableSet_Ioo]
  simp only [window_Ioo, Fin.sum_univ_one]
  set a := (1 : Fin 2).removeNth x 0 with ha
  have ha' : a = x 0 := rfl
  have hbox : box ((1 : Fin 2).removeNth x) = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Icc (-a) a := by
    ext v; simp [box, abs_le, Fin.forall_fin_one, a]
  have key : ∫⁻ v in MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Icc (-a) a, ENNReal.ofReal (wlen (x 1) l (v 0)) =
      ∫⁻ t in Icc (-a) a, ENNReal.ofReal (wlen (x 1) l t) :=
    (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun t => ENNReal.ofReal (wlen (x 1) l t)) _
  rw [hbox, key]
  have e : ∀ t, ENNReal.ofReal (wlen (x 1) l t) = ENNReal.ofReal (max (wlen (x 1) l t) 0) := fun t => by
    rcases le_total (wlen (x 1) l t) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  simp only [e]
  have hc : Continuous fun t => max (wlen (x 1) l t) 0 := by unfold wlen; fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc) (ae_of_all _ fun t => le_max_right _ _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [ha'.symm ▸ h0] : -a ≤ a),
    integral_wlen (ha'.symm ▸ h0) h1 hl, ha']

/-- The order between two coordinates, moved toward each other with the product kept. -/
theorem peaked_two (x x' : Fin 2 → ℝ) (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j) (hp : x' 0 * x' 1 = x 0 * x 1)
    (h1 : min (x 0) (x 1) ≤ x' 0) (h2 : x' 0 ≤ max (x 0) (x 1)) : Peaked x' x := by
  constructor
  · intro l
    rcases le_total 0 l with hl | hl
    · rw [mass_two x (hx 0).le (hx 1).le hl, mass_two x' (hx' 0).le (hx' 1).le hl]
      exact ENNReal.ofReal_le_ofReal (pairArea_le (hx 0) (hx 1) (hx' 0) (hx' 1) hp h1 h2 hl)
    · have : Ioo (-l) l = ∅ := Set.Ioo_eq_empty (by linarith)
      simp [this, mass, cut]
  · rw [mass_univ, mass_univ, Fin.prod_univ_two, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by linarith [hx 0]),
      ← ENNReal.ofReal_mul (by linarith [hx' 0])]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hp])

/-- A transfer: two coordinates `i ≠ k` move toward each other with their product kept, and the rest stay. -/
structure Transfer {T : ℕ} (x x' : Fin T → ℝ) (i k : Fin T) : Prop where
  ne : i ≠ k
  pos : ∀ j, 0 < x j
  pos' : ∀ j, 0 < x' j
  rest : ∀ j, j ≠ i → j ≠ k → x' j = x j
  prod : x' i * x' k = x i * x k
  lo_i : min (x i) (x k) ≤ x' i
  hi_i : x' i ≤ max (x i) (x k)
  lo_k : min (x i) (x k) ≤ x' k
  hi_k : x' k ≤ max (x i) (x k)

theorem peaked_transfer : ∀ (n : ℕ) (x x' : Fin (n + 2) → ℝ) (i k : Fin (n + 2)), Transfer x x' i k → Peaked x' x := by
  intro n
  induction n with
  | zero =>
    intro x x' i k h
    have hik : (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) := by
      have := h.ne; fin_cases i <;> fin_cases k <;> simp_all
    rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact peaked_two x x' h.pos h.pos' h.prod h.lo_i h.hi_i
    · refine peaked_two x x' h.pos h.pos' (by linarith [h.prod]) ?_ ?_
      · simpa [min_comm] using h.lo_k
      · simpa [max_comm] using h.hi_k
  | succ n ih =>
    intro x x' i k h
    obtain ⟨j, hji, hjk⟩ : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ k := by
      by_contra hc
      push Not at hc
      have hsub : (univ : Finset (Fin (n + 3))) ⊆ {i, k} := fun j _ => by
        by_cases hj : j = i
        · simp [hj]
        · simp [hc j hj]
      have := Finset.card_le_card hsub
      simp only [card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := i) (b := k)
      omega
    obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hji.symm
    obtain ⟨k0, hk0⟩ := Fin.exists_succAbove_eq hjk.symm
    have hxj : x' j = x j := h.rest j hji hjk
    have hr : Transfer (j.removeNth x) (j.removeNth x') i0 k0 := by
      refine ⟨fun e => h.ne (by rw [← hi0, ← hk0, e]), fun m => h.pos _, fun m => h.pos' _, fun m hm1 hm2 => ?_,
        ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Fin.removeNth, hi0, hk0]
      · exact h.rest _ (fun e => hm1 (Fin.succAbove_right_injective (e.trans hi0.symm)))
          (fun e => hm2 (Fin.succAbove_right_injective (e.trans hk0.symm)))
      · exact h.prod
      · exact h.lo_i
      · exact h.hi_i
      · exact h.lo_k
      · exact h.hi_k
    have := peaked_insertNth (ih _ _ i0 k0 hr) j (x j)
    rwa [Fin.insertNth_self_removeNth, ← hxj, Fin.insertNth_self_removeNth] at this

end LowerBounds.Reject.Widths
