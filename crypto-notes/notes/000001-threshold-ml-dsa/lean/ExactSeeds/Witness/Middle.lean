import ExactSeeds.Proof.MiddleLeaks
import ExactSeeds.Proof.MiddlePass
/-! # Witnesses and controls for the middle run -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Proof

/-- The event that the claim on the low part counts is not empty. In each cell, under the largest shift, some vector passes at
all places and overflows the design's slots. -/
theorem low_overflows (a : Tops) : ∃ w : Vec 6 Fq, tops w = a ∧ (∀ k, ¬ Refused (leakW w (fun _ => 196) k)) ∧
    design.low.Over (near (leakW w fun _ => 196)) := by
  have v (k) : Valid (a k) 1 := .inl (by omega)
  refine ⟨fun k => point (a k) 1, funext fun k => top_point (v k), fun k => ?_, design.low.full _ ?_⟩
  · rw [leakW, passW_iff _ (by norm_num), kappa_point (v k)]; omega
  · rw [eq_univ_of_forall (s := near _) fun k => by
      simp only [mem_near, leakW, leakAt, ne_eq, kindW_far, kappa_point (v k)]; omega, card_univ, Fintype.card_fin]
    decide
/-- The same for the kept part of the nonce. -/
theorem kept_overflows : ∃ y ∈ (nonce 3).support, (∀ i, ¬ Refused (leakY y (fun _ => 196) i)) ∧
    design.kept.Over (near (leakY y fun _ => 196)) := by
  refine ⟨fun _ => 523780, ?_, fun i => ?_, design.kept.full _ ?_⟩
  · rw [PMF.mem_support_iff, nonce_apply, if_pos fun _ => by omega]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by norm_num))
  · rw [leakY, passY_iff (by omega) (by omega) (by norm_num)]; omega
  · rw [eq_univ_of_forall (s := near _) fun i => by
      simp only [mem_near, leakY, leakAt, ne_eq]; rw [kindY_far (by omega) (by omega)]; omega, card_univ, Fintype.card_fin]
    decide
/-- The bound on the shift is needed. Under the shift `-197` no vector gives the greatest passing value `u = G - 197`. -/
theorem wide_shift (a : Tops) : #{w : Vec 6 Fq | tops w = a ∧ (∀ k, ¬ Refused (leakW w (fun _ => -197) k)) ∧
    ∀ k, kappa (w k) + -197 = G - 197} = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ h => ?_)
  have := h.2.2 ⟨0, by decide⟩
  have := kappa_range (w ⟨0, by decide⟩)
  simp only [G] at *
  omega
/-- The modulus is needed. If a live place showed `a + e` as an integer, its distribution would read the shift. -/
theorem integer_leak : (unif Fq).map (fun w => (kindW w, if kindW w = .live then distW w + 1 else 0)) ≠
    (unif Fq).map fun w => (kindW w, if kindW w = .live then distW w + 0 else 0) := by
  intro h
  have v : Valid 0 511 := .inl (by omega)
  have l : kindW (point 0 511) = .live := by rw [kindW_live, kappa_point v]; omega
  have d := distW_cases (point 0 511)
  rw [kappa_point v] at d
  have m : (Kind.live, (512 : ℤ)) ∈
      ((unif Fq).map fun w => (kindW w, if kindW w = .live then distW w + 1 else 0)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨point 0 511, PMF.mem_support_uniformOfFintype _, by
      rw [if_pos l, l]; exact congrArg _ (by omega)⟩
  rw [h] at m
  obtain ⟨w, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have d' := distW_cases w
  rw [if_pos e1] at e2
  rw [kindW_live] at e1
  omega
end ExactSeeds.Witness
