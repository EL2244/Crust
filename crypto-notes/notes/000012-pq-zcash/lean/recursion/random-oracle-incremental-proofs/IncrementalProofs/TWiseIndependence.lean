import IncrementalProofs.Shears
import IncrementalProofs.SyndromeExtension
/-! The family H is t-wise independent. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law
variable {K : Type} [Field K] [Fintype K]

theorem pr_fiber {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] [AddCommGroup G]
    (Φ : H →+ G) (hs : Function.Surjective Φ) (g : G) :
    (unif H).pr (fun η => Φ η = g) = 1 / Fintype.card G := by
  have e : ∀ g, (unif H).pr (fun η => Φ η = g) = (unif H).pr (fun η => Φ η = 0) := by
    intro g
    obtain ⟨η0, rfl⟩ := hs g
    rw [← (unif H).pr_equiv (unif H) (Equiv.addRight η0) (fun _ => rfl)]
    exact pr_congr _ fun η => by simp
  have h1 := (unif H).pr_part Φ (fun _ => True)
  simp only [and_true, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (unif H).pr (fun _ => True) = 1 := by simpa [pr] using (unif H).one
  have hpos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [e, eq_div_iff hpos.ne']; linarith

/-- h_P(x) = π(P(α x)), P uniform of degree < t, α injective, π additive and onto -/
theorem tw_poly {X G : Type} [Fintype G] [AddCommGroup G] (α : X → K) (hα : Function.Injective α)
    (π : K →+ G) (hπ : Function.Surjective π) (t : ℕ) :
    TW (unif (Fin t → K)) (fun P x => π (ev P (α x))) t := by
  intro s hs f
  let Φ : (Fin t → K) →+ (s → G) :=
    { toFun := fun P x => π (ev P (α x))
      map_zero' := by funext x; simp [ev]
      map_add' := fun P Q => by funext x; simp [ev, mul_add, Finset.sum_add_distrib] }
  have hΦ : Function.Surjective Φ := by
    intro g
    let r : X → K := fun x => if hx : x ∈ s then Function.surjInv hπ (g ⟨x, hx⟩) else 0
    let Q := Lagrange.interpolate s α r
    have hd : Q.degree < t := (Lagrange.degree_interpolate_lt r hα.injOn).trans_le (by exact_mod_cast hs)
    refine ⟨fun i => Q.coeff i, funext fun x => ?_⟩
    have ht : t ≠ 0 := by have := Finset.card_pos.2 ⟨x.1, x.2⟩; omega
    have hn : Q.natDegree < t := by
      by_cases h0 : Q = 0
      · rw [h0]; simp; omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 hd
    have e1 : ev (fun i : Fin t => Q.coeff i) (α x) = Q.eval (α x) := by
      rw [Polynomial.eval_eq_sum_range' hn, Finset.sum_range]; simp [ev, mul_comm]
    show π _ = _
    rw [e1, Lagrange.eval_interpolate_at_node r hα.injOn x.2]
    simp [r, Function.surjInv_eq]
  have := pr_fiber Φ hΦ (fun x => f x)
  simp only [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at this
  rw [← this]
  exact pr_congr _ fun P => ⟨fun e => funext fun x => e x x.2, fun e x hx => congrFun e ⟨x, hx⟩⟩

variable [Algebra (ZMod 2) K]
/-- x ↦ (Tr(g_i x))_i -/
noncomputable def trVec {v : ℕ} (g : Fin v → K) : K →+ (Fin v → ZMod 2) where
  toFun x i := Algebra.trace (ZMod 2) K (g i * x)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [mul_add]

theorem trVec_surj {v : ℕ} {g : Fin v → K} (hg : LinearIndependent (ZMod 2) g) :
    Function.Surjective (trVec g) := by
  intro b
  obtain ⟨φ, hφ⟩ := LinearMap.dualMap_surjective_of_injective
    (f := Fintype.linearCombination (ZMod 2) g) hg.fintypeLinearCombination_injective
    (Fintype.linearCombination (ZMod 2) b)
  obtain ⟨x, hx⟩ := ((Algebra.traceForm (ZMod 2) K).toDual
    (traceForm_nondegenerate (ZMod 2) K)).surjective φ
  refine ⟨x, funext fun i => ?_⟩
  have := LinearMap.congr_fun hφ (Pi.single i 1)
  simp only [LinearMap.dualMap_apply, Fintype.linearCombination_apply_single, one_smul] at this
  rw [← this, ← hx, LinearMap.BilinForm.toDual_def]
  simp [trVec, mul_comm]

/-- the family H, B^a → B^v -/
noncomputable def hfam {a v t : ℕ} (g : Fin a → K) (g' : Fin v → K) (P : Fin t → K)
    (w : Fin a → Bool) : Fin v → ZMod 2 := trVec g' (ev P (ang g w))

/-- h^ equals h on Boolean points -/
theorem hext_eq_hfam [CharP K 2] {a v t : ℕ} (g : Fin a → K) (g' : Fin v → K) (P : ℕ → K)
    (w : Fin a → Bool) (i : Fin v) :
    hext g (Module.finrank (ZMod 2) K) t (g' i) P (bv w)
      = algebraMap (ZMod 2) K (hfam g g' (fun n : Fin t => P n) w i) := by
  rw [hext_bv (by rw [Module.card_eq_pow_finrank (K := ZMod 2)]; simp)]
  show _ = algebraMap _ _ (Algebra.trace _ _ _)
  rw [FiniteField.algebraMap_trace_eq_sum_pow, trc, Finset.sum_range (n := t)]
  simp [ev, mul_comm]

#print axioms tw_poly
#print axioms hext_eq_hfam
end IncrementalProofs
