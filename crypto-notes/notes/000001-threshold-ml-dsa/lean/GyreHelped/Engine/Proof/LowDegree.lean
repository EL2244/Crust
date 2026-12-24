import GyreHelped.Engine.Proof.PlanMap
/-! # Lists of a plan on polynomials of low degree

When the tapes of a batch are polynomials of degree below `k` (at least `κ`), every value that the plan on polynomials opens in a
list has degree below `k`: a list opens held values, which are linear in the tapes and in the public lanes. The proof reads this
from `Check.Natural` alone: the map to the coefficients from `k` on sends the plan to the plan on zero tapes and a zero public map,
which is the image of the plan over the zero module. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup}

/-- The coefficients of a polynomial from place `k` on. -/
def highCoeffs (k : ℕ) : Fq[X] →ₗ[Fq] (ℕ → Fq) := LinearMap.pi fun i => Polynomial.lcoeff Fq (k + i)

theorem highCoeffs_apply (k : ℕ) (P : Fq[X]) (i : ℕ) : highCoeffs k P i = P.coeff (k + i) := rfl

theorem highCoeffs_eq_zero_of {k : ℕ} {P : Fq[X]} (h : P.natDegree < k) : highCoeffs k P = 0 := by
  funext i
  rw [highCoeffs_apply]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem natDegree_lt_of_highCoeffs {k : ℕ} (hk : 0 < k) {P : Fq[X]} (h : highCoeffs k P = 0) : P.natDegree < k := by
  by_contra hd
  push_neg at hd
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have := congrFun h (P.natDegree - k)
  rw [highCoeffs_apply, show k + (P.natDegree - k) = P.natDegree by omega] at this
  exact hP (Polynomial.leadingCoeff_eq_zero.1 this)


theorem laneBasis_natDegree_le {κ : ℕ} (s : Fin κ) : (laneBasis s).natDegree ≤ κ - 1 := by
  unfold laneBasis
  have h1 : ∀ t ∈ (univ : Finset (Fin κ)).erase s, (C (lanePt s - lanePt t)⁻¹ * (X - C (lanePt t))).natDegree ≤ 1 :=
    fun t _ => (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  simp [Finset.card_erase_of_mem]

theorem lanePoly_apply {κ : ℕ} (v : Fin κ → Fq) : lanePoly κ v = ∑ s, v s • laneBasis s := by
  simp [lanePoly, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem lanePoly_natDegree_le {κ : ℕ} (v : Fin κ → Fq) : (lanePoly κ v).natDegree ≤ κ - 1 := by
  rw [lanePoly_apply]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ =>
    (Polynomial.natDegree_smul_le _ _).trans (laneBasis_natDegree_le s)

/-- **The lists of a signing batch on polynomials of low degree** open polynomials of low degree: if every place of both tapes has
degree below `k` (with `κ ≤ k`), so does every value of every list that the plan on polynomials reaches. -/
theorem signOn_list_low (hK : Check.Natural) (hC : Circuit.Natural) (t : TaskNo p) (A : Mat) (τP τP' : ℕ → Fq[X]) {k : ℕ}
    (hk : p.κ ≤ k) (hk0 : 0 < k) (h0 : ∀ i, (τP i).natDegree < k) (h1 : ∀ i, (τP' i).natDegree < k) (V : List (Input p.κ))
    {v : List (Fq[X] × ℕ)} {c : List Fq[X] → Plan p.κ Fq[X] (Fin t.val → Circuit.Out p.κ Fq[X])}
    (hv : (signOn (lanePoly p.κ) t A τP τP').run V = .list v c) : ∀ e ∈ v, e.1.natDegree < k := by
  have e1 := signOn_map hK hC (lanePoly p.κ) (highCoeffs k) t A τP τP'
  have z0 : highCoeffs k ∘ₗ lanePoly p.κ = 0 :=
    LinearMap.ext fun w => highCoeffs_eq_zero_of (lt_of_le_of_lt (lanePoly_natDegree_le w) (by omega))
  have z1 : highCoeffs k ∘ τP = 0 := funext fun i => highCoeffs_eq_zero_of (h0 i)
  have z2 : highCoeffs k ∘ τP' = 0 := funext fun i => highCoeffs_eq_zero_of (h1 i)
  rw [z0, z1, z2] at e1
  have e2 := signOn_map hK hC (0 : (Fin p.κ → Fq) →ₗ[Fq] PUnit) (0 : PUnit →ₗ[Fq] (ℕ → Fq)) t A 0 0
  have z3 : (0 : PUnit →ₗ[Fq] (ℕ → Fq)) ∘ₗ (0 : (Fin p.κ → Fq) →ₗ[Fq] PUnit) = 0 := LinearMap.comp_zero _
  have z4 : (0 : PUnit →ₗ[Fq] (ℕ → Fq)) ∘ (0 : ℕ → PUnit) = 0 := funext fun _ => rfl
  rw [z3, z4] at e2
  have e3 := congrArg (fun c => Plan.run c V) (e1.trans e2.symm)
  simp only [Plan.run_map, hv] at e3
  obtain ⟨v₀, k₀, -, hv₀, -⟩ := Plan.map_eq_list e3.symm
  intro e he
  have hm : (Prod.map (highCoeffs k) id e) ∈ v₀.map (Prod.map (0 : PUnit →ₗ[Fq] (ℕ → Fq)) id) := by
    rw [← hv₀]
    exact List.mem_map_of_mem he
  obtain ⟨u, -, hu⟩ := List.mem_map.1 hm
  have : highCoeffs k e.1 = 0 := by
    have := congrArg Prod.fst hu
    simp only [Prod.map_fst, LinearMap.zero_apply] at this
    exact this.symm
  exact natDegree_lt_of_highCoeffs hk0 this

/-- The same for batch 1 of key generation. -/
theorem keyOn_list_low (hK : Check.Natural) (hN : Key.Natural) (τP τP' : ℕ → Fq[X]) {k : ℕ} (hk0 : 0 < k)
    (h0 : ∀ i, (τP i).natDegree < k) (h1 : ∀ i, (τP' i).natDegree < k) (V : List (Input 1))
    {v : List (Fq[X] × ℕ)} {c : List Fq[X] → Plan 1 Fq[X] (Option (Key.Out1 Fq[X]))}
    (hv : (batch (Key.geo p.M p.h) (lanePoly 1) Key.tapeLen Key.showLen τP τP' (Key.circuit (lanePoly 1) τP)).run V =
      .list v c) : ∀ e ∈ v, e.1.natDegree < k := by
  have e1 := keyOn_map hK hN p.M p.h (lanePoly 1) (highCoeffs k) τP τP'
  have z0 : highCoeffs k ∘ₗ lanePoly 1 = 0 :=
    LinearMap.ext fun w => highCoeffs_eq_zero_of (lt_of_le_of_lt (lanePoly_natDegree_le w) (by omega))
  have z1 : highCoeffs k ∘ τP = 0 := funext fun i => highCoeffs_eq_zero_of (h0 i)
  have z2 : highCoeffs k ∘ τP' = 0 := funext fun i => highCoeffs_eq_zero_of (h1 i)
  rw [z0, z1, z2] at e1
  have e2 := keyOn_map hK hN p.M p.h (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) (0 : PUnit →ₗ[Fq] (ℕ → Fq)) 0 0
  have z3 : (0 : PUnit →ₗ[Fq] (ℕ → Fq)) ∘ₗ (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) = 0 := LinearMap.comp_zero _
  have z4 : (0 : PUnit →ₗ[Fq] (ℕ → Fq)) ∘ (0 : ℕ → PUnit) = 0 := funext fun _ => rfl
  rw [z3, z4] at e2
  have e3 := congrArg (fun c => Plan.run c V) (e1.trans e2.symm)
  simp only [Plan.run_map, hv] at e3
  obtain ⟨v₀, k₀, -, hv₀, -⟩ := Plan.map_eq_list e3.symm
  intro e he
  have hm : (Prod.map (highCoeffs k) id e) ∈ v₀.map (Prod.map (0 : PUnit →ₗ[Fq] (ℕ → Fq)) id) := by
    rw [← hv₀]
    exact List.mem_map_of_mem he
  obtain ⟨u, -, hu⟩ := List.mem_map.1 hm
  have : highCoeffs k e.1 = 0 := by
    have := congrArg Prod.fst hu
    simp only [Prod.map_fst, LinearMap.zero_apply] at this
    exact this.symm
  exact natDegree_lt_of_highCoeffs hk0 this
end GyreHelped.Engine
