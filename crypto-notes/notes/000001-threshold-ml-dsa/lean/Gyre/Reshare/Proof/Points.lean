import Gyre.Reshare.Proof.Program
import Gyre.Engine.Proof.Points
/-! # Points of a committee, its padded corrupt set and sharings that agree on it -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
variable {p : Setup}

theorem Committee.Ok.inj {c : Committee p} (h : c.Ok) {J : Finset (Party p)} (hJ : J ⊆ c.members) : Set.InjOn c.point J :=
  h.2.2.2.2.1.mono (by exact_mod_cast hJ)
theorem Committee.Ok.ne_zero {c : Committee p} (h : c.Ok) {j : Party p} (hj : j ∈ c.members) : c.point j ≠ 0 := h.2.2.2.2.2 j hj
theorem Committee.eval_poly (c : Committee p) (P : Poly p) (j : Party p) : P.poly.eval (c.point j) = c.at P j := by
  simp [Engine.Poly.poly, Committee.at, eval_finsetSum, eval_monomial]
theorem Committee.natDegree_of_cut (c : Committee p) {P : Poly p} (h : c.cut P = P) : P.poly.natDegree ≤ c.f := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  by_cases hk : k.val ≤ c.f
  · exact (natDegree_monomial_le _).trans hk
  · have : P k = 0 := by rw [← h]; simp [Committee.cut, hk]
    simp [this]
theorem Committee.cut_cut {β : Type} [Zero β] (c : Committee p) (P : Fin (p.f + 1) → β) : c.cut (c.cut P) = c.cut P := by
  funext k; simp only [Committee.cut]; split <;> rfl
theorem Committee.cut_zero {β : Type} [Zero β] (c : Committee p) : c.cut (0 : Fin (p.f + 1) → β) = 0 := by
  funext k; simp [Committee.cut]
theorem Committee.natDegree_cut (c : Committee p) (P : Poly p) : (Engine.Poly.poly (c.cut P)).natDegree ≤ c.f :=
  c.natDegree_of_cut (c.cut_cut P)
theorem Committee.cut_trim_dealt (c : Committee p) (ω : Coins p) (r n : ℕ) (t) :
    c.cut (trim r (dealt ω c n) t) = trim r (dealt ω c n) t := by
  unfold trim; split
  · exact c.cut_zero
  · exact c.cut_cut _
theorem Committee.at_add (c : Committee p) (P P' : Poly p) (j : Party p) : c.at (P + P') j = c.at P j + c.at P' j := by
  simp [Committee.at, add_mul, sum_add_distrib]
theorem Committee.at_smul (c : Committee p) (a : Fq) (P : Poly p) (j : Party p) : c.at (a • P) j = a * c.at P j := by
  simp [Committee.at, mul_sum, mul_assoc]
theorem Committee.at_zero (c : Committee p) (j : Party p) : c.at 0 j = 0 := by simp [Committee.at]

theorem Committee.padded_spec {c : Committee p} (h : c.Ok) (hf : c.Fit) :
    p.C ∩ c.members ⊆ c.padded ∧ c.padded ⊆ c.members ∧ #c.padded = c.f := by
  have : ∃ C' : Finset (Party p), p.C ∩ c.members ⊆ C' ∧ C' ⊆ c.members ∧ #C' = c.f := by
    obtain ⟨h1, h2, h3, -⟩ := h
    obtain ⟨u, hu, hu', hc⟩ := exists_subsuperset_card_eq (inter_subset_right (s₁ := p.C) (s₂ := c.members)) hf (by omega)
    exact ⟨u, hu, hu', hc⟩
  exact epsilon_spec this

/-- The polynomial with value 1 at 0 and value 0 at the padded corrupt set. -/
def Committee.offPoly (c : Committee p) : Fq[X] := ∏ a ∈ c.padded, (1 - C (c.point a)⁻¹ * X)
def Committee.offCoef (c : Committee p) : Poly p := fun k => c.offPoly.coeff k
theorem Committee.offPoly_natDegree {c : Committee p} (h : c.Ok) (hf : c.Fit) : c.offPoly.natDegree ≤ c.f := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _a ∈ c.padded, 1 := sum_le_sum fun a _ => by compute_degree
    _ = c.f := by simp [(Committee.padded_spec h hf).2.2]
theorem Committee.offPoly_eval (c : Committee p) (x : Fq) : c.offPoly.eval x = ∏ a ∈ c.padded, (1 - x * (c.point a)⁻¹) := by
  unfold Committee.offPoly; rw [eval_prod]
  exact prod_congr rfl fun a _ => by rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_comm]
theorem Committee.offPoly_zero (c : Committee p) : c.offPoly.eval 0 = 1 := by simp [c.offPoly_eval]
theorem Committee.offPoly_padded {c : Committee p} (h : c.Ok) (hf : c.Fit) {a : Party p} (ha : a ∈ c.padded) :
    c.offPoly.eval (c.point a) = 0 := by
  rw [c.offPoly_eval]
  exact prod_eq_zero ha (by rw [mul_inv_cancel₀ (h.ne_zero ((Committee.padded_spec h hf).2.1 ha)), sub_self])
theorem Committee.offCoef_at {c : Committee p} (h : c.Ok) (hf : c.Fit) (j : Party p) :
    c.at c.offCoef j = c.offPoly.eval (c.point j) := by
  have := eval_eq_sum_range' (p := c.offPoly) (n := p.f + 1)
    (Nat.lt_succ_of_le ((Committee.offPoly_natDegree h hf).trans h.2.2.2.1)) (c.point j)
  rw [Finset.sum_range] at this
  exact this.symm
theorem Committee.offCoef_zero (c : Committee p) : c.offCoef 0 = 1 := by
  simp [Committee.offCoef, coeff_zero_eq_eval_zero, c.offPoly_zero]
theorem Committee.cut_offCoef {c : Committee p} (h : c.Ok) (hf : c.Fit) : c.cut c.offCoef = c.offCoef := by
  funext k; simp only [Committee.cut]; split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Committee.offPoly_natDegree h hf) (by omega))).symm

/-- Two polynomials of degree at most f that agree on the padded set differ by a multiple of one fixed polynomial. -/
theorem Committee.eval_of_padded {c : Committee p} (hc : c.Ok) (hf : c.Fit) {P P' : Fq[X]} (h : P.natDegree ≤ c.f)
    (h' : P'.natDegree ≤ c.f) (ha : ∀ a ∈ c.padded, P.eval (c.point a) = P'.eval (c.point a)) (j : Party p) :
    P.eval (c.point j) = P'.eval (c.point j) +
      (∏ a ∈ c.padded, (1 - c.point j * (c.point a)⁻¹)) * (P.eval 0 - P'.eval 0) := by
  obtain ⟨-, hsub, hcard⟩ := Committee.padded_spec hc hf
  let Q : Fq[X] := P - P' - C (P.eval 0 - P'.eval 0) * c.offPoly
  have hQ : Q = 0 := by
    have hdeg : Q.natDegree ≤ c.f := by
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le h h')) ?_)
      exact (natDegree_C_mul_le _ _).trans (Committee.offPoly_natDegree hc hf)
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q (insert 0 (c.padded.image c.point)) ?_ ?_
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp [Q, c.offPoly_zero]
      · obtain ⟨a, ha', rfl⟩ := mem_image.1 hx
        simp [Q, Committee.offPoly_padded hc hf ha', ha a ha']
    · rw [card_insert_of_notMem, card_image_of_injOn (hc.inj hsub), hcard]
      · omega
      · intro hx; obtain ⟨a, ha', h0⟩ := mem_image.1 hx; exact hc.ne_zero (hsub ha') h0
  have := congrArg (eval (c.point j)) hQ
  simp only [Q, eval_sub, eval_mul, eval_C, c.offPoly_eval, eval_zero] at this
  linear_combination this

/-- Lagrange interpolation at 0. -/
theorem Committee.sum_weight_eval {c : Committee p} (hc : c.Ok) {G : Finset (Party p)} (hG : G ⊆ c.members) {P : Fq[X]}
    (h : P.natDegree < #G) : ∑ a ∈ G, c.weight G a * P.eval (c.point a) = P.eval 0 := by
  have hinj := hc.inj hG
  have hP : P = Lagrange.interpolate G c.point fun a => P.eval (c.point a) :=
    Lagrange.eq_interpolate hinj (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h))
  conv_rhs => rw [hP]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun a ha => ?_
  rw [eval_mul, eval_C, mul_comm, Lagrange.basis, eval_prod, Committee.weight]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hne : c.point i - c.point a ≠ 0 :=
    sub_ne_zero.2 fun h => (ne_of_mem_erase hi) (hinj (mem_of_mem_erase hi) ha h)
  have hne' : c.point a - c.point i ≠ 0 := fun h => hne (by linear_combination -h)
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  field_simp
  ring

/-- Two polynomials of degree at most f that agree at f + 1 members are equal. -/
theorem Committee.poly_eq {c : Committee p} (hc : c.Ok) {J : Finset (Party p)} (hJ : J ⊆ c.members) (hn : c.f < #J)
    {P P' : Fq[X]} (h : P.natDegree ≤ c.f) (h' : P'.natDegree ≤ c.f) (ha : ∀ a ∈ J, P.eval (c.point a) = P'.eval (c.point a)) :
    P = P' := by
  refine eq_of_natDegree_lt_card_of_eval_eq' P P' (J.image c.point) ?_ ?_
  · intro x hx; obtain ⟨a, ha', rfl⟩ := mem_image.1 hx; exact ha a ha'
  · rw [card_image_of_injOn (hc.inj hJ)]; exact max_lt (by omega) (by omega)

/-- A Vandermonde system on distinct points has an additive solution. -/
theorem exists_solve (x : Party p → Fq) (A : Finset (Party p)) (hx : Set.InjOn x A) (d : ℕ) (hA : #A = d) :
    ∃ sol : (ℕ → Fq) →+ (Party p → Fq), ∀ e g, g < d → ∑ i ∈ A, x i ^ g * sol e i = e g := by
  let σ : A ≃ Fin d := A.equivFinOfCardEq hA
  let v : Fin d → Fq := fun i => x (σ.symm i).1
  have hv : Function.Injective v := fun i j h => σ.symm.injective (Subtype.ext (hx (σ.symm i).2 (σ.symm j).2 h))
  have hu : IsUnit (Matrix.vandermonde v).det := (Matrix.det_vandermonde_ne_zero_iff.2 hv).isUnit
  let a (e : ℕ → Fq) : Fin d → Fq := Matrix.vecMul (fun g : Fin d => e g) (Matrix.vandermonde v)⁻¹
  refine ⟨AddMonoidHom.mk' (fun e i => if h : i ∈ A then a e (σ ⟨i, h⟩) else 0) ?_, ?_⟩
  · intro e e'; funext i
    have : a (e + e') = a e + a e' := by
      simp only [a]; rw [← Matrix.add_vecMul]; rfl
    by_cases h : i ∈ A <;> simp [h, this]
  · intro e g hg
    have h1 : Matrix.vecMul (a e) (Matrix.vandermonde v) = fun g : Fin d => e g := by
      simp only [a, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    have h2 := congrFun h1 ⟨g, hg⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] at h2
    rw [← h2, ← Finset.sum_coe_sort A, ← σ.symm.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    simp [v, mul_comm]

end Gyre.Reshare
