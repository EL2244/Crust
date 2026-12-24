import Gyre.Keyed.Proof.TypedTail
import Gyre.Party.Proof.AlgebraPoly
import Gyre.Links.Proof.RedrawBits
/-! # Algebra for the move deal: polynomials through streams, the sums of a header, and rows -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem embed_eq (r : ℕ) (v : List Fq) : embed (p := p) r v = Gyre.Party.embed r v := by
  funext t; unfold embed Gyre.Party.embed; split_ifs <;> first | rfl | omega
theorem flat_eq (r : ℕ) (v : Rows p Fq) : flat r v = Gyre.Party.extract r v := rfl
/-- A row vector that is zero between its rows and its mask is given back by its list. -/
theorem embed_flat {r : ℕ} {v : Rows p Fq} (h : ∀ t : Fin (p.rows + 16), r ≤ t.val → t.val < p.rows → v t = 0) :
    embed r (flat r v) = v := by
  rw [embed_eq, flat_eq, Gyre.Party.embed_extract]
  funext t; unfold trim; split_ifs with q
  · exact (h t q.1 q.2).symm
  · rfl
theorem seeded_nodup (M : Members p) (j : Party p) : (seeded M j).Nodup :=
  ((List.take_sublist _ _).nodup ((List.nodup_rotate.2 (List.nodup_finRange p.N)).filter _))
theorem seeded_listed {M : Members p} {j l : Party p} (h : l ∈ seeded M j) : (M l).isSome := by
  have := (List.mem_filter.1 (List.mem_of_mem_take h)).2; simpa using this
theorem seeded_length (M : Members p) (j : Party p) (h : p.f + 1 ≤ #{i | (M i).isSome}) : (seeded M j).length = p.f + 1 := by
  unfold seeded
  rw [List.length_take, min_eq_left]
  have e : (((List.finRange p.N).rotate (j.val + 1)).filter fun l => (M l).isSome).length = #{i | (M i).isSome} := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_rotate.2 (List.nodup_finRange p.N)).filter _)]
    congr 1; ext l; simp
  omega
theorem readers_nodup (M : Members p) (j : Party p) : (readers M j).Nodup := ((List.nodup_finRange _).filter _).filter _
theorem readers_length (M : Members p) (j : Party p) (h : p.f + 1 ≤ #{i | (M i).isSome}) : (readers M j).length = p.f + 1 := by
  rw [← seeded_length M j h, readers]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (readers_nodup M j) (seeded_nodup M j)).2 fun l => ?_)
  simp only [readers, roll, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun q => q.2, fun q => ⟨seeded_listed q, q⟩⟩
theorem through_poly (M : Members p) (i : Party p) (s : Party p → Fq) :
    through M i s = fun k : Fin (p.f + 1) => (Lagrange.interpolate (seeded M i).toFinset point s).coeff k := by
  funext k; simp only [through, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor]
/-- The polynomial through the seeded members takes their values. -/
theorem through_at (ok : p.Ok) {M : Members p} {i l : Party p} (hl : l ∈ seeded M i) (s : Party p → Fq) : (through M i s).at l = s l := by
  have : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  let A := (seeded M i).toFinset
  have hA : #A ≤ p.f + 1 := (List.toFinset_card_le _).trans (List.length_take_le ..)
  have inj : Set.InjOn (point (p := p)) A := (Gyre.Links.Shape.point_inj ok).injOn
  have hP : (Lagrange.interpolate A point s).natDegree < p.f + 1 := by
    by_cases h0 : Lagrange.interpolate A point s = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 ((Lagrange.degree_interpolate_lt _ inj).trans_le (by exact_mod_cast hA))
  rw [through_poly, ← Lagrange.eval_interpolate_at_node s inj (List.mem_toFinset.2 hl), Polynomial.eval_eq_sum_range' hP, Poly.at,
    Fin.sum_univ_eq_sum_range fun k => (Lagrange.interpolate A point s).coeff k * point l ^ k]
theorem through_zero (M : Members p) (i : Party p) : through M i (fun _ => 0) = 0 := by
  funext k; simp [through]
theorem through_congr {M M' : Members p} (h : ∀ l, (M l).isSome = (M' l).isSome) (i) : through M i = through M' i := by
  funext s; simp only [through, seeded_congr h]
/-- The values of the sums at the readers fix their coefficients. -/
theorem values_inj (ok : p.Ok) {M : Members p} {i : Party p} (h : p.f + 1 ≤ #{l | (M l).isSome}) {σ σ' : Fin (p.f + 1) → Ext Fq}
    (e : values M i σ = values M i σ') : σ = σ' := by
  have : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  funext k c
  let P : Polynomial Fq := ∑ e : Fin (p.f + 1), Polynomial.C (σ e c - σ' e c) * Polynomial.X ^ e.val
  have coeff (m : Fin (p.f + 1)) : P.coeff m = σ m c - σ' m c := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m (fun e _ he => if_neg fun q => he (Fin.ext q.symm)) (by simp), if_pos rfl]
  have hdeg : P.natDegree < p.f + 1 := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_).trans_lt (Nat.lt_succ_self p.f)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans (Nat.lt_succ_iff.1 e.isLt))
  have roots : ∀ x ∈ (readers M i).toFinset.image point, P.eval x = 0 := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hl)
    have := congrFun (congrFun e ⟨m, by rw [← readers_length M i h]; exact hm⟩) c
    simp only [values, List.getD_eq_getElem _ _ hm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_mul,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]; simpa [mul_comm] using this
  have card : #((readers M i).toFinset.image point) = p.f + 1 := by
    rw [Finset.card_image_of_injective _ (Gyre.Links.Shape.point_inj ok), List.toFinset_card_of_nodup (readers_nodup M i),
      readers_length M i h]
  have : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ roots (card ▸ hdeg)
  have := coeff k
  rw [‹P = 0›, Polynomial.coeff_zero] at this
  exact sub_eq_zero.1 this.symm
theorem coefficients_values (ok : p.Ok) {M : Members p} {i : Party p} (h : p.f + 1 ≤ #{l | (M l).isSome}) (σ) :
    coefficients M i (values M i σ) = σ :=
  values_inj ok h (epsilon_spec (p := fun σ' => values M i σ' = values M i σ) ⟨σ, rfl⟩)
end Gyre.Keyed.Typed
