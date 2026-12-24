import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.TailB
/-!
Degrees and values of the polynomials of `TailB`, their sums over `Ω`, and the conditions on the shifts of the
specification.
-/
open Polynomial
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk.TailB
variable {F St X Con Grp : Type} [Field F] [DecidableEq F] [Fintype Con]
  [Fintype Grp] {m k l η nz ρ nb dq : ℕ} (T : TailB F St X Con Grp m k l η nz ρ nb dq)

theorem eval_interp (h : Function.Injective T.ω) (v : Fin k → F) (c : Fin k) :
    (T.interp v).eval (T.ω c) = v c :=
  Lagrange.eval_interpolate_at_node v h.injOn (Finset.mem_univ c)

theorem natDegree_interp (h : Function.Injective T.ω) (v : Fin k → F) :
    (T.interp v).natDegree ≤ k - 1 := by
  have := Lagrange.degree_interpolate_lt (s := Finset.univ) v h.injOn
  rw [Finset.card_univ, Fintype.card_fin] at this
  by_cases h0 : T.interp v = 0
  · simp [h0]
  · have := (natDegree_lt_iff_degree_lt h0).2 this
    omega

theorem natDegree_ofFn_le (n : ℕ) (v : Fin (n + 1) → F) : (ofFn (n + 1) v).natDegree ≤ n :=
  Nat.lt_succ_iff.1 (ofFn_natDegree_lt (by omega) v)

theorem eval_rowW (h : Function.Injective T.ω) (W : Fin m → Fin k → F) (r : Polys F m l)
    (i : Fin m) (c : Fin k) : (T.rowW W r i).eval (T.ω c) = W i c := by
  simp [rowW, T.eval_interp h, Lagrange.eval_nodal_at_node]

theorem natDegree_rowW (h : Function.Injective T.ω) (W : Fin m → Fin k → F) (r : Polys F m l)
    (i : Fin m) : (T.rowW W r i).natDegree ≤ k + l := by
  refine (natDegree_add_le _ _).trans (max_le ((T.natDegree_interp h _).trans (by omega)) ?_)
  refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_ofFn_le _ _))
  simp [Lagrange.natDegree_nodal]

theorem natDegree_rows (h : Function.Injective T.ω) (W : Fin m → Fin k → F)
    (c : Coins F m k l η ρ nb) (r : Row m ρ nb) : (T.rows W c r).natDegree ≤ k + l := by
  rcases r with (i | js) | j
  · exact T.natDegree_rowW h _ _ _
  · exact natDegree_ofFn_le _ _
  · exact (natDegree_sub_le _ _).trans (max_le (natDegree_ofFn_le _ _) (by rw [natDegree_C]; omega))

theorem natDegree_shifted (hs : ∀ s, T.shift s + (k + l) ≤ dq) {B : Fin nb → F[X]}
    (hB : ∀ s, (B s).natDegree ≤ k + l) : (T.shifted B).natDegree ≤ dq :=
  natDegree_sum_le_of_forall_le _ _ fun s _ => natDegree_mul_le.trans
    ((add_le_add (natDegree_X_pow_le _) (hB s)).trans (hs s))

theorem eval_shifted (B : Fin nb → F[X]) (y : F) :
    (T.shifted B).eval y = ∑ s, y ^ T.shift s * (B s).eval y := by
  simp [shifted, eval_finsetSum]

theorem eval_pairs (L : List (Fin m × Fin m)) (P : Fin m → F[X]) (y : F) :
    (L.map fun p => P p.1 * P p.2).sum.eval y
      = (L.map fun p => (P p.1).eval y * (P p.2).eval y).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem eval_body (st : St) (x : X) (β : Fin nz ⊕ Con → F) (P : Fin m → F[X]) (y : F) :
    (T.body st x β P).eval y = T.bodyAt st x β y fun i => (P i).eval y := by
  simp [body, bodyAt, eval_finsetSum, eval_pairs]

theorem natDegree_body (h : Function.Injective T.ω) (hl : k + l + (k - 1) ≤ dq)
    (hq : (∀ g, T.quad.pairs g = []) ∨ 2 * (k + l) + (k - 1) ≤ dq) (st : St) (x : X)
    (β : Fin nz ⊕ Con → F) {P : Fin m → F[X]} (hP : ∀ i, (P i).natDegree ≤ k + l) :
    (T.body st x β P).natDegree ≤ dq := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
    have := T.natDegree_interp h (T.formA st x β i)
    have := hP i
    omega
  · refine natDegree_sum_le_of_forall_le _ _ fun g _ => ?_
    rcases hq with hq | hq
    · simp [hq]
    refine natDegree_mul_le.trans ?_
    have h1 := T.natDegree_interp h (T.formD st β g)
    have h2 : ((T.quad.pairs g).map fun p => P p.1 * P p.2).sum.natDegree ≤ 2 * (k + l) := by
      induction T.quad.pairs g with
      | nil => simp
      | cons a L ih =>
        rw [List.map_cons, List.sum_cons]
        refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ih)
        have := hP a.1
        have := hP a.2
        omega
    omega

theorem sumΩ_add (p q : F[X]) : T.sumΩ (p + q) = T.sumΩ p + T.sumΩ q := by
  simp [sumΩ, Finset.sum_add_distrib]

/-- How far the table is from each batched constraint. -/
def resid (st : St) (x : X) (z : Fin nz → F) (W : Fin m → Fin k → F) : Fin nz ⊕ Con → F :=
  Sum.elim (fun r => T.front.proj st x W r - z r) fun n => T.quad.lhs st W n - T.quad.tgt st n

theorem resid_eq_zero (st : St) (x : X) (z : Fin nz → F) (W : Fin m → Fin k → F) :
    T.resid st x z W = 0 ↔ T.front.proj st x W = z ∧ T.quad.Holds st W := by
  simp [resid, funext_iff, Quad.Holds, sub_eq_zero]

/-- The sum of `body` over `Ω` is the batched target plus the batched residual. -/
theorem sumΩ_body (h : Function.Injective T.ω) (st : St) (x : X) (β : Fin nz ⊕ Con → F)
    (z : Fin nz → F) (P : Fin m → F[X]) :
    T.sumΩ (T.body st x β P) = T.formT st x β z +
      ∑ u, β u * T.resid st x z (fun i c => (P i).eval (T.ω c)) u := by
  simp only [sumΩ, eval_body, bodyAt, T.eval_interp h, formT, resid, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, formA, formD, Front.proj, Quad.lhs]
  set W : Fin m → Fin k → F := fun i c => (P i).eval (T.ω c)
  have e1 : ∑ c, ∑ i, (∑ r, β (.inl r) * T.front.A st x r i c) * (P i).eval (T.ω c)
      = ∑ r, β (.inl r) * ∑ i, ∑ c, T.front.A st x r i c * (P i).eval (T.ω c) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have e2 : ∑ c, ∑ i, (∑ r, β (.inr r) * T.quad.lin st r i c) * (P i).eval (T.ω c)
      = ∑ r, β (.inr r) * ∑ i, ∑ c, T.quad.lin st r i c * (P i).eval (T.ω c) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have e3 (G : Grp → Fin k → F) : ∑ c, ∑ g, (∑ r, β (.inr r) * T.quad.quad st r g c) * G g c
      = ∑ r, β (.inr r) * ∑ g, ∑ c, T.quad.quad st r g c * G g c := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [add_mul, Finset.sum_add_distrib, e1, e2, e3, mul_sub, mul_add,
    Finset.sum_sub_distrib]
  ring

/-- The honest mask sums to zero over `Ω`. -/
theorem sumΩ_mask (hk : (k : F) ≠ 0) (c : Coins F m k l η ρ nb) (j : Fin ρ) :
    T.sumΩ (T.rowA c j + T.shifted (rowB c j)) = 0 := by
  have : T.rowA c j + T.shifted (rowB c j) = (ofFn _ (c.A j) + T.shifted (rowB c j)) +
      C (-((k : F)⁻¹ * T.sumΩ (ofFn _ (c.A j) + T.shifted (rowB c j)))) := by
    rw [rowA, map_neg]; ring
  rw [this, sumΩ_add]
  generalize T.sumΩ (ofFn _ (c.A j) + T.shifted (rowB c j)) = s
  simp [sumΩ, hk]

/-! ### The parameters of the specification -/

/-- The shifts `min ((u + 1) k) D` for `u < ⌈D / k⌉`, with `D = dq - d > 0`, meet the three
conditions of `Wf`. -/
theorem spec_shifts {k d dq : ℕ} (hk : 0 < k) (hd : d < dq)
    (sh : Fin ((dq - d + k - 1) / k) → ℕ) (hsh : ∀ u, sh u = min ((u + 1) * k) (dq - d)) :
    (∀ s, sh s + d ≤ dq) ∧ (∀ s, sh s ≤ k ∨ ∃ s', sh s' < sh s ∧ sh s ≤ sh s' + k) ∧
      ∃ s, sh s + d = dq := by
  have h1 := Nat.div_mul_le_self (dq - d + k - 1) k
  have h2 := Nat.lt_div_mul_add (a := dq - d + k - 1) hk
  refine ⟨fun s => by rw [hsh]; omega, fun ⟨s, hs⟩ => ?_, ?_⟩
  · rcases s with _ | s
    · left; rw [hsh]; simp
    · right
      refine ⟨⟨s, by omega⟩, ?_⟩
      have : (s + 1 + 1) * k ≤ (dq - d + k - 1) / k * k := Nat.mul_le_mul_right _ hs
      simp only [hsh, add_mul, one_mul] at this ⊢
      omega
  · have h3 : 0 < (dq - d + k - 1) / k := Nat.div_pos (by omega) hk
    refine ⟨⟨(dq - d + k - 1) / k - 1, by omega⟩, ?_⟩
    simp only [hsh, Nat.sub_add_cancel h3]
    omega

end Sylvanite.Nizk.TailB
