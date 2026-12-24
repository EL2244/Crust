import Gyre.Keyed.Quantum.Proof.FollowTools
import Gyre.Engine.Proof.OnPoly
/-! # Follows: algebra of a dealing -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted.Alg
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives}

theorem listed_nodup (M : Members p) (j : Party p) : (((List.finRange p.N).rotate (j.val + 1)).filter fun l => (M l).isSome).Nodup :=
  (List.nodup_rotate.2 (List.nodup_finRange _)).filter _
theorem listed_length (M : Members p) (j : Party p) :
    (((List.finRange p.N).rotate (j.val + 1)).filter fun l => (M l).isSome).length = #{i | (M i).isSome} := by
  rw [← List.toFinset_card_of_nodup (listed_nodup M j)]; congr 1; ext l; simp
theorem through_eq (ok : p.Ok) {M : Members p} (hM : p.f + 1 ≤ #{i | (M i).isSome}) (j : Party p) {s : Party p → Fq} {c : Poly p}
    (h : ∀ l ∈ seeded M j, c.at l = s l) : through M j s = c := by
  haveI : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  have len : #(seeded M j).toFinset = p.f + 1 := by
    rw [seeded, List.toFinset_card_of_nodup ((listed_nodup M j).sublist (List.take_sublist ..)), List.length_take, listed_length, min_eq_left hM]
  have := Lagrange.eq_interpolate_of_eval_eq (s := (seeded M j).toFinset) (v := point) (r := s) (f := c.poly) (point_injective ok.1).injOn
    (Polynomial.degree_le_natDegree.trans_lt (by rw [len]; exact_mod_cast Nat.lt_succ_of_le c.natDegree_poly))
    fun l hl => (c.eval_poly l).trans (h l (List.mem_toFinset.1 hl))
  funext k
  refine (congrArg (Polynomial.coeff · k) this.symm).trans ?_
  simp [Poly.poly, Polynomial.coeff_monomial, Fin.val_inj]
theorem spread_inlay {r : ℕ} (hr : r ≤ p.rows) (hp : p.rows ≤ 2 ^ 24) (v : Rows p Fq) (w : Long) : spread r (inlay r v w) = trim r v := by
  funext t
  have := t.isLt
  simp only [spread, trim, nth, inlay]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp only; omega))
theorem getD_flat {a b : ℕ} (c : Fin a → Fin b → Fq) (i : Fin a) (k : Fin b) :
    ((List.ofFn c).flatMap List.ofFn).getD (i.val * b + k.val) 0 = c i k := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero => rw [List.getD_append _ _ _ _ (by simp)]; simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; omega), ← ih (fun i => c i.succ) i]
      congr 1; simp [Nat.succ_mul]; omega
theorem getD_flatMap {γ : Type} (l : List γ) {k : ℕ} (f : γ → Fin k → Fq) (rest : List Fq) {i : ℕ} (hi : i < l.length) (t : Fin k) :
    (l.flatMap (fun a => List.ofFn (f a)) ++ rest).getD (i * k + t) 0 = f l[i] t := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases i with
    | zero => rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by simp; nlinarith), List.length_ofFn, show (i + 1) * k + t - k = i * k + t by
        rw [Nat.succ_mul]; omega]
      exact ih (by simpa using hi)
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
    rw [Finset.card_image_of_injective _ (point_injective ok.1), List.toFinset_card_of_nodup (readers_nodup M i),
      readers_length M i h]
  have : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ roots (card ▸ hdeg)
  have := coeff k
  rw [‹P = 0›, Polynomial.coeff_zero] at this
  exact sub_eq_zero.1 this.symm
theorem coefficients_values (ok : p.Ok) {M : Members p} {i : Party p} (h : p.f + 1 ≤ #{l | (M l).isSome}) (σ) :
    coefficients M i (values M i σ) = σ :=
  values_inj ok h (epsilon_spec (p := fun σ' => values M i σ' = values M i σ) ⟨σ, rfl⟩)
theorem coeff_symm (ok : p.Ok) {M : Members p} {i : Party p} (h : p.f + 1 ≤ #{l | (M l).isSome}) (σ) :
    ((kinds p π).coeff M i).symm σ = values M i σ := by
  have b : Function.Bijective (values M i) := Finite.injective_iff_bijective.1 fun _ _ e => values_inj ok h e
  simp only [dif_pos b]; rfl
theorem coeff_eq (ok : p.Ok) {M : Members p} {i : Party p} (h : p.f + 1 ≤ #{l | (M l).isSome}) (v) :
    (kinds p π).coeff M i v = coefficients M i v := by
  rw [← coefficients_values ok h ((kinds p π).coeff M i v), ← coeff_symm (π := π) ok h, Equiv.symm_apply_apply]
end Gyre.Keyed.Typed.Lifted.Alg
