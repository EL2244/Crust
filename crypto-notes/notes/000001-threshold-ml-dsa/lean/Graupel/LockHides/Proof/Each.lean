import Common.Tools.Mean
import Common.Dist
import Common.Laws
/-! # Independent draws: products, maps and parts of a list -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common
open scoped ENNReal
section
variable {ι : Type} [Fintype ι] {X : ι → Type}
/-- The sum of a product over all tables is the product of the sums over each place. -/
theorem tsum_prod_pi (f : ∀ i, X i → ℝ≥0∞) : ∑' ω : ∀ i, X i, ∏ i, f i (ω i) = ∏ i, ∑' a, f i a := by
  revert X
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {X : ι → Type} (f : ∀ i, X i → ℝ≥0∞),
    ∑' ω : ∀ i, X i, ∏ i, f i (ω i) = ∏ i, ∑' a, f i a) ?_ ?_ ?_ ι
  · intro α β _ e ih X f
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← (Equiv.piCongrLeft X e).tsum_eq, ← e.prod_comp fun i => ∑' a, f i a, ← ih fun a => f (e a)]
    refine tsum_congr fun ω => ?_
    rw [← e.prod_comp]
    simp
  · intro X f
    simp
  · intro α _ ih X f
    rw [← (Equiv.piOptionEquivProd (β := X)).symm.tsum_eq, ENNReal.tsum_prod', Fintype.prod_option,
      ← ih fun a => f (some a), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    rw [Fintype.prod_option]
    rfl
end
section
variable {α β γ : Type} {n : ℕ}
theorem each_cons (P : Fin (n + 1) → PMF α) :
    each (n + 1) P = (P 0).bind fun b => (each n fun i => P i.succ).map (Fin.cons (α := fun _ => α) b) := rfl
theorem each_bind : ∀ {n : ℕ} (P : Fin n → PMF α) (K : Fin n → α → PMF β),
    (each n fun i => (P i).bind (K i)) = (each n P).bind fun x => each n fun i => K i (x i)
  | 0, P, K => (PMF.pure_bind Fin.elim0 fun x : Fin 0 → α => each 0 fun i => K i (x i)).symm
  | n + 1, P, K => by
    simp only [each_cons, each_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)
theorem each_pmf_pure : ∀ {n : ℕ} (v : Fin n → α), (each n fun i => (PMF.pure (v i))) = PMF.pure v
  | 0, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, v => by rw [each_cons, PMF.pure_bind, each_pmf_pure, PMF.pure_map, ← Fin.tail_def, Fin.cons_self_tail]
theorem each_pmf_map (P : Fin n → PMF α) (f : Fin n → α → β) :
    (each n fun i => (P i).map (f i)) = (each n P).map fun x i => f i (x i) :=
  (each_bind P fun i a => PMF.pure (f i a)).trans (congrArg _ (funext fun _ => each_pmf_pure _))
theorem unif_each (n : ℕ) (β : Type) [Fintype β] [Nonempty β] : unif (Fin n → β) = each n fun _ => unif β := by
  ext v
  simp only [each_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
end
variable {α β γ : Type} {K n m : ℕ}
theorem ite_eq_prod (u v : Fin K → α) {_ : Decidable (u = v)} (c : ℝ≥0∞) : (if u = v then c else 0) = c * ∏ k, if u k = v k then 1 else 0 := by
  rw [prod_ite_zero, prod_const_one]
  simp only [mem_univ, forall_const, ← funext_iff]
  split_ifs <;> simp
/-- Part of a list of independent draws. -/
theorem each_restrict (p : PMF α) {e : Fin K → Fin n} (he : Injective e) :
    (each n fun _ => p).map (· ∘ e) = each K fun _ => p := by
  ext v
  let g (j : Fin n) (a : α) : ℝ≥0∞ := p a * ∏ k ∈ univ.filter (e · = j), if v k = a then 1 else 0
  have h1 : ∀ ω : Fin n → α, (if v = ω ∘ e then each n (fun _ => p) ω else 0) = ∏ j, g j (ω j) := fun ω => by
    rw [ite_eq_prod, each_apply, prod_mul_distrib, ← prod_fiberwise univ e]
    exact congrArg _ (prod_congr rfl fun j _ => prod_congr rfl fun k hk => by rw [comp_apply, (mem_filter.1 hk).2])
  have h2 : ∀ j, ∑' a, g j a = ∏ k ∈ univ.filter (e · = j), p (v k) := fun j => by
    by_cases h : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := h
      have : univ.filter (e · = e k) = {k} := by ext i; simp [he.eq_iff]
      simp only [g, this, prod_singleton]
      rw [tsum_eq_single (v k) fun a ha => by rw [if_neg (Ne.symm ha), mul_zero], if_pos rfl, mul_one]
    · have : univ.filter (e · = j) = ∅ := filter_eq_empty_iff.2 fun k _ hk => h ⟨k, hk⟩
      simp only [g, this, prod_empty, mul_one, PMF.tsum_coe]
  rw [PMF.map_apply]
  refine (tsum_congr fun ω => (ite_eq_prod _ _ _).trans ((ite_eq_prod _ _ _).symm.trans (h1 ω))).trans ?_
  rw [tsum_prod_pi g, prod_congr rfl fun j _ => h2 j, prod_fiberwise, each_apply]
end Graupel.Lock
