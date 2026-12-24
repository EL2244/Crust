import Common.Laws
import Common.Tools.Mean
/-! # Independent draws over any finite index type -/
noncomputable section
namespace Common.Subgaussian
open Classical Finset
open scoped ENNReal
variable {κ ι α β γ : Type} [Fintype κ] [Fintype ι] {B C : κ → Type}

theorem tsum_pi (F : ∀ k, B k → ℝ≥0∞) : ∑' y : ∀ k, B k, ∏ k, F k (y k) = ∏ k, ∑' b, F k b := by
  revert B
  refine Fintype.induction_empty_option (P := fun κ _ => ∀ {B : κ → Type} (F : ∀ k, B k → ℝ≥0∞),
    ∑' y : ∀ k, B k, ∏ k, F k (y k) = ∏ k, ∑' b, F k b) ?_ ?_ ?_ κ
  · intro α β _ e ih B F
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← e.prod_comp fun k => ∑' b, F k b, ← ih fun a => F (e a), ← (Equiv.piCongrLeft B e).tsum_eq]
    refine tsum_congr fun y => ?_
    rw [← e.prod_comp]
    simp [Equiv.piCongrLeft_apply_apply]
  · intro B F
    simp
  · intro α _ ih B F
    rw [← Equiv.piOptionEquivProd.symm.tsum_eq, ENNReal.tsum_prod', Fintype.prod_option, ← ih fun a => F (some a),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by simp [Fintype.prod_option]
/-- Independent draws, one for each index. -/
def pi (P : ∀ k, PMF (B k)) : PMF (∀ k, B k) := ⟨fun y => ∏ k, P k (y k), by
  have h := ENNReal.summable.hasSum (f := fun y : ∀ k, B k => ∏ k, P k (y k))
  rwa [tsum_pi fun k b => P k b, prod_eq_one fun k _ => (P k).tsum_coe] at h⟩
theorem pi_apply (P : ∀ k, PMF (B k)) (y : ∀ k, B k) : pi P y = ∏ k, P k (y k) := rfl
theorem pi_bind (P : ∀ k, PMF (B k)) (f : ∀ k, B k → PMF (C k)) :
    pi (fun k => (P k).bind (f k)) = (pi P).bind fun y => pi fun k => f k (y k) := by
  ext z
  simp only [pi_apply, PMF.bind_apply, ← prod_mul_distrib]
  exact (tsum_pi fun k b => P k b * f k b (z k)).symm
theorem pi_pure (y : ∀ k, B k) : pi (fun k => PMF.pure (y k)) = PMF.pure y := by
  ext z
  simp only [pi_apply, PMF.pure_apply, Fintype.prod_ite_zero, prod_const_one, funext_iff]
theorem pi_map (P : ∀ k, PMF (B k)) (f : ∀ k, B k → C k) :
    pi (fun k => (P k).map (f k)) = (pi P).map fun y k => f k (y k) := by
  simp only [← PMF.bind_pure_comp, Function.comp_def, pi_bind, pi_pure]
theorem map_equiv_apply (P : PMF α) (e : α ≃ β) (b : β) : P.map e b = P (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by simp [h])]
  simp
theorem pi_sigma {n : κ → Type} [∀ k, Fintype (n k)] [Fintype (Σ k, n k)] (P : ∀ k, n k → PMF β) :
    pi (fun k => pi (P k)) = (pi fun x : Σ k, n k => P x.1 x.2).map fun y k j => y ⟨k, j⟩ := by
  ext z
  refine .trans ?_ (map_equiv_apply _ (Equiv.piCurry fun k (_ : n k) => β) z).symm
  simp only [pi_apply]
  convert (Fintype.prod_sigma fun x : Σ k, n k => P x.1 x.2 (z x.1 x.2)).symm
  rfl
theorem pi_sum (P : κ ⊕ ι → PMF β) :
    pi P = (pi fun k => P (.inl k)).bind fun y => (pi fun i => P (.inr i)).map (Sum.elim y) := by
  ext z
  have h (y : κ → β) (y' : ι → β) : z = Sum.elim y y' ↔ y = z ∘ .inl ∧ y' = z ∘ .inr :=
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by rw [h.1, h.2, Sum.elim_comp_inl_inr]⟩
  rw [PMF.bind_apply, tsum_eq_single (z ∘ .inl) fun y hy => by simp [PMF.map_apply, h, hy], PMF.map_apply,
    tsum_eq_single (z ∘ .inr) fun y hy => by simp [h, hy]]
  simp [pi_apply, Fintype.prod_sum_type]
/-- The draw at `j` is independent of a value that does not read it. -/
theorem mean_pi_apart (P : κ → PMF β) (j : κ) (f : β → ℝ≥0∞) (g : (κ → β) → ℝ≥0∞)
    (hg : ∀ y b, g (Function.update y j b) = g y) :
    mean (pi P) (fun y => f (y j) * g y) = mean (P j) f * mean (pi P) g := by
  have key (f : β → ℝ≥0∞) : mean (pi P) (fun y => f (y j) * g y) = mean (P j) f *
      ∑' z : {k // k ≠ j} → β, (∏ k : {k // k ≠ j}, P k (z k)) *
        ⨆ b, g ((Equiv.funSplitAt j β).symm (b, z)) := by
    unfold mean
    rw [← (Equiv.funSplitAt j β).symm.tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    have h1 (b' : β) : g ((Equiv.funSplitAt j β).symm (b', z)) = g ((Equiv.funSplitAt j β).symm (b, z)) := by
      rw [← hg _ b]
      congr 1
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have : Nonempty β := ⟨b⟩
    have h2 : ∏ k : {k // k ≠ j}, P k ((Equiv.funSplitAt j β).symm (b, z) k) = ∏ k : {k // k ≠ j}, P k (z k) :=
      prod_congr rfl fun k _ => by simp [k.2]
    rw [pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j, h2]
    simp only [h1, iSup_const]
    simp [mul_assoc, mul_left_comm]
  have h := key fun _ => 1
  simp only [one_mul, mean_const] at h
  rw [key, h]
/-- A draw of `x` and then of `c` may be followed by a new draw of `x` from its distribution given `c`. -/
theorem mean_again (P : PMF α) (Q : α → PMF β) (back : β → PMF α) (h : ∀ c, ∃ K, ∀ x, P x * Q x c = K * back c x)
    (g : α → β → ℝ≥0∞) :
    mean P (fun x => mean (Q x) (g x)) = mean P fun x => mean (Q x) fun c => mean (back c) fun x' => g x' c := by
  choose K hK using h
  have key (g : α → β → ℝ≥0∞) : mean P (fun x => mean (Q x) (g x)) = ∑' c, K c * mean (back c) (g · c) := by
    simp only [mean, ← ENNReal.tsum_mul_left, ← mul_assoc, hK]
    exact ENNReal.tsum_comm
  rw [key, key]
  simp only [mean_const]

/-- On `Fin n` it is `each`. -/
theorem pi_eq_each {n : ℕ} (P : Fin n → PMF β) : pi P = each n P := PMF.ext fun y => (each_apply P y).symm
end Common.Subgaussian
