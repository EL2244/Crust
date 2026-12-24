import Rime.Mldsa87.Masked.Proof.Box.Renyi
open Common.Hop Common.Hop.Moment
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Common
open scoped ENNReal
variable {α β γ : Type} {n : ℕ}

theorem each_succ (P : Fin (n + 1) → PMF α) :
    each (n + 1) P = (P 0).bind fun b => (each n fun i => P i.succ).map (Fin.cons (α := fun _ => α) b) := rfl
theorem each_bind : ∀ {n : ℕ} (P : Fin n → PMF α) (K : Fin n → α → PMF β),
    (each n fun i => (P i).bind (K i)) = (each n P).bind fun x => each n fun i => K i (x i)
  | 0, P, K => (PMF.pure_bind Fin.elim0 fun x : Fin 0 → α => each 0 fun i => K i (x i)).symm
  | n + 1, P, K => by
    simp only [each_succ, each_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)
theorem each_pmf_pure : ∀ {n : ℕ} (v : Fin n → α), (each n fun i => (PMF.pure (v i))) = PMF.pure v
  | 0, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, v => by rw [each_succ, PMF.pure_bind, each_pmf_pure, PMF.pure_map, ← Fin.tail_def, Fin.cons_self_tail]
theorem each_pmf_map (P : Fin n → PMF α) (f : Fin n → α → β) :
    (each n fun i => (P i).map (f i)) = (each n P).map fun x i => f i (x i) :=
  (each_bind P fun i a => PMF.pure (f i a)).trans (congrArg _ (funext fun _ => each_pmf_pure _))
theorem unif_each (n : ℕ) (β : Type) [Fintype β] [Nonempty β] : unif (Fin n → β) = each n fun _ => unif β := by
  ext v
  simp only [each_apply, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
theorem mem_support_each {P : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n P).support) (i : Fin n) : v i ∈ (P i).support :=
  fun z => h (by rw [each_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) z)
theorem split_at (P : PMF α) (f : α → β) (G : β → α → PMF γ) :
    (P.bind fun x => G (f x) x) = (P.map f).bind fun w => (given P (f · = w)).bind (G w) := by
  ext y
  have key (w : β) : P.map f w * ((given P (f · = w)).bind (G w)) y = ∑' x, if w = f x then P x * G w x y else 0 := by
    by_cases z : P.map f w = 0
    · rw [z, zero_mul]; symm
      rw [PMF.map_apply, ENNReal.tsum_eq_zero] at z
      refine ENNReal.tsum_eq_zero.2 fun x => ?_
      have := z x
      split_ifs at this ⊢ with e <;> simp [this]
    · have h : ∃ x ∈ {x | f x = w}, x ∈ P.support := by
        obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff ..).1 z; exact ⟨x, e, hx⟩
      have m : ∑' x, {x | f x = w}.indicator P x = P.map f w := by
        rw [PMF.map_apply]; exact tsum_congr fun x => by simp [Set.indicator, eq_comm]
      rw [given, dif_pos h, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [PMF.filter_apply, m, ← mul_assoc, mul_left_comm, ENNReal.mul_inv_cancel z (PMF.apply_ne_top _ _), mul_one]
      by_cases e : w = f x <;> simp [Set.indicator, e, eq_comm]
  rw [PMF.bind_apply, PMF.bind_apply, tsum_congr key, ENNReal.tsum_comm]
  exact tsum_congr fun x => (tsum_ite_eq (f x) fun w => P x * G w x y).symm
theorem moment_each_xp {a : ℝ} (ha : 1 < a) {P P' : Fin n → PMF α} {x : ℝ} (h : ∀ i, moment a (P i) (P' i) 1 ≤ xp x) :
    moment a (each n P) (each n P') 1 ≤ xp (n * x) :=
  (moment_each ha n P P').trans ((Finset.prod_le_pow_card _ _ _ fun i _ => h i).trans (by simp [xp_pow]))
theorem moment_bind_le {a : ℝ} (ha : 1 < a) {P P' : PMF α} {K K' : α → PMF β} {c d : ℝ≥0∞} (h : moment a P P' 1 ≤ c)
    (h' : ∀ x, moment a (K x) (K' x) 1 ≤ d) : moment a (P.bind K) (P'.bind K') 1 ≤ c * d :=
  (moment_bind ha ..).trans ((moment_mono _ _ _ h').trans ((moment_const ..).trans_le (mul_le_mul_left h _)))
theorem moment_one {a : ℝ} (ha : 1 < a) (P : PMF α) : moment a P P 1 ≤ 1 := by
  rw [moment_self ha]; exact (avg_const P 1).le
end Rime.Mldsa87.MaskedForm.Core
