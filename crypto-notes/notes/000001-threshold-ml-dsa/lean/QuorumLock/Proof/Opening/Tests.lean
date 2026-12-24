import QuorumLock.Statement.Opening
/-! # What a test keeps -/
open Polynomial
namespace QuorumLock.Opening
variable {F ι : Type} [Field F] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sum_weight_pow [DecidableEq ι] (J : Finset ι) (x : ι → F) (hx : Set.InjOn x J) (m : ℕ) (hm : m < J.card) :
    ∑ j ∈ J, weight J x j * x j ^ m = (0 : F) ^ m := by
  have hd : (X ^ m : F[X]).degree < J.card := by
    rw [degree_X_pow]; exact_mod_cast hm
  have e := Lagrange.eq_interpolate (s := J) (v := x) (f := (X ^ m : F[X])) hx hd
  have := congrArg (Polynomial.eval 0) e
  rw [Lagrange.interpolate_apply, eval_finsetSum] at this
  simp only [eval_pow, eval_X, eval_mul, eval_C] at this
  rw [this]; refine Finset.sum_congr rfl fun j _ => ?_; unfold weight; ring

theorem interp_true {T : ℕ} (hq : 0 < T) (J : Finset ι) (hJ : J.card = T) (x : ι → F) (hx : Set.InjOn x J)
    (c : Fin T → F[X]) : interp J x (fun j => row c (x j)) = c ⟨0, hq⟩ := by
  unfold interp row
  simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum C]
  rw [Finset.sum_eq_single ⟨0, hq⟩]
  · rw [sum_weight_pow J x hx 0 (by omega)]; simp
  · intro m _ hm
    rw [sum_weight_pow J x hx m (by omega), zero_pow (fun h => hm (Fin.ext h)), C_0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
theorem interp_deg [DecidableEq ι] (J : Finset ι) (x : ι → F) (rw : ι → F[X]) (f : ℕ) (h : ∀ j ∈ J, (rw j).natDegree ≤ f) :
    (interp J x rw).natDegree ≤ f := by
  unfold interp
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  exact (natDegree_C_mul_le _ _).trans (h j hj)

theorem wrong_not_kept (T f : ℕ) (x : ι → F) (hx : Function.Injective x) (pass : ι → F → Prop)
    [∀ i v, Decidable (pass i v)] (V Corrupt : Finset ι) (hB : Corrupt.card ≤ f) (Φ0 φ : F[X])
    (hφ : φ.natDegree ≤ f) (hΦ : Φ0.natDegree ≤ f) (hne : φ ≠ Φ0)
    (quorum : ∀ i ∈ V, i ∉ Corrupt → ∀ v, pass i v → v = Φ0.eval (x i)) (h2 : 2 * f < T) : ¬ Kept T x pass V φ := by
  unfold Kept; intro hk
  classical
  set P := V.filter (fun i => pass i (φ.eval (x i)))
  have sub : P ⊆ Corrupt ∪ (P \ Corrupt) := fun i hi => by by_cases b : i ∈ Corrupt <;> simp [b, hi]
  have hH : (P \ Corrupt).card ≤ f := by
    have hd : (φ - Φ0).natDegree ≤ f := (natDegree_sub_le _ _).trans (max_le hφ hΦ)
    have hz : φ - Φ0 ≠ 0 := sub_ne_zero.2 hne
    by_contra hc; push Not at hc
    apply hz
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((P \ Corrupt).image x) ?_ ?_
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      have hi := Finset.mem_sdiff.1 hi
      have hp := (Finset.mem_filter.1 hi.1)
      rw [eval_sub, quorum i hp.1 hi.2 _ hp.2, sub_self]
    · rw [Finset.card_image_of_injective _ hx]; omega
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem kept_eq (T f : ℕ) (x : ι → F) (hx : Function.Injective x) (pass : ι → F → Prop)
    [∀ i v, Decidable (pass i v)] (V Corrupt : Finset ι) (hB : Corrupt.card ≤ f) (Φ0 φ : F[X])
    (hφ : φ.natDegree ≤ f) (hΦ : Φ0.natDegree ≤ f)
    (quorum : ∀ i ∈ V, i ∉ Corrupt → ∀ v, pass i v → v = Φ0.eval (x i)) (h2 : 2 * f < T) (hk : Kept T x pass V φ) :
    φ = Φ0 := by
  by_contra hne; exact wrong_not_kept T f x hx pass V Corrupt hB Φ0 φ hφ hΦ hne quorum h2 hk

theorem true_kept {T : ℕ} (hq : 0 < T) (J V Corrupt : Finset ι) (hJ : J.card = T) (x : ι → F) (hx : Set.InjOn x J)
    (c : Fin T → F[X]) (pass : ι → F → Prop) [∀ i v, Decidable (pass i v)]
    (hpass : ∀ i ∈ V, i ∉ Corrupt → pass i ((c ⟨0, hq⟩).eval (x i))) (hV : T ≤ (V \ Corrupt).card) :
    interp J x (fun j => row c (x j)) = c ⟨0, hq⟩ ∧ Kept T x pass V (interp J x (fun j => row c (x j))) := by
  refine ⟨interp_true hq J hJ x hx c, ?_⟩
  rw [interp_true hq J hJ x hx c]
  refine hV.trans (Finset.card_le_card fun i hi => ?_)
  have hi := Finset.mem_sdiff.1 hi
  exact Finset.mem_filter.2 ⟨hi.1, hpass i hi.1 hi.2⟩

end QuorumLock.Opening
