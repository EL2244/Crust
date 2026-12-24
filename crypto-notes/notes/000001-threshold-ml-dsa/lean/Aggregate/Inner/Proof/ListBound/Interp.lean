import Aggregate.Inner.Proof.ListBound.Defs

namespace Aggregate.Circuit.ListBound
open Polynomial

namespace Interp

noncomputable def shift {F : Type*} [Field F] (r : F) (U : F[X][X]) : F[X][X][X] →+* F[X][X][X] :=
  eval₂RingHom (C.comp (mapRingHom (compRingHom (X + C r)))) (X + C U)

theorem shift_monomial {F : Type*} [Field F] (r : F) (U : F[X][X]) (j : ℕ) (f : F[X][X]) :
    shift r U (monomial j f) = C (f.map (compRingHom (X + C r))) * (X + C U) ^ j := by
  simp [shift]

theorem coeff_shift_monomial {F : Type*} [Field F] (r : F) (U : F[X][X]) (j b : ℕ) (f : F[X][X]) :
    (shift r U (monomial j f)).coeff b
      = f.map (compRingHom (X + C r)) * (U ^ (j - b) * (j.choose b : F[X][X])) := by
  rw [shift_monomial, coeff_C_mul, coeff_X_add_C_pow]

theorem comp_evalEval {F : Type*} [Field F] (r z a : F) (U : F[X][X]) (hU : U.eval (C z) = C a)
    (p : F[X]) (Q : F[X][X][X]) :
    (evalEval (C z) p Q).comp (X + C r)
      = evalEval (C z) (p.comp (X + C r) - C a) (shift r U Q) := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [evalEval_add, add_comp, hf, hg, map_add, evalEval_add]
  | monomial j f =>
    rw [shift_monomial]
    have h1 : (f.map (compRingHom (X + C r))).eval (C z) = (f.eval (C z)).comp (X + C r) := by
      have h := eval_map_apply (p := f) (compRingHom (X + C r)) (C z)
      simpa [coe_compRingHom_apply] using h
    simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C, eval_add, eval_X, mul_comp,
      pow_comp, h1, hU, sub_add_cancel]

theorem X_pow_dvd_evalEval {F : Type*} [Field F] (z : F) (m : ℕ) (W : F[X][X][X]) (V : F[X])
    (hV : X ∣ V) (hW : ∀ b, ∀ h, ∀ a < m - b, ((W.coeff b).coeff h).coeff a = 0) :
    X ^ m ∣ evalEval (C z) V W := by
  unfold evalEval
  rw [eval_eq_sum_range (p := W), eval_finsetSum]
  refine Finset.dvd_sum fun b _ => ?_
  rw [eval_mul, eval_pow, eval_C]
  have h1 : X ^ (m - b) ∣ (W.coeff b).eval (C z) := by
    rw [eval_eq_sum_range]
    refine Finset.dvd_sum fun h _ => Dvd.dvd.mul_right ?_ _
    exact X_pow_dvd_iff.2 fun a ha => hW b h a ha
  have h2 : X ^ b ∣ V ^ b := pow_dvd_pow_of_dvd hV b
  have h3 : (X : F[X]) ^ m ∣ X ^ (m - b) * X ^ b := by
    rw [← pow_add]; exact pow_dvd_pow _ (by omega)
  exact h3.trans (mul_dvd_mul h1 h2)

noncomputable def mon {F : Type*} [Field F] (j i h : ℕ) (c : F) : F[X][X][X] :=
  monomial j (monomial h (monomial i c))

theorem coeff_shift_mon_smul {F : Type*} [Field F] (r : F) (U : F[X][X]) (j i h b h' a : ℕ) (c : F) :
    (((shift r U (mon j i h c)).coeff b).coeff h').coeff a
      = (((shift r U (mon j i h 1)).coeff b).coeff h').coeff a * c := by
  have e : mon j i h c = C (C (C c)) * mon j i h (1 : F) := by
    simp [mon, C_mul_monomial]
  have e2 : shift r U (C (C (C c))) = C (C (C c)) := by
    simp [shift, coe_compRingHom_apply]
  rw [e, map_mul, e2, coeff_C_mul, coeff_C_mul, coeff_C_mul, mul_comm]

theorem natDegree_coeff_shift_mon {F : Type*} [Field F] (r : F) (U : F[X][X]) (l H : ℕ)
    (hU : U.natDegree ≤ l) (j i h b : ℕ) (c : F) (hh : l * j + h ≤ H) :
    ((shift r U (mon j i h c)).coeff b).natDegree ≤ H - l * b := by
  unfold mon
  rw [coeff_shift_monomial]
  by_cases hbj : b ≤ j
  · have h1 : ((monomial h (monomial i c) : F[X][X]).map (compRingHom (X + C r))).natDegree ≤ h :=
      natDegree_map_le.trans (natDegree_monomial_le _)
    have h2 : (U ^ (j - b)).natDegree ≤ (j - b) * l :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hU)
    have h3 : ((j.choose b : ℕ) : F[X][X]).natDegree = 0 := natDegree_natCast _
    have h4 : (j - b) * l + l * b = l * j := by
      rw [mul_comm (j - b) l, ← Nat.mul_add, Nat.sub_add_cancel hbj]
    have h5 := natDegree_mul_le (p := U ^ (j - b)) (q := ((j.choose b : ℕ) : F[X][X]))
    refine natDegree_mul_le.trans ?_
    omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem natDegree_evalEval_mon {F : Type*} [Field F] (z : F) (p : F[X]) (D : ℕ)
    (hp : p.natDegree ≤ D) (j i h : ℕ) (c : F) :
    (evalEval (C z) p (mon j i h c)).natDegree ≤ i + D * j := by
  unfold mon
  simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C]
  have h1 : (monomial i c : F[X]).natDegree ≤ i := natDegree_monomial_le _
  have h2 : ((C z : F[X]) ^ h).natDegree = 0 := by rw [← C_pow, natDegree_C]
  have h3 : (p ^ j).natDegree ≤ D * j :=
    natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hp)
  have h4 := natDegree_mul_le (p := (monomial i c : F[X])) (q := (C z : F[X]) ^ h)
  refine natDegree_mul_le.trans ?_
  omega

theorem coeff_mon {F : Type*} [Field F] (j i h j' i' h' : ℕ) (c : F) :
    (((mon j i h c).coeff j').coeff h').coeff i' = if j = j' ∧ i = i' ∧ h = h' then c else 0 := by
  unfold mon
  simp only [coeff_monomial]
  by_cases h1 : j = j' <;> by_cases h2 : h = h' <;> by_cases h3 : i = i' <;>
    simp [h1, h2, h3, coeff_monomial]

theorem exists_kernel {F E I : Type*} [Field F] [Fintype E] [Fintype I]
    (hc : Fintype.card E < Fintype.card I) (Mat : E → I → F) :
    ∃ c : I → F, c ≠ 0 ∧ ∀ e, ∑ t, Mat e t * c t = 0 := by
  have h : LinearMap.ker (Matrix.mulVecLin (Matrix.of Mat)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨c, hc1, hc0⟩ := (Submodule.ne_bot_iff _).1 h
  refine ⟨c, hc0, fun e => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hc1) e
  simpa [Matrix.mulVec, dotProduct] using this

end Interp

open Aggregate.Circuit.ListBound.Interp in
theorem interp {F ι : Type*} [Field F] [Fintype ι] (ω : ι → F) (hω : Function.Injective ω)
    (D A l m B H M : ℕ) (hMA : M ≤ m * A) (hDB : D * B < M) (hlB : l * B ≤ H) (hmB : m ≤ B + 1)
    (hN : Fintype.card ι * ∑ b ∈ Finset.range m, (m - b) * (H + 1 - l * b)
        < ∑ j ∈ Finset.range (B + 1), (M - D * j) * (H + 1 - l * j))
    (u : ℕ → ι → F) :
    ∃ Q : F[X][X][X], Q ≠ 0 ∧ Q.natDegree ≤ B ∧ degZ Q ≤ H ∧
      ∀ (z : F) (p : F[X]) (S : Finset ι), A ≤ S.card → p.natDegree ≤ D →
        (∀ x ∈ S, p.eval (ω x) = (uZ u l x).eval z) → evalEval (C z) p Q = 0 := by
  classical
  let Is : Finset ((_ : ℕ) × (ℕ × ℕ)) :=
    (Finset.range (B + 1)).sigma fun j => Finset.range (M - D * j) ×ˢ Finset.range (H + 1 - l * j)
  let Es : Finset ((_ : ℕ) × (ℕ × ℕ)) :=
    (Finset.range m).sigma fun b => Finset.range (m - b) ×ˢ Finset.range (H + 1 - l * b)
  have hcard : Fintype.card (ι × Es) < Fintype.card Is := by
    simpa [Is, Es, Finset.card_sigma] using hN
  have hIs : ∀ t : Is, t.1.1 ≤ B ∧ t.1.2.1 + D * t.1.1 < M ∧ l * t.1.1 + t.1.2.2 ≤ H := by
    rintro ⟨⟨j, i, h⟩, ht⟩
    simp only [Is, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at ht
    dsimp only
    omega
  let U : ι → F[X][X] := fun x => (uZ u l x).map C
  have hUdeg : ∀ x, (U x).natDegree ≤ l := fun x => natDegree_map_le.trans (natDegree_uZ_le u l x)
  obtain ⟨c, hc0, hc⟩ := exists_kernel hcard
    (fun (e : ι × Es) (t : Is) =>
      (((shift (ω e.1) (U e.1) (mon t.1.1 t.1.2.1 t.1.2.2 (1 : F))).coeff e.2.1.1).coeff
        e.2.1.2.2).coeff e.2.1.2.1)
  let Q : F[X][X][X] := ∑ t : Is, mon t.1.1 t.1.2.1 t.1.2.2 (c t)
  have hcoeff : ∀ t₀ : Is, ((Q.coeff t₀.1.1).coeff t₀.1.2.2).coeff t₀.1.2.1 = c t₀ := by
    intro t₀
    simp only [Q, finsetSum_coeff, coeff_mon]
    rw [Finset.sum_eq_single t₀]
    · simp
    · rintro ⟨⟨j, i, h⟩, ht⟩ _ hne
      obtain ⟨⟨j₀, i₀, h₀⟩, ht₀⟩ := t₀
      rw [if_neg]
      rintro ⟨rfl, rfl, rfl⟩
      exact hne rfl
    · simp
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro hQ
    apply hc0
    funext t
    rw [← hcoeff t, hQ]
    simp
  · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
    exact (natDegree_monomial_le _).trans (hIs t).1
  · rw [degZ_le_iff]
    intro j
    simp only [Q, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
    unfold mon
    rw [coeff_monomial]
    split_ifs
    · have := (hIs t).2.2
      exact (natDegree_monomial_le _).trans (by omega)
    · simp
  · intro z p S hS hp hag
    have hdeg : (evalEval (C z) p Q).natDegree ≤ M - 1 := by
      simp only [Q, evalEval_finsetSum]
      refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
      have := (hIs t).2.1
      exact (natDegree_evalEval_mon z p D hp _ _ _ _).trans (by omega)
    have hvan : ∀ x b h, ∀ a < m - b, (((shift (ω x) (U x) Q).coeff b).coeff h).coeff a = 0 := by
      intro x b h a ha
      by_cases hh : h < H + 1 - l * b
      · have hmem : (⟨b, a, h⟩ : (_ : ℕ) × (ℕ × ℕ)) ∈ Es := by
          simp only [Es, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
          omega
        have h1 := hc (x, ⟨_, hmem⟩)
        simp only [Q, map_sum, finsetSum_coeff]
        rw [← h1]
        exact Finset.sum_congr rfl fun t _ => coeff_shift_mon_smul _ _ _ _ _ _ _ _ _
      · have hlb : l * b ≤ H := (Nat.mul_le_mul_left l (by omega : b ≤ B)).trans hlB
        have h1 : ((shift (ω x) (U x) Q).coeff b).natDegree ≤ H - l * b := by
          simp only [Q, map_sum, finsetSum_coeff]
          exact natDegree_sum_le_of_forall_le _ _ fun t _ =>
            natDegree_coeff_shift_mon _ _ l H (hUdeg x) _ _ _ _ _ (hIs t).2.2
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (by omega)), coeff_zero]
    have hdvd : ∀ x ∈ S, (X - C (ω x)) ^ m ∣ evalEval (C z) p Q := by
      intro x hx
      rw [X_sub_C_pow_dvd_iff,
        comp_evalEval (ω x) z ((uZ u l x).eval z) (U x) (eval_map_apply C z) p Q]
      refine X_pow_dvd_evalEval z m _ _ ?_ (hvan x)
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simp [eval_comp, hag x hx]
    have hprod : ∏ x ∈ S, (X - C (ω x)) ^ m ∣ evalEval (C z) p Q := by
      refine Finset.prod_dvd_of_coprime ?_ hdvd
      intro x _ y _ hxy
      exact (pairwise_coprime_X_sub_C hω hxy).pow
    refine eq_zero_of_dvd_of_natDegree_lt hprod ?_
    rw [natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C _).pow m]
    have h1 : ∑ x ∈ S, ((X - C (ω x)) ^ m : F[X]).natDegree = S.card * m := by
      simp [natDegree_pow]
    have h2 : m * A ≤ S.card * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hS
    omega

end Aggregate.Circuit.ListBound
