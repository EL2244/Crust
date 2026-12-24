import Aggregate.Inner.Proof.ListBound.Cor
import Aggregate.Inner.Proof.ListBound.List
import Aggregate.Inner.Proof.ListBound.Mca

namespace Aggregate.Circuit.ListBound
open Polynomial

section
variable {F ι W : Type*} [Field F] [Fintype ι] [Fintype W]

theorem mca_cor2 (ω : ι → F) (hω : Function.Injective ω) (D A l m : ℕ)
    (hD : 7 ≤ D) (hρ : 2 * D ≤ Fintype.card ι) (hl : 1 ≤ l) (hm : 3 ≤ m) (hAn : A ≤ Fintype.card ι)
    (hA : (1 + 1 / (2 * (m : ℝ))) * Real.sqrt (Fintype.card ι * D) ≤ A)
    (u : ℕ → ι → W → F) (Z : Finset F) (hZ : ∀ z ∈ Z, ExceptionalW ω D A l u z) :
    (Z.card : ℝ) < l * Fintype.card ι * (m + 1 / 2) ^ 3 / (D / Fintype.card ι)
        * (4 * (1 + Real.sqrt (D / Fintype.card ι)) / 3 + 0.11) ∧
    (Z.card : ℝ) < 8 * l * Fintype.card ι * (m + 1 / 2) ^ 3 / (3 * (D / Fintype.card ι)) := by
  obtain ⟨B, H, M, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    cor2_params (Fintype.card ι) D A l m hD hρ hl hm hAn hA
  have P : Params (Fintype.card ι) D A l m B H M :=
    ⟨by omega, h4, hAn, hl, by omega, h1, h2, h3, h5, h6, h7, by omega, h9⟩
  have h := mca_interleaved ω hω P u Z hZ
  have h' : (Z.card : ℝ) ≤ (mcaBound (Fintype.card ι) D A l B H : ℝ) := by exact_mod_cast h
  exact ⟨h'.trans_lt h10, (h'.trans_lt h10).trans h11⟩

theorem mca_cor2_nat (ω : ι → F) (hω : Function.Injective ω) (D A l m : ℕ)
    (hD : 7 ≤ D) (hρ : 2 * D ≤ Fintype.card ι) (hl : 1 ≤ l) (hm : 3 ≤ m) (hAn : A ≤ Fintype.card ι)
    (hA : (2 * m + 1) ^ 2 * (Fintype.card ι * D) ≤ (2 * m * A) ^ 2)
    (u : ℕ → ι → W → F) (Z : Finset F) (hZ : ∀ z ∈ Z, ExceptionalW ω D A l u z) :
    3 * D * Z.card < l * Fintype.card ι ^ 2 * (2 * m + 1) ^ 3 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hD' : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hA' : (1 + 1 / (2 * (m : ℝ))) * Real.sqrt (Fintype.card ι * D) ≤ A := by
    have h1 : ((2 * m + 1) ^ 2 * (Fintype.card ι * D) : ℝ) ≤ (2 * m * A) ^ 2 := by exact_mod_cast hA
    have h2 : (2 * m + 1) * Real.sqrt (Fintype.card ι * D) ≤ 2 * m * A := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rwa [mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : (1 + 1 / (2 * (m : ℝ))) = (2 * m + 1) / (2 * m) := by field_simp
    rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h := (mca_cor2 ω hω D A l m hD hρ hl hm hAn hA' u Z hZ).2
  rw [lt_div_iff₀ (by positivity)] at h
  have h4 : (3 * D * Z.card : ℝ) < l * Fintype.card ι ^ 2 * (2 * m + 1) ^ 3 := by
    have := mul_lt_mul_of_pos_right h hn'
    have e1 : (Z.card : ℝ) * (3 * (D / Fintype.card ι)) * Fintype.card ι = 3 * D * Z.card := by field_simp
    rw [e1] at this
    nlinarith
  exact_mod_cast h4

def InList (ω : ι → F) (D A : ℕ) (f : ι → W → F) (c : W → F[X]) : Prop :=
  (∀ w, (c w).natDegree ≤ D) ∧ ∃ S : Finset ι, A ≤ S.card ∧ ∀ x ∈ S, ∀ w, (c w).eval (ω x) = f x w

omit [Fintype ι] [Fintype W] in
theorem list_fold (ω : ι → F) (hω : Function.Injective ω) (D A : ℕ) (hDA : D < A)
    (f : ι → W × Bool → F) (r : F)
    (hr : ¬ ExceptionalW ω D A 1
      (fun j x w => if j = 0 then f x (w, false) else f x (w, true) - f x (w, false)) r)
    (c : W → F[X]) :
    InList ω D A (fun x w => f x (w, false) + r * (f x (w, true) - f x (w, false))) c ↔
      ∃ c' : W × Bool → F[X], InList ω D A f c' ∧
        c = fun w => c' (w, false) + C r * (c' (w, true) - c' (w, false)) := by
  classical
  have hdeg : ∀ a b : F[X], a.natDegree ≤ D → b.natDegree ≤ D → (a + C r * (b - a)).natDegree ≤ D :=
    fun a b ha hb => (natDegree_add_le _ _).trans
      (max_le ha ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hb ha))))
  constructor
  · rintro ⟨hc, S, hS, hag⟩
    have hin : InCodeW ω D S (fun x w => ∑ j ∈ Finset.range (1 + 1), r ^ j *
        (if j = 0 then f x (w, false) else f x (w, true) - f x (w, false))) := fun w =>
      ⟨c w, hc w, fun x hx => by simp [Finset.sum_range_succ, hag x hx w]⟩
    have hall : ∀ j ≤ 1, InCodeW ω D S (fun x w =>
        if j = 0 then f x (w, false) else f x (w, true) - f x (w, false)) := by
      by_contra hne
      exact hr ⟨S, hS, hin, hne⟩
    choose v0 hv0 he0 using hall 0 (by omega)
    choose v1 hv1 he1 using hall 1 le_rfl
    simp only [if_true, one_ne_zero, if_false] at he0 he1
    refine ⟨fun wb => if wb.2 then v0 wb.1 + v1 wb.1 else v0 wb.1, ⟨?_, S, hS, ?_⟩, ?_⟩
    · rintro ⟨w, b⟩
      cases b
      · simpa using hv0 w
      · simpa using (natDegree_add_le _ _).trans (max_le (hv0 w) (hv1 w))
    · rintro x hx ⟨w, b⟩
      cases b <;> simp [he0 w x hx, he1 w x hx]
    · funext w
      by_contra hne
      have := card_agree_le ω hω D _ _ (hc w) (hdeg _ _ (by simpa using hv0 w)
        (by simpa using (natDegree_add_le _ _).trans (max_le (hv0 w) (hv1 w)))) hne S (fun x hx => by
          simp [hag x hx w, he0 w x hx, he1 w x hx])
      omega
  · rintro ⟨c', ⟨hc, S, hS, hag⟩, rfl⟩
    exact ⟨fun w => hdeg _ _ (hc _) (hc _), S, hS, fun x hx w => by simp [hag x hx]⟩

omit [Fintype ι] in
theorem list_subfield {K : Type*} [Field K] [Algebra K F] (ω : ι → K) (hω : Function.Injective ω) (D : ℕ)
    (f : ι → K) (p : F[X]) (hp : p.natDegree ≤ D) (S : Finset ι) (hS : D < S.card)
    (hag : ∀ x ∈ S, p.eval (algebraMap K F (ω x)) = algebraMap K F (f x)) :
    ∃ p₀ : K[X], p₀.map (algebraMap K F) = p := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show D + 1 ≤ S.card from hS)
  refine ⟨Lagrange.interpolate T ω f, ?_⟩
  by_contra hne
  have hdeg : (Lagrange.interpolate T ω f).natDegree ≤ D := by
    have := Lagrange.degree_interpolate_lt (s := T) (v := ω) f hω.injOn
    rw [hT] at this
    exact natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ (by exact_mod_cast this))
  have := card_agree_le (fun x => algebraMap K F (ω x)) ((algebraMap K F).injective.comp hω) D _ _
    (natDegree_map_le.trans hdeg) hp hne T (fun x hx => by
      rw [hag x (hTS hx), eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
        Lagrange.eval_interpolate_at_node f hω.injOn hx])
  omega

end

end Aggregate.Circuit.ListBound
