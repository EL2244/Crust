import QuorumLock.Proof.Span.Reduced
import QuorumLock.Proof.Span.Codim
/-! # Common denominators and poles of rational functions -/
open Polynomial Finset
open scoped BigOperators

namespace QuorumLock.Poles

variable {F : Type} [Field F] [DecidableEq F]

noncomputable def phi (P Q : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) Q / algebraMap F[X] (RatFunc F) P

noncomputable def Lm {K : ℕ} (φ : Fin K → RatFunc F) (m : ℕ) : F[X] :=
  (univ.filter (fun i : Fin K => (i : ℕ) < m)).lcm fun i => (φ i).denom

noncomputable def pole {K : ℕ} (φ : Fin K → RatFunc F) (m : ℕ) : ℕ :=
  (univ.filter (fun i : Fin K => (i : ℕ) < m)).sup fun i => ((φ i).intDegree).toNat

noncomputable def dd {K : ℕ} (φ : Fin K → RatFunc F) (m : ℕ) : ℕ := (Lm φ m).natDegree + pole φ m

theorem Lm_zero {K : ℕ} (φ : Fin K → RatFunc F) : Lm φ 0 = 1 := by
  unfold Lm; simp

theorem pole_zero {K : ℕ} (φ : Fin K → RatFunc F) : pole φ 0 = 0 := by
  unfold pole; simp

theorem dd_zero {K : ℕ} (φ : Fin K → RatFunc F) : dd φ 0 = 0 := by
  unfold dd; rw [Lm_zero, pole_zero]; simp

theorem filt_mono {K m m' : ℕ} (h : m ≤ m') :
    univ.filter (fun i : Fin K => (i : ℕ) < m) ⊆ univ.filter (fun i : Fin K => (i : ℕ) < m') := by
  intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega

theorem Lm_dvd_Lm {K : ℕ} (φ : Fin K → RatFunc F) {m m' : ℕ} (h : m ≤ m') : Lm φ m ∣ Lm φ m' :=
  Finset.lcm_mono (filt_mono h)

theorem denom_dvd_Lm {K : ℕ} (φ : Fin K → RatFunc F) {m : ℕ} (i : Fin K) (hi : (i : ℕ) < m) :
    (φ i).denom ∣ Lm φ m :=
  Finset.dvd_lcm (by simp [hi])

theorem Lm_ne_zero {K : ℕ} (φ : Fin K → RatFunc F) (m : ℕ) : Lm φ m ≠ 0 := by
  unfold Lm
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨i, _, h⟩
  exact RatFunc.denom_ne_zero _ h

theorem Lm_dvd {K : ℕ} (φ : Fin K → RatFunc F) (m : ℕ) {P : F[X]} (h : ∀ i : Fin K, (i : ℕ) < m → (φ i).denom ∣ P) :
    Lm φ m ∣ P :=
  Finset.lcm_dvd fun i hi => h i (by simpa using hi)

theorem pole_mono {K : ℕ} (φ : Fin K → RatFunc F) {m m' : ℕ} (h : m ≤ m') : pole φ m ≤ pole φ m' :=
  Finset.sup_mono (filt_mono h)

theorem le_pole {K : ℕ} (φ : Fin K → RatFunc F) {m : ℕ} (i : Fin K) (hi : (i : ℕ) < m) :
    ((φ i).intDegree).toNat ≤ pole φ m :=
  Finset.le_sup (f := fun i => ((φ i).intDegree).toNat) (by simp [hi])

theorem natDegree_Lm_mono {K : ℕ} (φ : Fin K → RatFunc F) {m m' : ℕ} (h : m ≤ m') :
    (Lm φ m).natDegree ≤ (Lm φ m').natDegree :=
  natDegree_le_of_dvd (Lm_dvd_Lm φ h) (Lm_ne_zero φ m')

theorem dd_mono {K : ℕ} (φ : Fin K → RatFunc F) {m m' : ℕ} (h : m ≤ m') : dd φ m ≤ dd φ m' := by
  unfold dd; have := natDegree_Lm_mono φ h; have := pole_mono φ h; omega

theorem natDegree_step {K : ℕ} (φ : Fin K → RatFunc F) (m : ℕ) :
    (Lm φ (m + 1) / Lm φ m).natDegree ≤ dd φ (m + 1) - dd φ m := by
  obtain ⟨u, hu⟩ := Lm_dvd_Lm φ (Nat.le_add_right m 1)
  have hL := Lm_ne_zero φ m
  have hu0 : u ≠ 0 := by rintro rfl; exact Lm_ne_zero φ (m + 1) (by simp [hu])
  rw [hu, mul_div_cancel_left₀ _ hL]
  have e : (Lm φ (m + 1)).natDegree = (Lm φ m).natDegree + u.natDegree := by
    rw [hu, natDegree_mul hL hu0]
  have := pole_mono φ (Nat.le_add_right m 1)
  unfold dd; omega

theorem partialSum_profile {K : ℕ} (φ : Fin K → RatFunc F) (j : Fin K) :
    partialSum (fun i : Fin K => dd φ (i + 1) - dd φ i) j = dd φ (j + 1) := by
  unfold partialSum
  have key : ∀ m, m ≤ K → ∑ i : Fin K, (if (i : ℕ) < m then dd φ (i + 1) - dd φ i else 0) = dd φ m := by
    intro m
    induction m with
    | zero => intro _; simp [dd_zero]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have e : ∀ i : Fin K, (if (i : ℕ) < m + 1 then dd φ (i + 1) - dd φ i else 0) =
          (if (i : ℕ) < m then dd φ (i + 1) - dd φ i else 0) +
            (if (i : ℕ) = m then dd φ (m + 1) - dd φ m else 0) := by
        intro i
        by_cases h : (i : ℕ) < m
        · rw [if_pos (by omega), if_pos h, if_neg (by omega)]; simp
        · by_cases h' : (i : ℕ) = m
          · rw [if_pos (by omega), if_neg h, if_pos h', h']; simp
          · rw [if_neg (by omega), if_neg h, if_neg h']
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, h1]
      rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin K)]
      · simp only [if_true]; have := dd_mono φ (Nat.le_add_right m 1); omega
      · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
      · simp
  have := key (j + 1) (by omega)
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos (by rw [Fin.le_def] at h; omega)]
  · rw [if_neg h, if_neg (by rw [Fin.le_def] at h; omega)]

theorem totalSum_profile {K : ℕ} (φ : Fin K → RatFunc F) :
    totalSum (fun i : Fin K => dd φ (i + 1) - dd φ i) = dd φ K := by
  unfold totalSum
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp [dd_zero]
  · have := partialSum_profile φ ⟨K - 1, by omega⟩
    unfold partialSum at this
    simp only [Fin.le_def] at this
    rw [show K - 1 + 1 = K by omega] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    rw [if_pos (by omega)]

end QuorumLock.Poles
