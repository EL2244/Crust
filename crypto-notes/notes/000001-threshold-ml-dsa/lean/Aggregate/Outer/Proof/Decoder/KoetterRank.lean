import Aggregate.Outer.Statement.Interpolation

open Polynomial Finset
open scoped Classical

namespace Aggregate.Iop.Koetter

variable {K : Type} [Field K] {D B M : ℕ}

noncomputable def term (D B : ℕ) (Q : K[X][X]) (j : ℕ) : ℕ := ((Q.coeff j).natDegree + D * j) * (B + 1) + j

theorem term_le {Q : K[X][X]} {j : ℕ} (h : Q.coeff j ≠ 0) : term D B Q j ≤ rank D B Q :=
  Finset.le_sup (f := term D B Q) (mem_support_iff.2 h)

theorem rank_le {Q : K[X][X]} {n : ℕ} (h : ∀ j, Q.coeff j ≠ 0 → term D B Q j ≤ n) : rank D B Q ≤ n :=
  Finset.sup_le fun j hj => h j (mem_support_iff.1 hj)

theorem exists_lead {Q : K[X][X]} (h : Q ≠ 0) : ∃ j, Q.coeff j ≠ 0 ∧ rank D B Q = term D B Q j := by
  obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.2 h) (term D B Q)
  exact ⟨j, mem_support_iff.1 hj, e⟩

theorem term_mod {Q : K[X][X]} {j : ℕ} (hj : j ≤ B) : term D B Q j % (B + 1) = j := by
  unfold term
  rw [Nat.mul_add_mod_of_lt (by omega)]

theorem term_mono {P Q : K[X][X]} {j : ℕ} (h : (P.coeff j).natDegree ≤ (Q.coeff j).natDegree) :
    term D B P j ≤ term D B Q j := by
  unfold term
  gcongr

theorem rank_add_le (P Q : K[X][X]) : rank D B (P + Q) ≤ max (rank D B P) (rank D B Q) := by
  refine rank_le fun j hj => ?_
  rw [coeff_add] at hj
  by_cases hp : P.coeff j = 0
  · have hq : Q.coeff j ≠ 0 := by simpa [hp] using hj
    exact le_max_of_le_right ((term_mono (by simp [hp])).trans (term_le hq))
  by_cases hq : Q.coeff j = 0
  · exact le_max_of_le_left ((term_mono (by simp [hq])).trans (term_le hp))
  rcases le_max_iff.1 (natDegree_add_le (P.coeff j) (Q.coeff j)) with h | h
  · exact le_max_of_le_left ((term_mono (by rwa [coeff_add])).trans (term_le hp))
  · exact le_max_of_le_right ((term_mono (by rwa [coeff_add])).trans (term_le hq))

theorem term_mul {p : K[X]} (hp : p ≠ 0) {Q : K[X][X]} {j : ℕ} (h : Q.coeff j ≠ 0) :
    term D B (C p * Q) j = term D B Q j + p.natDegree * (B + 1) := by
  unfold term
  rw [coeff_C_mul, natDegree_mul hp h]
  ring

theorem rank_mul {p : K[X]} (hp : p ≠ 0) {Q : K[X][X]} (hQ : Q ≠ 0) :
    rank D B (C p * Q) = rank D B Q + p.natDegree * (B + 1) := by
  apply le_antisymm
  · refine rank_le fun j hj => ?_
    have h : Q.coeff j ≠ 0 := by
      rw [coeff_C_mul] at hj
      exact right_ne_zero_of_mul hj
    rw [term_mul hp h]
    exact Nat.add_le_add_right (term_le h) _
  · obtain ⟨j, hj, e⟩ := exists_lead (D := D) (B := B) hQ
    rw [e, ← term_mul hp hj]
    exact term_le (by rw [coeff_C_mul]; exact mul_ne_zero hp hj)

theorem rank_neg (Q : K[X][X]) : rank D B (-Q) = rank D B Q := by
  unfold rank
  simp

theorem rank_sub_of_lt {P Q : K[X][X]} (h : rank D B Q < rank D B P) :
    rank D B (P - Q) = rank D B P ∧ P - Q ≠ 0 := by
  have h1 := rank_add_le (D := D) (B := B) P (-Q)
  have h2 := rank_add_le (D := D) (B := B) (P - Q) Q
  rw [rank_neg, ← sub_eq_add_neg] at h1
  rw [sub_add_cancel] at h2
  have e : rank D B (P - Q) = rank D B P := by
    rcases le_max_iff.1 h2 with h3 | h3
    · exact le_antisymm (h1.trans (max_le le_rfl h.le)) h3
    · omega
  refine ⟨e, fun h0 => ?_⟩
  rw [sub_eq_zero] at h0
  subst h0
  omega

theorem reduce {P Q : K[X][X]} (hP : P ≠ 0) (hQ : Q ≠ 0) (dP : P.natDegree ≤ B) (dQ : Q.natDegree ≤ B)
    (hm : rank D B P % (B + 1) = rank D B Q % (B + 1)) (hle : rank D B Q ≤ rank D B P) :
    ∃ (c : K) (e : ℕ), c ≠ 0 ∧ rank D B P = rank D B Q + e * (B + 1) ∧
      (P - C (C c * X ^ e) * Q = 0 ∨ rank D B (P - C (C c * X ^ e) * Q) < rank D B P) := by
  obtain ⟨j, hj, ej⟩ := exists_lead (D := D) (B := B) hP
  obtain ⟨i, hi, ei⟩ := exists_lead (D := D) (B := B) hQ
  have hjB : j ≤ B := (le_natDegree_of_ne_zero hj).trans dP
  have hiB : i ≤ B := (le_natDegree_of_ne_zero hi).trans dQ
  rw [ej, ei, term_mod hjB, term_mod hiB] at hm
  subst hm
  have hdeg : (Q.coeff j).natDegree ≤ (P.coeff j).natDegree := by
    rw [ej, ei] at hle
    unfold term at hle
    have := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right hle) (Nat.succ_pos B)
    omega
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hdeg
  set c := (P.coeff j).leadingCoeff / (Q.coeff j).leadingCoeff with hc
  have hlQ : (Q.coeff j).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hi
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hj) hlQ
  have hp : (C c * X ^ e : K[X]) ≠ 0 := mul_ne_zero (C_ne_zero.2 hc0) (pow_ne_zero _ X_ne_zero)
  have hpd : (C c * X ^ e : K[X]).natDegree = e := natDegree_C_mul_X_pow e c hc0
  have hrk : rank D B P = rank D B Q + e * (B + 1) := by
    rw [ej, ei]
    unfold term
    rw [he]
    ring
  refine ⟨c, e, hc0, hrk, ?_⟩
  set T := C (C c * X ^ e) * Q with hT
  have hrT : rank D B T = rank D B P := by rw [hT, rank_mul hp hQ, hpd, hrk]
  by_cases hR : P - T = 0
  · exact Or.inl hR
  right
  obtain ⟨l, hl, el⟩ := exists_lead (D := D) (B := B) hR
  have hle2 : rank D B (P - T) ≤ rank D B P := by
    have := rank_add_le (D := D) (B := B) P (-T)
    rwa [rank_neg, hrT, max_self, ← sub_eq_add_neg] at this
  refine lt_of_le_of_ne hle2 fun heq => ?_
  have dT : T.natDegree ≤ B := (natDegree_C_mul_le _ _).trans dQ
  have hlB : l ≤ B := (le_natDegree_of_ne_zero hl).trans ((natDegree_sub_le _ _).trans (max_le dP dT))
  have hlj : l = j := by
    have := congrArg (· % (B + 1)) heq
    simp only [el, ej, term_mod hlB, term_mod hjB] at this
    exact this
  subst hlj
  have hTl : T.coeff l = C c * X ^ e * Q.coeff l := by rw [hT, coeff_C_mul]
  have hlt : ((P - T).coeff l).degree < (P.coeff l).degree := by
    rw [coeff_sub]
    refine degree_sub_lt_left ?_ hj ?_
    · rw [hTl, degree_eq_natDegree hj, degree_eq_natDegree (mul_ne_zero hp hi), natDegree_mul hp hi, hpd, he, add_comm]
    · rw [hTl, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one, hc,
        div_mul_cancel₀ _ hlQ]
  have hlt2 := natDegree_lt_natDegree hl hlt
  rw [el, ej] at heq
  unfold term at heq
  have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos B) (Nat.add_right_cancel heq)
  omega

end Aggregate.Iop.Koetter
