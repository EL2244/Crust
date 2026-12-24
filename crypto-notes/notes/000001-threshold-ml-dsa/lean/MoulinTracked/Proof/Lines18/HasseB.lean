import MoulinTracked.Proof.Lines18.HasseA

open Polynomial Finset

set_option linter.unusedSectionVars false

namespace Hasse

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (a b : F)

noncomputable def cub : F[X] := X ^ 3 + C a * X + C b

noncomputable def num (e : ℤ) : F[X] :=
  cub a b * (1 + (e : F[X]) * cub a b ^ (Fintype.card F / 2)) ^ 2 - (X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

def mult (e : ℤ) (u : F) : ℕ := (1 + e * quadraticChar F (u ^ 3 + a * u + b)).toNat

noncomputable def den (e : ℤ) : F[X] := ∏ u, (X - C u) ^ mult a b e u

variable {a b}

lemma chi_cases (x : F) : quadraticChar F x = 0 ∨ quadraticChar F x = 1 ∨ quadraticChar F x = -1 :=
  quadraticChar_isQuadratic F x

lemma prod_lin : ∏ u : F, (X - C u) = X ^ Fintype.card F - X := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hm : (X ^ Fintype.card F - X : F[X]).Monic :=
    (monic_X_pow _).sub_of_left (by rw [degree_X, degree_X_pow]; exact_mod_cast h1)
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
    rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq F h1]; rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at this
  exact this

lemma den_mul {e : ℤ} (he : e = 1 ∨ e = -1) : den a b e * den a b (-e) = (X ^ Fintype.card F - X) ^ 2 := by
  rw [den, den, ← prod_mul_distrib, ← prod_lin, ← prod_pow]
  refine prod_congr rfl fun u _ => ?_
  rw [← pow_add]
  congr 1
  unfold mult
  rcases he with rfl | rfl <;> rcases chi_cases (u ^ 3 + a * u + b) with h | h | h <;> simp [h]

lemma den_monic (e : ℤ) : (den a b e).Monic := monic_prod_of_monic _ _ fun u _ => (monic_X_sub_C u).pow _

lemma den_deg {e : ℤ} (he : e = 1 ∨ e = -1) :
    ((den a b e).natDegree : ℤ) = Fintype.card F + e * ∑ u : F, quadraticChar F (u ^ 3 + a * u + b) := by
  rw [den, natDegree_prod_of_monic _ _ fun u _ => (monic_X_sub_C u).pow _, mul_sum, ← card_univ, card_eq_sum_ones]
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  unfold mult
  rcases he with rfl | rfl <;> rcases chi_cases (u ^ 3 + a * u + b) with h | h | h <;> simp [h]

lemma den_dvd (h2 : ringChar F ≠ 2) {e : ℤ} (he : e = 1 ∨ e = -1) : den a b (-e) ∣ num a b e := by
  refine dvd_sub ?_ (Dvd.dvd.mul_left (den_mul (a := a) (b := b) he ▸ dvd_mul_left _ _) _)
  refine prod_dvd_of_coprime (fun u _ v _ h => (pairwise_coprime_X_sub_C Function.injective_id h).pow) fun u _ => ?_
  have ev : (cub a b).eval u = u ^ 3 + a * u + b := by simp [cub]
  have eu := quadraticChar_eq_pow_of_char_ne_two' h2 (u ^ 3 + a * u + b)
  by_cases h0 : u ^ 3 + a * u + b = 0
  · rw [show mult a b (-e) u = 1 by simp [mult, h0], pow_one]
    exact (dvd_iff_isRoot.2 (ev.trans h0)).mul_right _
  · by_cases h1 : e * quadraticChar F (u ^ 3 + a * u + b) = -1
    · rw [show mult a b (-e) u = 2 by rw [mult, neg_mul, h1]; rfl]
      refine (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 ?_) 2).mul_left _
      have := congrArg (Int.cast : ℤ → F) h1
      push_cast at this
      simp only [IsRoot, eval_add, eval_one, eval_mul, eval_intCast, eval_pow, ev, ← eu, this]
      ring
    · have : mult a b (-e) u = 0 := by
        unfold mult
        rcases he with rfl | rfl <;> rcases quadraticChar_dichotomy h0 with h | h <;> simp_all
      rw [this, pow_zero]
      exact one_dvd _

lemma cub_pow (h2 : ringChar F ≠ 2) : cub a b * (cub a b ^ (Fintype.card F / 2)) ^ 2 =
    (X ^ Fintype.card F) ^ 3 + C a * X ^ Fintype.card F + C b := by
  have ho := FiniteField.odd_card_of_char_ne_two h2
  rw [← pow_mul, ← pow_succ', show Fintype.card F / 2 * 2 + 1 = Fintype.card F by omega, ← FiniteField.expand_card]
  simp [cub, expand_X]

lemma num_deg (h2 : ringChar F ≠ 2) (e : ℤ) (he : e = 1 ∨ e = -1) : (num a b e).natDegree = 2 * Fintype.card F + 1 := by
  have ho := FiniteField.odd_card_of_char_ne_two h2
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hc := cub_pow (a := a) (b := b) h2
  have he2 : (e : F[X]) ^ 2 = 1 := by rcases he with rfl | rfl <;> simp
  have d3 : (cub a b).natDegree ≤ 3 := by unfold cub; compute_degree
  have dy : (cub a b ^ (Fintype.card F / 2)).natDegree ≤ Fintype.card F / 2 * 3 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ d3)
  unfold num
  generalize cub a b ^ (Fintype.card F / 2) = y at *
  generalize Fintype.card F = q at *
  have e1 : cub a b * (1 + (e : F[X]) * y) ^ 2 - (X ^ q + X) * (X ^ q - X) ^ 2 =
      X ^ (2 * q + 1) + (cub a b + 2 * (e : F[X]) * (cub a b * y) + C a * X ^ q + C b + X ^ (q + 2) - X ^ 3) := by
    linear_combination hc + cub a b * y ^ 2 * he2
  have d1 : (2 * (e : F[X]) * (cub a b * y)).natDegree ≤ 2 * q := by
    refine natDegree_mul_le.trans ?_
    have : (2 * (e : F[X])).natDegree = 0 := by
      rw [show (2 * (e : F[X])) = ((2 * e : ℤ) : F[X]) by push_cast; rfl, natDegree_intCast]
    have := natDegree_mul_le (p := cub a b) (q := y)
    omega
  have d2 : (C a * X ^ q).natDegree ≤ q := natDegree_C_mul_X_pow_le a q
  rw [e1, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_X_pow]; omega)))
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (by omega) d1) (by omega)) (by simp)) (by rw [natDegree_X_pow]; omega)

theorem hasse (h2 : ringChar F ≠ 2) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (∑ u : F, quadraticChar F (u ^ 3 + a * u + b)) ^ 2 ≤ 4 * Fintype.card F + 1 := by
  have h2' : (2 : F) ≠ 0 := Ring.two_ne_zero h2
  obtain ⟨u1, e1⟩ := den_dvd (a := a) (b := b) h2 (Or.inl rfl)
  obtain ⟨u2, e2⟩ := den_dvd (a := a) (b := b) h2 (Or.inr rfl)
  have dm := den_mul (a := a) (b := b) (Or.inl rfl)
  have hc := cub_pow (a := a) (b := b) h2
  have n1 := num_deg (a := a) (b := b) h2 1 (Or.inl rfl)
  have g1 := den_deg (a := a) (b := b) (Or.inl rfl)
  have g2 := den_deg (a := a) (b := b) (Or.inr rfl)
  rw [neg_neg] at e2
  have m1 := (den_monic (a := a) (b := b) 1).ne_zero
  have m2 := (den_monic (a := a) (b := b) (-1)).ne_zero
  have s : Splits a b (X ^ Fintype.card F) 1 u1 (den a b 1) u2 (den a b (-1)) := by
    refine ⟨by rw [dm, qA, mul_one], ?_, mul_left_cancel₀ (mul_ne_zero m1 m2) ?_⟩
    · rw [mul_comm u1, mul_comm u2, ← e1, ← e2]
      simp only [qB, num, cub] at hc ⊢
      push_cast
      linear_combination (-2) * hc
    · rw [show den a b 1 * den a b (-1) * (u1 * u2) = den a b (-1) * u1 * (den a b 1 * u2) by ring, ← e1, ← e2, dm]
      simp only [qC, num, cub] at hc ⊢
      push_cast
      generalize (X ^ 3 + C a * X + C b) ^ (Fintype.card F / 2) = y at *
      generalize (X : F[X]) ^ Fintype.card F = z at *
      linear_combination (2 * (X ^ 3 + C a * X + C b) + 2 * (z + X) * (z - X) ^ 2 - (X ^ 3 + C a * X + C b) * y ^ 2 -
        (z ^ 3 + C a * z + C b)) * hc
  have h := heights h2' hd isCoprime_one_right (s.coprime h2' hd isCoprime_one_right) s.root
  have hu : u1 ≠ 0 := fun h0 => by rw [e1, h0, mul_zero, natDegree_zero] at n1; omega
  rw [e1, natDegree_mul m2 hu] at n1
  have n1' : ((den a b (-1)).natDegree : ℤ) + u1.natDegree = 2 * Fintype.card F + 1 := by exact_mod_cast n1
  have t1 : (ht u1 (den a b 1) : ℤ) = Fintype.card F + 1 + ∑ u : F, quadraticChar F (u ^ 3 + a * u + b) := by
    unfold ht; push_cast; rw [max_eq_left (by linarith)]; linarith
  have t0 : ht (X ^ Fintype.card F : F[X]) 1 = Fintype.card F := by simp [ht]
  rw [t0, t1] at h
  nlinarith

end Hasse
