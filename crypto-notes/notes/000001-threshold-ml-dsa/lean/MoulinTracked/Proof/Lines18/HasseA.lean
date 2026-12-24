import Mathlib

open Polynomial

namespace Hasse

variable {F : Type} [Field F] (a b : F)

noncomputable def qA (u w : F[X]) : F[X] := (u - X * w) ^ 2
noncomputable def qB (u w : F[X]) : F[X] := 2 * (u * X + C a * w) * (u + X * w) + 4 * C b * w ^ 2
noncomputable def qC (u w : F[X]) : F[X] := (u * X - C a * w) ^ 2 - 4 * C b * (u + X * w) * w

def Root (u w u' w' : F[X]) : Prop := qA u w * u' ^ 2 - qB a b u w * u' * w' + qC a b u w * w' ^ 2 = 0

structure Splits (u w u' w' u'' w'' : F[X]) : Prop where
  eA : qA u w = w' * w''
  eB : qB a b u w = u' * w'' + u'' * w'
  eC : qC a b u w = u' * u''

noncomputable def ht (u w : F[X]) : ℕ := max u.natDegree w.natDegree

variable {a b}

lemma Root.symm {u w u' w' : F[X]} (h : Root a b u w u' w') : Root a b u' w' u w := by
  unfold Root qA qB qC at *
  linear_combination h

lemma Splits.swap {u w u' w' u'' w'' : F[X]} (h : Splits a b u w u' w' u'' w'') : Splits a b u w u'' w'' u' w' :=
  ⟨by rw [h.eA, mul_comm], by rw [h.eB, add_comm], by rw [h.eC, mul_comm]⟩

lemma Splits.root {u w u' w' u'' w'' : F[X]} (h : Splits a b u w u' w' u'' w'') : Root a b u w u' w' := by
  unfold Root
  rw [h.eA, h.eB, h.eC]
  ring

lemma Root.split {u w u' w' : F[X]} (h : Root a b u w u' w') (hc : IsCoprime u' w') :
    ∃ u'' w'', Splits a b u w u' w' u'' w'' := by
  unfold Root at h
  obtain ⟨r, s, e⟩ := hc
  generalize hA : qA u w = A at h
  generalize hB : qB a b u w = B at h
  generalize hC : qC a b u w = D at h
  refine ⟨s ^ 2 * (w' * B - A * u') + 2 * r * s * w' * D + r ^ 2 * u' * D,
    r ^ 2 * (u' * B - D * w') + 2 * r * s * u' * A + s ^ 2 * w' * A, ?_, ?_, ?_⟩
  · rw [hA]; linear_combination r ^ 2 * h - A * (r * u' + s * w' + 1) * e
  · rw [hB]; linear_combination (-2 * r * s) * h - B * (r * u' + s * w' + 1) * e
  · rw [hC]; linear_combination s ^ 2 * h - D * (r * u' + s * w' + 1) * e

lemma Splits.coprime (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {u w u' w' u'' w'' : F[X]}
    (hc : IsCoprime u w) (h : Splits a b u w u' w' u'' w'') : IsCoprime u' w' := by
  have key : ∀ z : F[X], Prime z → z ∣ qA u w → z ∣ qB a b u w → ¬ z ∣ qC a b u w := fun z hz dA dB dC => by
    have e : C (8 * (4 * a ^ 3 + 27 * b ^ 2)) * w ^ 4 =
        (6 * (u * X) ^ 2 - 4 * C a * (u * X) * w - 10 * C a ^ 2 * w ^ 2) * qA u w +
        (-3 * (u * X) * (u + X * w) + 5 * C a * (u + X * w) * w + 54 * C b * w ^ 2) * qB a b u w +
        (24 * (u * X) * w + 32 * C a * w ^ 2) * qC a b u w := by
      simp only [qA, qB, qC, map_mul, map_add, map_pow, map_ofNat]
      ring
    have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
    have d1 : z ∣ C (8 * (4 * a ^ 3 + 27 * b ^ 2)) * w ^ 4 :=
      e ▸ dvd_add (dvd_add (dA.mul_left _) (dB.mul_left _)) (dC.mul_left _)
    have dw : z ∣ w := hz.dvd_of_dvd_pow
      (((isUnit_C.2 (Ne.isUnit (mul_ne_zero h8 hd))).dvd_mul_left).1 d1)
    have du : z ∣ u := by
      have := dvd_add (hz.dvd_of_dvd_pow dA) (dw.mul_left X)
      rwa [sub_add_cancel] at this
    exact hz.not_isUnit (hc.isUnit_of_dvd' du dw)
  refine isCoprime_of_irreducible_dvd (fun h0 => ?_) fun z hz d1 d2 => ?_
  · exact key X prime_X (by rw [h.eA, h0.2]; simp) (by rw [h.eB, h0.1, h0.2]; simp) (by rw [h.eC, h0.1]; simp)
  · exact key z hz.prime (h.eA ▸ d2.mul_right _) (h.eB ▸ dvd_add (d1.mul_right _) (d2.mul_left _))
      (h.eC ▸ d1.mul_right _)

lemma top_ne {u w : F[X]} (hc : IsCoprime u w) : u.coeff (ht u w) ≠ 0 ∨ w.coeff (ht u w) ≠ 0 := by
  have h0 := hc.ne_zero_or_ne_zero
  unfold ht
  rcases lt_trichotomy u.natDegree w.natDegree with h | h | h
  · rw [max_eq_right h.le]
    exact Or.inr (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt h))
  · rw [h, max_self]
    exact h0.imp (fun hu => h ▸ leadingCoeff_ne_zero.2 hu) leadingCoeff_ne_zero.2
  · rw [max_eq_left h.le]
    exact Or.inl (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt h))

def Deg3 (A B D : F[X]) (n : ℕ) : Prop :=
  (A.natDegree ≤ n ∧ B.natDegree ≤ n ∧ D.natDegree ≤ n) ∧ (A.coeff n ≠ 0 ∨ B.coeff n ≠ 0 ∨ D.coeff n ≠ 0)

lemma Deg3.le {A B D : F[X]} {n m : ℕ} (h : Deg3 A B D n) (h' : Deg3 A B D m) : n ≤ m := by
  rcases h.2 with e | e | e
  exacts [(le_natDegree_of_ne_zero e).trans h'.1.1, (le_natDegree_of_ne_zero e).trans h'.1.2.1,
    (le_natDegree_of_ne_zero e).trans h'.1.2.2]

lemma deg_roots {u' w' u'' w'' : F[X]} (h' : IsCoprime u' w') (h'' : IsCoprime u'' w'') :
    Deg3 (w' * w'') (u' * w'' + u'' * w') (u' * u'') (ht u' w' + ht u'' w'') := by
  have a1 : u'.natDegree ≤ ht u' w' := le_max_left _ _
  have a2 : w'.natDegree ≤ ht u' w' := le_max_right _ _
  have b1 : u''.natDegree ≤ ht u'' w'' := le_max_left _ _
  have b2 : w''.natDegree ≤ ht u'' w'' := le_max_right _ _
  refine ⟨⟨natDegree_mul_le.trans (by omega), (natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))), natDegree_mul_le.trans (by omega)⟩, ?_⟩
  rw [coeff_add, mul_comm u'' w', coeff_mul_add_eq_of_natDegree_le a2 b2, coeff_mul_add_eq_of_natDegree_le a1 b2,
    coeff_mul_add_eq_of_natDegree_le a2 b1, coeff_mul_add_eq_of_natDegree_le a1 b1]
  have t1 := top_ne h'
  have t2 := top_ne h''
  by_contra hc
  simp only [not_or, not_not, mul_eq_zero] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  rcases c1 with c1 | c1 <;> rcases c3 with c3 | c3 <;> simp_all

section degrees
variable {u w : F[X]} {n : ℕ} (a1 : u.natDegree ≤ n) (a2 : w.natDegree ≤ n)
include a1 a2

lemma deg_A : (u - X * w).natDegree ≤ n + 1 := by compute_degree!; omega
lemma deg_S : (u * X - C a * w).natDegree ≤ n + 1 := by compute_degree!; omega
lemma deg_R : (4 * C b * (u + X * w) * w).natDegree ≤ 2 * n + 1 := by compute_degree!; omega
lemma deg_B : (qB a b u w).natDegree ≤ 2 * n + 2 := by unfold qB; compute_degree!; omega

end degrees

lemma deg_quad {u w : F[X]} (hc : IsCoprime u w) : Deg3 (qA u w) (qB a b u w) (qC a b u w) (2 * ht u w + 2) := by
  have a1 : u.natDegree ≤ ht u w := le_max_left _ _
  have a2 : w.natDegree ≤ ht u w := le_max_right _ _
  have t := top_ne hc
  generalize ht u w = n at *
  have dA : (u - X * w).natDegree ≤ n + 1 := deg_A a1 a2
  have dS : (u * X - C a * w).natDegree ≤ n + 1 := deg_S a1 a2
  have dR : (4 * C b * (u + X * w) * w).natDegree ≤ 2 * n + 1 := deg_R a1 a2
  have e : 2 * n + 2 = (n + 1) + (n + 1) := by ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact natDegree_pow_le.trans (by omega)
  · exact deg_B a1 a2
  · exact (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) (by omega))
  · have cA : (qA u w).coeff (2 * n + 2) = w.coeff n ^ 2 := by
      rw [qA, pow_two, e, coeff_mul_add_eq_of_natDegree_le dA dA, coeff_sub, coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (show u.natDegree < n + 1 by omega)]
      ring
    have s1 : (u * X - C a * w).coeff (n + 1) = u.coeff n := by
      rw [coeff_sub, coeff_mul_X, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := w) (Nat.lt_succ_of_le a2), mul_zero,
        sub_zero]
    have s2 : ((u * X - C a * w) ^ 2).coeff (2 * n + 2) = u.coeff n ^ 2 := by
      rw [pow_two, pow_two, e, ← s1]
      exact coeff_mul_add_eq_of_natDegree_le dS dS
    have s3 : (4 * C b * (u + X * w) * w).coeff (2 * n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le dR)
    have cC : (qC a b u w).coeff (2 * n + 2) = u.coeff n ^ 2 := by rw [qC, coeff_sub, s2, s3, sub_zero]
    rw [cA, cC]
    rcases t with t | t
    exacts [Or.inr (Or.inr (pow_ne_zero _ t)), Or.inl (pow_ne_zero _ t)]

theorem step (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {u w u' w' : F[X]} (hc : IsCoprime u w)
    (hc' : IsCoprime u' w') (h : Root a b u w u' w') :
    ∃ u'' w'', IsCoprime u'' w'' ∧ Root a b u'' w'' u w ∧ ht u' w' + ht u'' w'' = 2 * ht u w + 2 := by
  obtain ⟨u'', w'', s⟩ := h.split hc'
  have hc'' := s.swap.coprime h2 hd hc
  have d1 := deg_roots hc' hc''
  rw [← s.eA, ← s.eB, ← s.eC] at d1
  exact ⟨u'', w'', hc'', s.swap.root.symm, le_antisymm (d1.le (deg_quad hc)) ((deg_quad hc).le d1)⟩

theorem chain (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (n : ℕ) : ∀ {u w u' w' : F[X]}, IsCoprime u w →
    IsCoprime u' w' → Root a b u w u' w' → 0 ≤ (ht u' w' : ℤ) + n * ((ht u w : ℤ) - ht u' w') + n * (n - 1) := by
  induction n with
  | zero => intro u w u' w' _ _ _; simp
  | succ n ih =>
    intro u w u' w' hc hc' h
    obtain ⟨u'', w'', hc'', h', e⟩ := step h2 hd hc hc' h
    have i := ih hc'' hc h'
    have e' : (ht u' w' : ℤ) + ht u'' w'' = 2 * ht u w + 2 := by exact_mod_cast e
    push_cast
    nlinarith

theorem heights (h2 : (2 : F) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {u w u' w' : F[X]} (hc : IsCoprime u w)
    (hc' : IsCoprime u' w') (h : Root a b u w u' w') : ((ht u w : ℤ) + 1 - ht u' w') ^ 2 ≤ 4 * ht u w + 1 := by
  have f := fun n => chain h2 hd n hc hc' h
  have g := fun n => chain h2 hd n hc' hc h.symm
  generalize (ht u w : ℤ) = d at *
  generalize (ht u' w' : ℤ) = d' at *
  have all : ∀ m : ℤ, 0 ≤ m ^ 2 + (d + 1 - d') * m + d := fun m => by
    rcases le_total m 0 with hm | hm
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -n := ⟨(-m).toNat, by omega⟩
      have := g n; nlinarith
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = m + 1 := ⟨(m + 1).toNat, by omega⟩
      have := f n; rw [hn] at this; nlinarith
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (d + 1 - d')
  · have := all (-k); rw [hk] at this ⊢; nlinarith
  · have := all (-k); rw [hk] at this ⊢; nlinarith

end Hasse
