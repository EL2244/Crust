import QuorumLock.Proof.Span.Poles
import QuorumLock.Proof.Span.Interpolation
/-! # The rational functions behind a relation -/
open Polynomial Finset
open scoped BigOperators

namespace QuorumLock.Poles

variable {F : Type} [Field F] [DecidableEq F]

structure Wit {ι G : Type} (K D : ℕ) (x : ι → F) (H : G → Fin K → F) (S : Finset (Option ι))
    (grp : Option ι → G) where
  P : F[X]
  Pk : Fin K → F[X]
  hP : P.degree < ((S.card - D : ℕ) : WithBot ℕ)
  hPk : ∀ k, (Pk k).degree < ((S.card - D : ℕ) : WithBot ℕ)
  hnz : ∀ a ∈ S, P.eval (point x a) ≠ 0
  hval : ∀ k, ∀ a ∈ S, (Pk k).eval (point x a) = H (grp a) k * P.eval (point x a)

variable {ι G : Type} {K D : ℕ} {x : ι → F} {H : G → Fin K → F} {S : Finset (Option ι)} {grp : Option ι → G}

noncomputable def Wit.φ (w : Wit K D x H S grp) : Fin K → RatFunc F := fun k => phi w.P (w.Pk k)

theorem Wit.P_ne_zero (w : Wit K D x H S grp) (hS : S.Nonempty) : w.P ≠ 0 := by
  obtain ⟨a, ha⟩ := hS
  intro h; exact w.hnz a ha (by simp [h])

theorem num_mul_P (P Q : F[X]) (hP : P ≠ 0) : (phi P Q).num * P = Q * (phi P Q).denom :=
  (RatFunc.num_mul_eq_mul_denom_iff hP).2 rfl

theorem Wit.Lm_dvd (w : Wit K D x H S grp) (m : ℕ) : Lm w.φ m ∣ w.P :=
  Poles.Lm_dvd _ m fun i _ => RatFunc.denom_div_dvd _ _

theorem ndeg_le {p : F[X]} {m : ℕ} (h : p.degree < (m : WithBot ℕ)) : p.natDegree ≤ m - 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [degree_eq_natDegree hp] at h
    have : p.natDegree < m := by exact_mod_cast h
    omega

theorem natDegree_le_of_degree_lt {p : F[X]} {m : ℕ} (h : p.degree < (m : WithBot ℕ)) : p.natDegree + 1 ≤ m ∨ p = 0 := by
  by_cases hp : p = 0
  · right; exact hp
  · left; rw [degree_eq_natDegree hp] at h; exact_mod_cast h

theorem toNat_intDegree_le (P Q : F[X]) (hP : P ≠ 0) :
    ((phi P Q).intDegree).toNat ≤ Q.natDegree - P.natDegree := by
  by_cases hQ : Q = 0
  · have : phi P Q = 0 := by simp [phi, hQ]
    rw [this, RatFunc.intDegree_zero]; simp
  · have h := num_mul_P P Q hP
    have hn : (phi P Q).num ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h
      exact mul_ne_zero hQ (RatFunc.denom_ne_zero _) h.symm
    have e := congrArg natDegree h
    rw [natDegree_mul hn hP, natDegree_mul hQ (RatFunc.denom_ne_zero _)] at e
    unfold RatFunc.intDegree
    omega

theorem Wit.dd_le (w : Wit K D x H S grp) (hS : S.Nonempty) : dd w.φ K + D + 1 ≤ S.card := by
  have hP0 := w.P_ne_zero hS
  have hPd : w.P.natDegree + 1 ≤ S.card - D := (natDegree_le_of_degree_lt w.hP).resolve_right hP0
  have hL : (Lm w.φ K).natDegree ≤ w.P.natDegree := natDegree_le_of_dvd (w.Lm_dvd K) hP0
  have hpole : pole w.φ K ≤ S.card - D - 1 - w.P.natDegree := by
    unfold pole
    refine Finset.sup_le fun i _ => ?_
    refine le_trans (toNat_intDegree_le _ _ hP0) ?_
    have := natDegree_le_of_degree_lt (w.hPk i)
    rcases this with h | h
    · omega
    · rw [h]; simp
  unfold dd
  by_cases hp0 : pole w.φ K = 0
  · omega
  · omega

theorem Wit.step (w : Wit K D x H S grp) (hS : S.Nonempty) (j : Fin K) :
    ∃ A ιp : F[X], A.natDegree ≤ dd w.φ (j + 1) ∧ ιp.natDegree ≤ dd w.φ (j + 1) - dd w.φ j ∧
      (∀ a ∈ S, (Lm w.φ j).eval (point x a) ≠ 0 ∧ ιp.eval (point x a) ≠ 0) ∧
      ∀ a ∈ S, H (grp a) j = A.eval (point x a) / ((Lm w.φ j).eval (point x a) * ιp.eval (point x a)) := by
  have hP0 := w.P_ne_zero hS
  set L := Lm w.φ j
  set L' := Lm w.φ (j + 1)
  set δ := (w.φ j).denom
  set ιp := L' / L
  have hLL' : L ∣ L' := Lm_dvd_Lm _ (Nat.le_add_right _ 1)
  have hδL' : δ ∣ L' := denom_dvd_Lm _ j (by omega)
  have hL0 : L ≠ 0 := Lm_ne_zero _ _
  have hL'0 : L' ≠ 0 := Lm_ne_zero _ _
  have hδ0 : δ ≠ 0 := RatFunc.denom_ne_zero _
  have hL'ι : L' = L * ιp := (EuclideanDomain.mul_div_cancel' hL0 hLL').symm
  set A := (w.φ j).num * (L' / δ)
  have hAP : A * w.P = w.Pk j * L' := by
    have h := num_mul_P w.P (w.Pk j) hP0
    have hd : δ * (L' / δ) = L' := EuclideanDomain.mul_div_cancel' hδ0 hδL'
    calc A * w.P = ((w.φ j).num * w.P) * (L' / δ) := by ring
      _ = (w.Pk j * δ) * (L' / δ) := by rw [show (w.φ j).num * w.P = w.Pk j * δ from h]
      _ = w.Pk j * L' := by rw [mul_assoc, hd]
  refine ⟨A, ιp, ?_, ?_, ?_, ?_⟩
  ·
    by_cases hn : (w.φ j).num = 0
    · simp [A, hn]
    · have hq0 : L' / δ ≠ 0 := by
        intro h0; apply hL'0
        rw [← EuclideanDomain.mul_div_cancel' hδ0 hδL', h0, mul_zero]
      have e1 : (L' / δ).natDegree + δ.natDegree = L'.natDegree := by
        rw [← natDegree_mul hq0 hδ0, mul_comm, EuclideanDomain.mul_div_cancel' hδ0 hδL']
      have hpole := le_pole w.φ j (m := j + 1) (by omega)
      have e0 : (w.φ j).intDegree = ((w.φ j).num.natDegree : ℤ) - ((w.φ j).denom.natDegree : ℤ) := rfl
      have e2 : (w.φ j).num.natDegree - δ.natDegree ≤ ((w.φ j).intDegree).toNat := by
        have e4 : δ.natDegree = (w.φ j).denom.natDegree := rfl
        rw [e0, e4]; omega
      have e3 : L'.natDegree = (Lm w.φ (j + 1)).natDegree := rfl
      have e4 : δ.natDegree = (w.φ j).denom.natDegree := rfl
      simp only [A]
      rw [natDegree_mul hn hq0]
      show _ ≤ (Lm w.φ (j + 1)).natDegree + pole w.φ (j + 1)
      omega
  · exact natDegree_step w.φ j
  · intro a ha
    have hPa := w.hnz a ha
    have hdv : L' ∣ w.P := w.Lm_dvd _
    obtain ⟨u, hu⟩ := hdv
    have : L'.eval (point x a) ≠ 0 := by
      intro h0; apply hPa; rw [hu, eval_mul, h0, zero_mul]
    rw [hL'ι, eval_mul] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  · intro a ha
    have hPa := w.hnz a ha
    have hdv : L' ∣ w.P := w.Lm_dvd _
    obtain ⟨u, hu⟩ := hdv
    have hL'a : L'.eval (point x a) ≠ 0 := by
      intro h0; apply hPa; rw [hu, eval_mul, h0, zero_mul]
    have e := congrArg (fun p => p.eval (point x a)) hAP
    simp only [eval_mul] at e
    rw [w.hval j a ha] at e
    rw [← eval_mul, ← hL'ι, eq_div_iff hL'a]
    apply mul_right_cancel₀ hPa
    linear_combination -e

theorem wit_phi_eq {H' : G → Fin K → F} (w : Wit K D x H S grp) (w' : Wit K D x H' S grp)
    (hinj : Set.InjOn (point x) S) (hS : S.Nonempty) (hN : S.card ≤ 2 * D) (j : Fin K)
    (hcol : ∀ a ∈ S, H (grp a) j = H' (grp a) j) : w.φ j = w'.φ j := by
  have hP0 := w.P_ne_zero hS
  have hP0' := w'.P_ne_zero hS
  have hzero : w.Pk j * w'.P - w'.Pk j * w.P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S.image (point x))
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      simp only [eval_sub, eval_mul, w.hval j a ha, w'.hval j a ha, hcol a ha]; ring
    · rw [Finset.card_image_of_injOn hinj]
      have h1 := ndeg_le (w.hPk j)
      have h2 := ndeg_le w'.hP
      have h3 := ndeg_le (w'.hPk j)
      have h4 := ndeg_le w.hP
      have hne : S.card ≥ 1 := Finset.card_pos.2 hS
      have m1 := natDegree_mul_le (p := w.Pk j) (q := w'.P)
      have m2 := natDegree_mul_le (p := w'.Pk j) (q := w.P)
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_) <;> omega
  unfold Wit.φ phi
  rw [div_eq_div_iff (by simpa using hP0) (by simpa using hP0')]
  rw [← map_mul, ← map_mul]
  congr 1
  exact sub_eq_zero.1 hzero

end QuorumLock.Poles
