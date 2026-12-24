import Aggregate.Inner.Proof.ListBound.Bound
import Aggregate.Inner.Proof.ListBound.Comp
import Aggregate.Inner.Proof.ListBound.Hensel

namespace Aggregate.Circuit.ListBound
open Polynomial

theorem contract_irred {A : Type*} [CommRing A] [IsDomain A] (p : ℕ) [hp : ExpChar A p] (Q : A[X])
    (hQ : Irreducible Q) (hd : 0 < Q.natDegree) :
    ∃ (e : ℕ) (R : A[X]), expand A (p ^ e) R = Q ∧ Irreducible R ∧ derivative R ≠ 0 := by
  induction' hn : Q.natDegree using Nat.strong_induction_on with n ih generalizing Q
  by_cases h : derivative Q = 0
  · cases hp with
    | zero => exact absurd (derivative_eq_zero.1 h) hd.ne'
    | prime hprime =>
      have he : expand A p (contract p Q) = Q := expand_contract p h hprime.ne_zero
      have hdeg : (contract p Q).natDegree * p = Q.natDegree := by rw [← natDegree_expand, he]
      have hpos : 0 < (contract p Q).natDegree := by
        rcases Nat.eq_zero_or_pos (contract p Q).natDegree with h0 | h0
        · rw [h0] at hdeg; omega
        · exact h0
      have hlt : (contract p Q).natDegree < n := by
        have := hprime.two_le
        nlinarith
      have hirr : Irreducible (contract p Q) := of_irreducible_expand hprime.ne_zero (he.symm ▸ hQ)
      obtain ⟨e, R, h1, h2, h3⟩ := ih _ hlt (contract p Q) hirr hpos rfl
      exact ⟨e + 1, R, by rw [pow_succ', expand_mul, h1, he], h2, h3⟩
  · exact ⟨0, Q, by simp, hQ, h⟩

theorem bracket_le_psi (D B b q : ℕ) (hD : 1 ≤ D) (hb : 1 ≤ b) (hq : 1 ≤ q) (hbq : b * q ≤ B) :
    1 + (2 * (D * q) - 1) * (2 * b - 1) ≤ psi D B := by
  unfold psi
  have hB : 1 ≤ B := le_trans (Nat.mul_pos hb hq) hbq
  have hDq : 1 ≤ D * q := Nat.mul_pos hD hq
  have key : ((2 * (D * q) - 1) * (2 * b - 1) : ℤ) ≤ (2 * D - 1) * (2 * B - 1) + 2 * max ((B : ℤ) - 2 * D - 1) 0 := by
    have hbq' : (b * q : ℤ) ≤ B := by exact_mod_cast hbq
    have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
    have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
    have e1 : ((2 * (D * q) - 1) * (2 * b - 1) : ℤ)
        = (2 * D - 1) * (2 * (b * q) - 1) + 2 * ((q - 1) * (b - D)) := by ring
    have e2 : ((2 * D - 1) * (2 * (b * q) - 1) : ℤ) ≤ (2 * D - 1) * (2 * B - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 : ((q - 1) * (b - D) : ℤ) ≤ max ((B : ℤ) - 2 * D - 1) 0 := by
      rcases le_or_gt (b : ℤ) D with h | h
      · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      · rcases eq_or_lt_of_le hq' with h1 | h1
        · rw [← h1]; simp
        · refine le_max_of_le_left ?_
          nlinarith
    linarith
  have c1 : ((2 * (D * q) - 1 : ℕ) : ℤ) = 2 * (D * q) - 1 := by omega
  have c2 : ((2 * b - 1 : ℕ) : ℤ) = 2 * b - 1 := by omega
  have c3 : ((2 * D - 1 : ℕ) : ℤ) = 2 * D - 1 := by omega
  have c4 : ((2 * B - 1 : ℕ) : ℤ) = 2 * B - 1 := by omega
  have c5 : ((B - 2 * D - 1 : ℕ) : ℤ) = max ((B : ℤ) - 2 * D - 1) 0 := by omega
  zify
  rw [c1, c2, c3, c4, c5]
  linarith

def factorBound (n D A l B b h : ℕ) : ℚ :=
  (2 * (B : ℚ) - 1) * h + l * ((n : ℚ) - D - 1) * b
    + ((n : ℚ) - D) / ((A : ℚ) - D) * (l * b + h * (psi D B : ℚ))

section
variable {F ι : Type*} [Field F] [Fintype ι]

structure Witness (ω : ι → F) (D A l : ℕ) (u : ℕ → ι → F) (p : F → F[X]) (S : F → Finset ι) (z : F) : Prop where
  card : A ≤ (S z).card
  deg : (p z).natDegree ≤ D
  agree : ∀ x ∈ S z, (p z).eval (ω x) = (uZ u l x).eval z
  exc : ¬ ∀ j ≤ l, InCode ω D (S z) (u j)

theorem card_roots_C_le {r : F[X][X]} (hr : r ≠ 0) (Z : Finset F) (h : ∀ z ∈ Z, r.eval (C z) = 0) :
    Z.card ≤ r.natDegree := by
  classical
  rw [← Finset.card_image_of_injective Z C_injective]
  refine card_le_degree_of_subset_roots fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  exact (mem_roots hr).2 (h z hz)

theorem irred_factor [Infinite F] (ω : ι → F) (hω : Function.Injective ω) (D A l B : ℕ)
    (hD : 1 ≤ D) (hDA : D < A) (hAn : A ≤ Fintype.card ι) (hB : 1 ≤ B) (u : ℕ → ι → F)
    (p : F → F[X]) (S : F → Finset ι) (Q : F[X][X][X]) (hQ : Irreducible Q) (hQB : Q.natDegree ≤ B)
    (Z : Finset F) (hW : ∀ z ∈ Z, Witness ω D A l u p S z) (hz : ∀ z ∈ Z, evalEval (C z) (p z) Q = 0) :
    (Z.card : ℚ) ≤ factorBound (Fintype.card ι) D A l B Q.natDegree (degZ Q) := by
  classical
  have hc : (0 : ℚ) ≤ ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) := by
    have h1 : (D : ℚ) < A := by exact_mod_cast hDA
    have h2 : (A : ℚ) ≤ Fintype.card ι := by exact_mod_cast hAn
    exact div_nonneg (by linarith) (by linarith)
  have hn1 : (0 : ℚ) ≤ (Fintype.card ι : ℚ) - D - 1 := by
    have : D + 1 ≤ Fintype.card ι := by omega
    have : (D : ℚ) + 1 ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  have hB' : (1 : ℚ) ≤ B := by exact_mod_cast hB
  unfold factorBound
  rcases Nat.eq_zero_or_pos Q.natDegree with h0 | hpos
  ·
    have hQC := eq_C_of_natDegree_eq_zero h0
    have hc0 : Q.coeff 0 ≠ 0 := fun h => hQ.ne_zero (by rw [hQC, h, C_0])
    have h1 : Z.card ≤ degZ Q :=
      (card_roots_C_le hc0 Z fun z hz' => by
        have := hz z hz'
        rwa [hQC, evalEval_C] at this).trans (natDegree_coeff_le_degZ Q 0)
    have h1' : (Z.card : ℚ) ≤ degZ Q := by exact_mod_cast h1
    have h2 : (degZ Q : ℚ) ≤ (2 * (B : ℚ) - 1) * degZ Q :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have h3 : (0 : ℚ) ≤ l * ((Fintype.card ι : ℚ) - D - 1) * Q.natDegree := by positivity
    have h4 : (0 : ℚ) ≤ ((Fintype.card ι : ℚ) - D) / ((A : ℚ) - D) * (l * Q.natDegree + degZ Q * (psi D B : ℚ)) := by
      positivity
    linarith
  obtain ⟨ch, hch⟩ := ExpChar.exists F
  have : ExpChar F[X] ch := expChar_of_injective_ringHom C_injective ch
  have : ExpChar F[X][X] ch := expChar_of_injective_ringHom C_injective ch
  obtain ⟨e, R, hRQ, hR, hR'⟩ := contract_irred ch Q hQ hpos
  set q := ch ^ e with hq
  have hq1 : 1 ≤ q := expChar_pow_pos F ch e
  set b := R.natDegree with hb
  set h := degZ Q with hh
  have hbq : b * q = Q.natDegree := by rw [← hRQ, natDegree_expand]
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hbq; omega
    · exact h0
  have hRh : degZ R ≤ h := by
    rw [degZ_le_iff]; intro j
    rw [← coeff_expand_mul hq1 R j, hRQ]; exact natDegree_coeff_le_degZ Q _
  have hzR : ∀ z ∈ Z, evalEval (C z) (p z ^ q) R = 0 := fun z hz' => by
    have := hz z hz'
    rw [← hRQ] at this
    unfold evalEval at this ⊢
    rwa [expand_eval, ← C_pow] at this
  have hdl : (derivative R).natDegree ≤ b - 1 := natDegree_derivative_le R
  have hnd : ¬ R ∣ derivative R := fun hdv => by
    have := natDegree_le_of_dvd hdv hR'
    omega
  obtain ⟨r, hr0, hrdeg, a, c, hac⟩ := elim R (derivative R) hR hb1 hnd
  have hrdeg' : r.natDegree ≤ (2 * B - 1) * h := by
    have h1 : (derivative R).natDegree * degZ R ≤ (b - 1) * h := Nat.mul_le_mul hdl hRh
    have h2 : R.natDegree * degZ (derivative R) ≤ b * h :=
      Nat.mul_le_mul le_rfl ((degZ_derivative_le R).trans hRh)
    have h3 : b ≤ B := le_trans (Nat.le_mul_of_pos_right b hq1) (hbq ▸ hQB)
    have h4 : (b - 1) * h + b * h ≤ (2 * B - 1) * h := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  set Z1 := Z.filter fun z => r.eval (C z) = 0 with hZ1
  set Z2 := Z.filter fun z => ¬ r.eval (C z) = 0 with hZ2
  have hsplit : Z.card = Z1.card + Z2.card := (Finset.card_filter_add_card_filter_not _).symm
  have hZ1c : Z1.card ≤ (2 * B - 1) * h :=
    (card_roots_C_le hr0 Z1 fun z hz' => (Finset.mem_filter.1 hz').2).trans hrdeg'
  have hZ2Z : ∀ z ∈ Z2, z ∈ Z := fun z hz' => (Finset.mem_filter.1 hz').1
  have hder : ∀ z ∈ Z2, evalEval (C z) (p z ^ q) (derivative R) ≠ 0 := fun z hz' h0 => by
    apply (Finset.mem_filter.1 hz').2
    have := congrArg (evalEval (C z) (p z ^ q)) hac
    rw [evalEval_add, evalEval_mul, evalEval_mul, hzR z (hZ2Z z hz'), h0, evalEval_C] at this
    simpa using this.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : F, ∀ z ∈ Z2, (evalEval (C z) (p z ^ q) (derivative R)).eval x₀ ≠ 0 := by
    have hne : ∏ z ∈ Z2, evalEval (C z) (p z ^ q) (derivative R) ≠ 0 := Finset.prod_ne_zero_iff.2 hder
    by_contra hcon
    push Not at hcon
    apply hne
    refine Polynomial.funext fun x => ?_
    obtain ⟨z, hz', h0⟩ := hcon x
    rw [eval_prod, eval_zero]
    exact Finset.prod_eq_zero hz' h0
  have hD' : 1 ≤ D * q := Nat.mul_pos hD hq1
  choose Γ hΓW hΓZ hΓ using fun x : ι => hensel R x₀ b h (D * q) hb1 hD' le_rfl hRh (ω x)
  set Ξ := atX x₀ (derivative R) with hΞ
  let w : F → F := fun z => (p z ^ q).eval x₀
  have hξ : ∀ z ∈ Z2, evalEval z (w z) Ξ ≠ 0 := fun z hz' => by
    rw [hΞ, ← eval_evalEval]; exact hx₀ z hz'
  let G : ι → F[X][X] := fun x => Γ x - Ξ ^ (2 * (D * q) - 1) * C (uZ u l x ^ q)
  have hΞW : Ξ.natDegree ≤ b - 1 := (natDegree_atX_le _ _).trans hdl
  have hΞZ : degZ Ξ ≤ h := (degZ_atX_le _ _).trans ((degZ_derivative_le R).trans hRh)
  have hGW : ∀ x, (G x).natDegree ≤ 1 + (2 * (D * q) - 1) * (b - 1) := fun x => by
    refine (natDegree_sub_le _ _).trans (max_le (hΓW x) ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hΞW).trans (Nat.le_add_left _ _))
  have hGZ : ∀ x, degZ (G x) ≤ l * q + (2 * (D * q) - 1) * h := fun x => by
    refine (degZ_sub_le _ _).trans (max_le ((hΓZ x).trans (Nat.le_add_left _ _)) ?_)
    refine (degZ_mul_le _ _).trans ?_
    have h1 : degZ (Ξ ^ (2 * (D * q) - 1)) ≤ (2 * (D * q) - 1) * h :=
      (degZ_pow_le _ _).trans (Nat.mul_le_mul_left _ hΞZ)
    have h2 : degZ (C (uZ u l x ^ q) : F[X][X]) ≤ l * q :=
      (degZ_C_le _).trans (natDegree_pow_le.trans (by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (natDegree_uZ_le u l x)))
    omega
  have hG : ∀ z ∈ Z2, ∀ x, evalEval z (w z) (G x) = 0 ↔ (p z).eval (ω x) = (uZ u l x).eval z := by
    intro z hz' x
    have hPdeg : (p z ^ q).natDegree ≤ D * q :=
      natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (hW z (hZ2Z z hz')).deg)
    have h1 := hΓ x z (p z ^ q) hPdeg (hzR z (hZ2Z z hz')) (hξ z hz')
    simp only [G]
    rw [evalEval_sub, evalEval_mul, evalEval_pow, evalEval_C]
    simp only [w] at h1 ⊢
    rw [h1, ← mul_sub, mul_eq_zero, eval_pow (p := p z) (x := ω x), eval_pow (p := uZ u l x), hq, ← sub_pow_expChar_pow]
    constructor
    · rintro (h0 | h0)
      · exact absurd (pow_eq_zero_iff'.1 h0).1 (hξ z hz')
      · exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h0).1
    · intro h0
      right; rw [h0, sub_self, zero_pow (by omega)]
  have hcomp := components ω hω D A l hDA hAn u _ _ G hGW hGZ p S w (atX x₀ R) Z2
    (fun z hz' => (hW z (hZ2Z z hz')).card) (fun z hz' => (hW z (hZ2Z z hz')).deg)
    (fun z hz' => (hW z (hZ2Z z hz')).agree) (fun z hz' => (hW z (hZ2Z z hz')).exc) hG
    (fun z hz' => by
      simp only [w]; rw [← eval_evalEval, hzR z (hZ2Z z hz'), eval_zero])
    (fun z hz' h0 => hξ z hz' (by
      have : Ξ = derivative (atX x₀ R) := by rw [hΞ]; unfold atX; rw [derivative_map]
      rw [this, ← map_evalRingHom_eval, ← derivative_map, h0, derivative_zero, eval_zero]))
  have hb0 : (atX x₀ R).natDegree ≤ b := natDegree_atX_le _ _
  have hh0 : degZ (atX x₀ R) ≤ h := (degZ_atX_le _ _).trans hRh
  have hnat : (atX x₀ R).natDegree * (l * q + (2 * (D * q) - 1) * h)
      + degZ (atX x₀ R) * (1 + (2 * (D * q) - 1) * (b - 1)) ≤ l * Q.natDegree + h * psi D B := by
    have h1 := Nat.mul_le_mul_right (l * q + (2 * (D * q) - 1) * h) hb0
    have h2 := Nat.mul_le_mul_right (1 + (2 * (D * q) - 1) * (b - 1)) hh0
    have h3 := Nat.mul_le_mul_left h (bracket_le_psi D B b q hD hb1 hq1 (hbq ▸ hQB))
    have h4 : b * (l * q + (2 * (D * q) - 1) * h) + h * (1 + (2 * (D * q) - 1) * (b - 1))
        = l * Q.natDegree + h * (1 + (2 * (D * q) - 1) * (2 * b - 1)) := by
      rw [← hbq]
      obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have : 2 * (b' + 1) - 1 = 2 * b' + 1 := by omega
      rw [hb', this, Nat.add_sub_cancel]; ring
    omega
  have hbQ : (atX x₀ R).natDegree ≤ Q.natDegree := hb0.trans (hbq ▸ Nat.le_mul_of_pos_right b hq1)
  have e1 : (Z1.card : ℚ) ≤ (2 * (B : ℚ) - 1) * h := by
    have : ((2 * B - 1 : ℕ) : ℚ) = 2 * (B : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hZ1c
  have e2 : (l : ℚ) * ((Fintype.card ι : ℚ) - D - 1) * (atX x₀ R).natDegree
      ≤ l * ((Fintype.card ι : ℚ) - D - 1) * Q.natDegree := by
    have : ((atX x₀ R).natDegree : ℚ) ≤ Q.natDegree := by exact_mod_cast hbQ
    gcongr
  have e3 : (((atX x₀ R).natDegree : ℚ) * ((l * q + (2 * (D * q) - 1) * h : ℕ) : ℚ)
      + degZ (atX x₀ R) * ((1 + (2 * (D * q) - 1) * (b - 1) : ℕ) : ℚ)) ≤ l * Q.natDegree + h * (psi D B : ℚ) := by
    exact_mod_cast hnat
  have e4 := mul_le_mul_of_nonneg_left e3 hc
  rw [hsplit, Nat.cast_add]
  linarith

end
end Aggregate.Circuit.ListBound
