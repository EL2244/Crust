import Freshet.Proof.Law
/-! # Lemma 1: the fibres of the corrupt parties' view

Two dealt polynomials with the same rows and columns at the corrupt parties differ by a polynomial that vanishes on
those rows and columns. Each base row of the difference is a multiple of `Z(Y)`; the combination that gives a corrupt
row is zero, so each coefficient in `Y` is a polynomial in `X` that vanishes at the corrupt points and is a multiple of
`Z(X)`. Conversely, adding `Z(X) Z(Y) φ(X, Y)` to the rows at the base gives a dealing, since Lagrange interpolation
over the base reproduces `Z(X) X^l` for `l < T - g`. -/
open Finset Polynomial
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace Freshet.Locks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Party : Type} [Fintype Party] [DecidableEq Party]

theorem eval_eq_sum_fin (P : F[X]) (n : ℕ) (h : P.natDegree < n) (a : F) :
    P.eval a = ∑ l : Fin n, P.coeff l * a ^ (l : ℕ) := by
  rw [eval_eq_sum_range' h, Fin.sum_univ_eq_sum_range (fun l => P.coeff l * a ^ l)]

theorem base_large (x : Party → F) (f : ℕ) (C base : Finset Party) (hs : Sizes x f C base) :
    2 * f + 1 ≤ base.card := by
  have := hs.base; have := hs.parties; omega

theorem fibre_one (x : Party → F) (f : ℕ) (C base : Finset Party) (hs : Sizes x f C base)
    (rows rows' : Party → Fin (f + 1) → F)
    (hat : atCorrupt x C (dealt x base rows') = atCorrupt x C (dealt x base rows)) :
    ∃ φ : Fin (base.card - C.card) → Fin (f + 1 - C.card) → F,
      dealt x base rows' = fun a y => dealt x base rows a y + shift x C φ a y := by
  classical
  have hg : C.card ≤ f := hs.corrupt
  have hT := base_large x f C base hs
  let e : Party → Fin (f + 1) → F := rows' - rows
  have hΔ : ∀ a y, dealt x base e a y = dealt x base rows' a y - dealt x base rows a y := by
    intro a y; simp only [e, dealt, Pi.sub_apply, evalRow_sub, mul_sub, Finset.sum_sub_distrib]
  have hrow : ∀ c ∈ C, ∀ y, dealt x base e (x c) y = 0 := by
    intro c hc y
    have := congrFun (congrArg (fun m => (m ⟨c, hc⟩).1) hat) y
    simp only [atCorrupt] at this
    rw [hΔ, this, sub_self]
  have hcol : ∀ c ∈ C, ∀ a, dealt x base e a (x c) = 0 := by
    intro c hc a
    have := congrFun (congrArg (fun m => (m ⟨c, hc⟩).2) hat) a
    simp only [atCorrupt] at this
    rw [hΔ, this, sub_self]
  -- Each base row of the difference is a multiple of Z.
  have hq : ∀ b ∈ base, ∃ q : F[X], toPoly (e b) = Zp x C * q ∧ q.natDegree ≤ f - C.card := by
    intro b hb
    have hdvd : Zp x C ∣ toPoly (e b) := Zp_dvd x hs.inj C _ fun c hc => by
      rw [eval_toPoly, ← dealt_at_base x hs.inj f base e b hb]; exact hcol c hc (x b)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, hq, ?_⟩
    by_cases hq0 : q = 0
    · simp [hq0]
    · have := natDegree_toPoly (e b)
      rw [hq, natDegree_mul (Zp_ne_zero x C) hq0, natDegree_Zp] at this
      omega
  choose! q hqe hqd using hq
  -- The combination that gives a corrupt row vanishes.
  have hcomb : ∀ c ∈ C, ∑ b ∈ base, Polynomial.C (lag x base b (x c)) * q b = 0 := by
    intro c hc
    have hpoly : ∑ b ∈ base, Polynomial.C (lag x base b (x c)) * toPoly (e b) = 0 := by
      apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (univ : Finset F)
      · refine degree_lt_of_natDegree_le (n := f)
          (natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_C_mul_le _ _).trans (natDegree_toPoly _)) ?_
        rw [card_univ]; have := card_field x f C base hs; omega
      · intro y _
        simp only [eval_finsetSum, eval_mul, eval_C, eval_toPoly]
        exact hrow c hc y
    have : Zp x C * ∑ b ∈ base, Polynomial.C (lag x base b (x c)) * q b = 0 := by
      rw [Finset.mul_sum, ← hpoly]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hqe b hb]; ring
    exact (mul_eq_zero.1 this).resolve_left (Zp_ne_zero x C)
  -- Each coefficient in Y is a multiple of Z(X).
  have hR : ∀ τ : ℕ, ∃ Q : F[X], (∑ b ∈ base, Polynomial.C ((q b).coeff τ) * Lag x base b) = Zp x C * Q ∧
      Q.natDegree ≤ base.card - 1 - C.card := by
    intro τ
    have hdvd : Zp x C ∣ ∑ b ∈ base, Polynomial.C ((q b).coeff τ) * Lag x base b := Zp_dvd x hs.inj C _ fun c hc => by
      have := congrArg (fun P => P.coeff τ) (hcomb c hc)
      simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at this
      simp only [eval_finsetSum, eval_mul, eval_C, eval_Lag]
      rw [← this]
      exact Finset.sum_congr rfl fun b _ => by ring
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨Q, hQ, ?_⟩
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hdeg : (∑ b ∈ base, Polynomial.C ((q b).coeff τ) * Lag x base b).natDegree ≤ base.card - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun b hb => (natDegree_C_mul_le _ _).trans (natDegree_Lag x base b hb)
      rw [hQ, natDegree_mul (Zp_ne_zero x C) hQ0, natDegree_Zp] at hdeg
      omega
  choose Q hQe hQd using hR
  refine ⟨fun l τ => (Q τ).coeff l, ?_⟩
  funext a y
  have h1 : dealt x base rows' a y = dealt x base rows a y + dealt x base e a y := by rw [hΔ]; ring
  rw [h1]
  congr 1
  simp only [shift]
  have hqev : ∀ b ∈ base, (q b).eval y = ∑ τ : Fin (f + 1 - C.card), (q b).coeff τ * y ^ (τ : ℕ) :=
    fun b hb => eval_eq_sum_fin _ _ (by have := hqd b hb; omega) y
  have hQev : ∀ τ : Fin (f + 1 - C.card), (Q τ).eval a = ∑ l : Fin (base.card - C.card), (Q τ).coeff l * a ^ (l : ℕ) :=
    fun τ => eval_eq_sum_fin _ _ (by have := hQd τ; omega) a
  have hRa : ∀ τ : ℕ, ∑ b ∈ base, lag x base b a * (q b).coeff τ = Z x C a * (Q τ).eval a := by
    intro τ
    have := congrArg (fun P => P.eval a) (hQe τ)
    simp only [eval_finsetSum, eval_mul, eval_C, eval_Lag, eval_Zp] at this
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => by ring
  calc dealt x base e a y = ∑ b ∈ base, lag x base b a * ((Zp x C).eval y * (q b).eval y) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← eval_toPoly, hqe b hb, eval_mul]
    _ = Z x C y * ∑ τ : Fin (f + 1 - C.card), y ^ (τ : ℕ) * ∑ b ∈ base, lag x base b a * (q b).coeff τ := by
        rw [eval_Zp, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun b hb => by rw [hqev b hb]]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun b _ => by ring
    _ = Z x C y * ∑ τ : Fin (f + 1 - C.card), y ^ (τ : ℕ) * (Z x C a * (Q τ).eval a) := by
        rw [Finset.sum_congr rfl fun τ _ => by rw [hRa τ]]
    _ = Z x C a * Z x C y * ∑ l : Fin (base.card - C.card), ∑ τ : Fin (f + 1 - C.card),
          (Q τ).coeff l * a ^ (l : ℕ) * y ^ (τ : ℕ) := by
        rw [Finset.sum_congr rfl fun τ _ => by rw [hQev τ]]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => by ring

theorem fibre_two (x : Party → F) (f : ℕ) (C base : Finset Party) (hs : Sizes x f C base)
    (rows : Party → Fin (f + 1) → F) (φ : Fin (base.card - C.card) → Fin (f + 1 - C.card) → F) :
    ∃ rows' : Party → Fin (f + 1) → F, dealt x base rows' = fun a y => dealt x base rows a y + shift x C φ a y := by
  classical
  have hg : C.card ≤ f := hs.corrupt
  have hT := base_large x f C base hs
  let S : Party → F[X] := fun b => ∑ τ : Fin (f + 1 - C.card),
    Polynomial.C (∑ l : Fin (base.card - C.card), φ l τ * x b ^ (l : ℕ)) * X ^ (τ : ℕ)
  have hSd : ∀ b, (S b).natDegree ≤ f - C.card := by
    intro b
    refine natDegree_sum_le_of_forall_le _ _ fun τ _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]; have := τ.isLt; omega
  let RP : Party → F[X] := fun b => toPoly (rows b) + Polynomial.C (Z x C (x b)) * (Zp x C * S b)
  have hRP : ∀ b, (RP b).natDegree ≤ f := by
    intro b
    refine (natDegree_add_le _ _).trans (max_le (natDegree_toPoly _) ?_)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
    rw [natDegree_Zp]; have := hSd b; omega
  refine ⟨fun b τ => (RP b).coeff τ, ?_⟩
  funext a y
  have hev : ∀ b, evalRow (fun τ : Fin (f + 1) => (RP b).coeff τ) y = (RP b).eval y := by
    intro b; rw [eval_eq_sum_fin (RP b) (f + 1) (by have := hRP b; omega)]; rfl
  have hrep : ∀ l : Fin (base.card - C.card),
      ∑ b ∈ base, lag x base b a * (Z x C (x b) * x b ^ (l : ℕ)) = Z x C a * a ^ (l : ℕ) := by
    intro l
    have hdeg : (Zp x C * X ^ (l : ℕ)).natDegree < base.card := by
      rw [natDegree_mul (Zp_ne_zero x C) (pow_ne_zero _ X_ne_zero), natDegree_Zp, natDegree_X_pow]
      have := l.isLt; omega
    have := lag_reproduces x hs.inj base (Zp x C * X ^ (l : ℕ)) hdeg a
    simpa [eval_mul, eval_Zp, eval_pow, eval_X] using this
  simp only [dealt, hev, RP, eval_add, eval_mul, eval_C, eval_toPoly, eval_Zp, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [shift, S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  calc ∑ b ∈ base, lag x base b a * (Z x C (x b) * (Z x C y *
          ∑ τ : Fin (f + 1 - C.card), (∑ l : Fin (base.card - C.card), φ l τ * x b ^ (l : ℕ)) * y ^ (τ : ℕ)))
      = ∑ b ∈ base, ∑ l : Fin (base.card - C.card), ∑ τ : Fin (f + 1 - C.card),
          (lag x base b a * (Z x C (x b) * x b ^ (l : ℕ))) * (φ l τ * y ^ (τ : ℕ) * Z x C y) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => by ring
    _ = ∑ l : Fin (base.card - C.card), ∑ τ : Fin (f + 1 - C.card),
          (∑ b ∈ base, lag x base b a * (Z x C (x b) * x b ^ (l : ℕ))) * (φ l τ * y ^ (τ : ℕ) * Z x C y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => by rw [Finset.sum_mul]
    _ = Z x C a * Z x C y * ∑ l : Fin (base.card - C.card), ∑ τ : Fin (f + 1 - C.card),
          φ l τ * a ^ (l : ℕ) * y ^ (τ : ℕ) := by
        simp only [hrep, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => by ring

theorem fibre_core : Fibre (F := F) (Party := Party) := by
  intro x f C base hs rows
  exact ⟨fun rows' hat => fibre_one x f C base hs rows rows' hat, fun φ => fibre_two x f C base hs rows φ⟩

end Freshet.Locks
