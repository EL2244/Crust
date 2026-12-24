import MoulinTracked.Proof.Lines35.LibLinesA
import MoulinTracked.Proof.Signs.MhC
open MoulinTracked.Proof.Signs

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma sum_push {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (c : Ω → Λ) (T : Λ → Ω ≃ Ω) (op : Λ → Λ ≃ Λ)
    (h : ∀ l ω, c (T l ω) = op (c ω) l) (F : Λ → ℝ) :
    (Fintype.card Λ : ℝ) * ∑ ω, F (c ω) = Fintype.card Ω * ∑ l, F l := by
  calc (Fintype.card Λ : ℝ) * ∑ ω, F (c ω) = ∑ l : Λ, ∑ ω, F (c (T l ω)) := by
        rw [sum_congr rfl fun l _ => (T l).sum_comp fun ω => F (c ω), sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ ω : Ω, ∑ l, F l := by
        rw [sum_comm]; exact sum_congr rfl fun ω _ => by simp only [h]; exact (op (c ω)).sum_comp F
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

def flipS (Z : Pt → Bool) (E E' : ι → Bool) : Sec ι Pt ≃ Sec ι Pt :=
  Function.Involutive.toPerm
    (fun ξ => (fun p => xor (ξ.1 p) (Z p), fun i => xor (ξ.2.1 i) (E i), fun i => xor (ξ.2.2.1 i) (E' i), ξ.2.2.2))
    fun ξ => by simp

def xorL (ω : LCoin XS) : LCoin XS ≃ LCoin XS :=
  Function.Involutive.toPerm
    (fun l => (fun x => xor (ω.1 x) (l.1 x), xor ω.2.1 l.2.1, xor ω.2.2 l.2.2)) fun l => by simp

theorem sum_t_line (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) (a : ι) (ha : Function.Injective (G.pt a))
    (f : ℝ → ℝ) : (Fintype.card (LCoin XS) : ℝ) * ∑ ξ : Sec ι Pt, f (G.t A ξ a) =
      Fintype.card (Sec ι Pt) * ∑ ω : LCoin XS, f (G.tl a ω) := by
  simp only [t_eq_tl]
  refine sum_push (fun ξ : Sec ι Pt => ((G.bB A ξ.1 a, ξ.2.1 a, ξ.2.2.1 a) : LCoin XS))
    (fun l => flipS (fun p => decide (∃ x, G.pt a x = p ∧ l.1 x = true)) (fun _ => l.2.1) fun _ => l.2.2)
    xorL (fun l ξ => ?_) fun ω => f (G.tl a ω)
  refine Prod.ext (funext fun x => ?_) rfl
  have e : decide (∃ y, G.pt a y = G.pt a x ∧ l.1 y = true) = l.1 x := by
    cases hx : l.1 x
    · exact decide_eq_false fun ⟨y, h1, h2⟩ => by rw [ha h1, hx] at h2; exact absurd h2 (by simp)
    · exact decide_eq_true ⟨x, rfl, hx⟩
  show (A a x == xor (ξ.1 (G.pt a x)) (decide (∃ y, G.pt a y = G.pt a x ∧ l.1 y = true))) =
    xor (A a x == ξ.1 (G.pt a x)) (l.1 x)
  rw [e]
  cases A a x <;> cases ξ.1 (G.pt a x) <;> cases l.1 x <;> rfl

lemma sgn_xor {α : Type} (s Z : α → Bool) (p : α) :
    sgn (fun q => xor (s q) (Z q)) p = if Z p then -sgn s p else sgn s p := by
  show (if xor (s p) (Z p) = true then (1 : ℝ) else -1) = if Z p = true then -(if s p = true then (1 : ℝ) else -1)
    else (if s p = true then 1 else -1)
  cases s p <;> cases Z p <;> simp

lemma t_flip (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) (Z : Pt → Bool) (E E' : ι → Bool) (ξ : Sec ι Pt)
    (a : ι) : G.t A (flipS Z E E' ξ) a =
    ((40 * (if E a then -sgn ξ.2.1 a else sgn ξ.2.1 a) + ∑ x : Fin XS, if x.val < G.low then
        sgn (A a) x * (if Z (G.pt a x) then -sgn ξ.1 (G.pt a x) else sgn ξ.1 (G.pt a x)) else 0) / G.h) *
      (21 * (if E' a then -sgn ξ.2.2.1 a else sgn ξ.2.2.1 a) + ∑ x : Fin XS, if x.val < G.low then 0 else
        (G.w a x : ℝ) * sgn (A a) x *
          (if Z (G.pt a x) then -sgn ξ.1 (G.pt a x) else sgn ξ.1 (G.pt a x))) := by
  simp only [← sgn_xor]
  rfl

lemma sum_zero_of_flip {Ω : Type} [Fintype Ω] (e : Ω ≃ Ω) (F : Ω → ℝ) (h : ∀ ω, F (e ω) = -F ω) :
    ∑ ω, F ω = 0 := by
  have := e.sum_comp F
  simp only [h, sum_neg_distrib] at this
  linarith

theorem cross_low (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) {a b : ι} (hab : a ≠ b)
    (ha : Function.Injective (G.pt a)) (hm : ∀ x y, x.val < G.low → G.pt a x ≠ G.pt b y) :
    ∑ ξ : Sec ι Pt, G.t A ξ a * G.t A ξ b = 0 := by
  set Z : Pt → Bool := fun p => decide (∃ x : Fin XS, x.val < G.low ∧ G.pt a x = p) with hZ
  have Za : ∀ x, Z (G.pt a x) = decide (x.val < G.low) := fun x =>
    decide_eq_decide.2 ⟨fun ⟨y, h1, h2⟩ => ha h2 ▸ h1, fun h => ⟨x, h, rfl⟩⟩
  have Zb : ∀ y, Z (G.pt b y) = false := fun y => decide_eq_false fun ⟨x, h1, h2⟩ => hm x y h1 h2
  refine sum_zero_of_flip (flipS Z (fun i => decide (i = a)) fun _ => false) _ fun ξ => ?_
  have e1 : G.t A (flipS Z (fun i => decide (i = a)) (fun _ => false) ξ) a = -G.t A ξ a := by
    have s1 : (∑ x : Fin XS, if x.val < G.low then sgn (A a) x *
        (if Z (G.pt a x) then -sgn ξ.1 (G.pt a x) else sgn ξ.1 (G.pt a x)) else 0) =
        -∑ x : Fin XS, if x.val < G.low then sgn (A a) x * sgn ξ.1 (G.pt a x) else 0 := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by by_cases hx : x.val < G.low <;> simp [hx, Za]
    have s2 : (∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * sgn (A a) x *
        (if Z (G.pt a x) then -sgn ξ.1 (G.pt a x) else sgn ξ.1 (G.pt a x))) =
        ∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * sgn (A a) x * sgn ξ.1 (G.pt a x) :=
      sum_congr rfl fun x _ => by by_cases hx : x.val < G.low <;> simp [hx, Za]
    rw [t_flip, s1, s2]
    simp only [PLines.t, decide_true, if_true, Bool.false_eq_true, if_false]
    ring
  have e2 : G.t A (flipS Z (fun i => decide (i = a)) (fun _ => false) ξ) b = G.t A ξ b := by
    rw [t_flip]
    simp only [PLines.t, Zb, hab.symm, decide_false, Bool.false_eq_true, if_false]
  rw [e1, e2, neg_mul]

theorem cross_high (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) {a b : ι} (hab : a ≠ b)
    (ha : Function.Injective (G.pt a)) (hm : ∀ x y, ¬ x.val < G.low → G.pt a x ≠ G.pt b y) :
    ∑ ξ : Sec ι Pt, G.t A ξ a * G.t A ξ b = 0 := by
  set Z : Pt → Bool := fun p => decide (∃ x : Fin XS, ¬ x.val < G.low ∧ G.pt a x = p) with hZ
  have Za : ∀ x, Z (G.pt a x) = decide (¬ x.val < G.low) := fun x =>
    decide_eq_decide.2 ⟨fun ⟨y, h1, h2⟩ => ha h2 ▸ h1, fun h => ⟨x, h, rfl⟩⟩
  have Zb : ∀ y, Z (G.pt b y) = false := fun y => decide_eq_false fun ⟨x, h1, h2⟩ => hm x y h1 h2
  refine sum_zero_of_flip (flipS Z (fun _ => false) fun i => decide (i = a)) _ fun ξ => ?_
  have e1 : G.t A (flipS Z (fun _ => false) (fun i => decide (i = a)) ξ) a = -G.t A ξ a := by
    have s1 : (∑ x : Fin XS, if x.val < G.low then sgn (A a) x *
        (if Z (G.pt a x) then -sgn ξ.1 (G.pt a x) else sgn ξ.1 (G.pt a x)) else 0) =
        ∑ x : Fin XS, if x.val < G.low then sgn (A a) x * sgn ξ.1 (G.pt a x) else 0 :=
      sum_congr rfl fun x _ => by by_cases hx : x.val < G.low <;> simp [hx, Za]
    have s2 : (∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * sgn (A a) x *
        (if Z (G.pt a x) then -sgn ξ.1 (G.pt a x) else sgn ξ.1 (G.pt a x))) =
        -∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * sgn (A a) x * sgn ξ.1 (G.pt a x) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by by_cases hx : x.val < G.low <;> simp [hx, Za]
    rw [t_flip, s1, s2]
    simp only [PLines.t, decide_true, if_true, Bool.false_eq_true, if_false]
    ring
  have e2 : G.t A (flipS Z (fun _ => false) (fun i => decide (i = a)) ξ) b = G.t A ξ b := by
    rw [t_flip]
    simp only [PLines.t, Zb, hab.symm, decide_false, Bool.false_eq_true, if_false]
  rw [e1, e2, neg_mul]

theorem he2_zero (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) {ρ : ℝ} (hρ : ρ ≠ 0)
    (A : ι → Fin XS → Bool)
    (hv : ∀ a, ∑ ξ : Sec ι Pt, (G.t A ξ a / G.σt) ^ 2 = Fintype.card (Sec ι Pt))
    (hc : ∀ a b, a ≠ b → ∑ ξ : Sec ι Pt, G.t A ξ a * G.t A ξ b = 0) (i : ι) :
    (G.src U ρ A).Ex (fun x => He 2 (x i / ρ)) = 0 := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hrow : ∑ a, U i a * U i a = 1 := by
    have := congrFun (congrFun hU' i) i
    simpa [Matrix.mul_apply] using this
  have he : ∀ y : ℝ, He 2 y = y ^ 2 - 1 := fun y => by
    simp [He, Polynomial.hermite_succ]; ring
  have e : ∀ ξ : Sec ι Pt, ((G.src U ρ A).x ξ i / ρ) ^ 2 =
      ∑ a, ∑ b, U i a * U i b * (G.t A ξ a / G.σt * (G.t A ξ b / G.σt)) := fun ξ => by
    show (ρ * (sgn ξ.2.2.2 i * ∑ a, U i a * (G.t A ξ a / G.σt)) / ρ) ^ 2 = _
    rw [mul_div_cancel_left₀ _ hρ, mul_pow, show sgn ξ.2.2.2 i ^ 2 = 1 by unfold sgn; split <;> norm_num,
      one_mul, pow_two, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hs : ∑ ξ : Sec ι Pt, ((G.src U ρ A).x ξ i / ρ) ^ 2 = Fintype.card (Sec ι Pt) := by
    simp only [e]
    rw [sum_comm]
    have : ∀ a, ∑ ξ : Sec ι Pt, ∑ b, U i a * U i b * (G.t A ξ a / G.σt * (G.t A ξ b / G.σt)) =
        U i a * U i a * Fintype.card (Sec ι Pt) := fun a => by
      rw [sum_comm, sum_eq_single a (fun b _ hb => ?_) (by simp), ← mul_sum, ← hv a]
      · simp only [pow_two]
      · rw [← mul_sum]
        have : ∑ ξ : Sec ι Pt, G.t A ξ a / G.σt * (G.t A ξ b / G.σt) =
            (∑ ξ : Sec ι Pt, G.t A ξ a * G.t A ξ b) / G.σt / G.σt := by
          rw [sum_div, sum_div]; exact sum_congr rfl fun ξ _ => by ring
        rw [this, hc a b hb.symm]; simp
    simp only [this]
    rw [← sum_mul, hrow, one_mul]
  have hN : (Fintype.card (Sec ι Pt) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  show ∑ ξ : Sec ι Pt, 1 / (Fintype.card (Sec ι Pt) : ℝ) * He 2 ((G.src U ρ A).x ξ i / ρ) = 0
  simp only [he]
  rw [← mul_sum, sum_sub_distrib, hs]; simp

variable {Ξ : Type} [Fintype Ξ]

theorem projK_odd {S : Src Ξ ι} (hS : Signs.Sym S) (ρ : ℝ) {K : ℕ} (hK : Odd K) : projK S ρ K = 0 := by
  ext n
  rw [projK_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hn
  · obtain ⟨i, hi⟩ : ∃ i, Odd (n i) := by
      by_contra hc
      push Not at hc
      have : Even (∑ i, n i) := even_sum _ fun i _ => Nat.not_odd_iff_even.1 (hc i)
      rw [hn] at this
      exact (Nat.not_even_iff_odd.2 hK) this
    rw [ex_odd hS ρ n i hi]; simp
  · rfl

theorem projK_two {S : Src Ξ ι} (hS : Signs.Sym S) (ρ : ℝ) (h2 : ∀ i, S.Ex (fun x => He 2 (x i / ρ)) = 0) :
    projK S ρ 2 = 0 := by
  ext n
  rw [projK_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hn
  · by_cases ho : ∃ i, Odd (n i)
    · obtain ⟨i, hi⟩ := ho
      rw [ex_odd hS ρ n i hi]; simp
    · push Not at ho
      obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, n i ≠ 0 := exists_ne_zero_of_sum_ne_zero (by rw [hn]; norm_num)
      have hsplit := Finset.add_sum_erase univ (fun j => n j) (mem_univ i)
      have hev := Nat.not_odd_iff_even.1 (ho i)
      have hi2 : n i = 2 := by obtain ⟨r, hr⟩ := hev; omega
      have h0 : ∀ j, j ≠ i → n j = 0 := fun j hj => by
        have : n j ≤ ∑ k ∈ univ.erase i, n k :=
          single_le_sum (f := fun k => n k) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hj, mem_univ _⟩)
        omega
      have e : (fun x : ι → ℝ => ∏ j, He (n j) (x j / ρ)) = fun x => He 2 (x i / ρ) := funext fun x => by
        rw [prod_eq_single i (fun j _ hj => by rw [h0 j hj]; simp [He]) (by simp), hi2]
      rw [e, h2 i]; simp
  · rfl

end MoulinTracked.Proof.Signs35
