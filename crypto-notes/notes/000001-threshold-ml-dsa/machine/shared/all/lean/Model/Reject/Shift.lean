import Model.Reject.Pieces3
import Model.Reject.Pieces4
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def Am (n m : Nat) : (Nat → ℝ) → ℝ := poly 1 n m (evenI n)

def Share (n : Nat) (K : Nat → ℝ) : Prop :=
  ∀ m (π : Nat → Nat), (∀ i, π i ≤ 1) → sumVec n m (parI n π) ≤ K m * (n : ℝ) ^ m

namespace ShiftAux
open PiecesAux

theorem hat_congr {k : Nat} {A A' : Nat → Nat → ℝ} (h : ∀ i t, t < k → A i t = A' i t) (w : List Nat) :
    ∀ φ, hat k A φ w = hat k A' φ w := by
  induction w with
  | nil => intro φ; rfl
  | cons i w ih =>
    intro φ
    show hat k A (contr k (A i) φ) w = hat k A' (contr k (A' i) φ) w
    rw [ih]
    congr 1; funext u
    exact sumTo_congr (fun t ht => by rw [h i t ht])

theorem hat_const (s : ℝ) (w : List Nat) :
    ∀ φ, hat 1 (fun _ _ => s) φ w = s ^ w.length * φ (List.replicate w.length 0) := by
  induction w with
  | nil => intro φ; show φ [] = s ^ 0 * φ []; rw [Semiring.pow_zero, Semiring.one_mul]
  | cons i w ih =>
    intro φ
    show hat 1 _ (contr 1 _ φ) w = _
    rw [ih, List.length_cons, Semiring.pow_succ, List.replicate_succ]
    unfold contr
    rw [sumTo_succ, sumTo_zero]; grind

theorem prod_pow_count (n : Nat) (s : ℝ) {w : List Nat} (hw : ∀ i ∈ w, i < n) :
    prodTo n (fun i => s ^ w.count i) = s ^ w.length := by
  have a := hat_sign n 1 (fun _ _ => 1) (fun _ => s) (fun _ => 1) hw
  rw [hat_const, hat_const, Semiring.one_pow] at a
  simp only [Semiring.mul_one] at a
  exact a.symm

theorem even_pow_eq {u s : ℝ} (h : u * u = s * s) (d : Nat) : iv (d % 2 = 0) * u ^ d = iv (d % 2 = 0) * s ^ d := by
  by_cases e : d % 2 = 0
  · rw [show d = 2 * (d / 2) by omega, Noise.pow_mul', Noise.pow_mul', Semiring.pow_two, Semiring.pow_two, h]
  · rw [iv_false e, Semiring.zero_mul, Semiring.zero_mul]

theorem inv_sqrt_sq {n : Nat} (hn : 0 < n) : 1 / sqrt (n : ℝ) * (1 / sqrt (n : ℝ)) = 1 / (n : ℝ) := by
  have p : (0 : ℝ) < (n : ℝ) := Noise.cast_pos hn
  have a := (sqrt_spec (Std.le_of_lt p)).2
  have b := sqrt_pos p
  generalize sqrt (n : ℝ) = s at *
  generalize (n : ℝ) = N at *
  subst a
  grind

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ, choose_zero, ih]; omega

noncomputable def dprod (a : Nat → ℝ) : List Nat → ℝ
  | [] => 1
  | i :: w => a i * dprod a w

theorem dprod_append (a : Nat → ℝ) (u w : List Nat) : dprod a (u ++ w) = dprod a u * dprod a w := by
  induction u with
  | nil => show dprod a w = 1 * dprod a w; rw [Semiring.one_mul]
  | cons i u ih => show a i * dprod a (u ++ w) = a i * dprod a u * _; rw [ih, Semiring.mul_assoc]

theorem sym_dprod (a : Nat → ℝ) : Sym (dprod a) := fun u u' h => by
  induction h with
  | nil => rfl
  | cons i _ ih => show a i * _ = a i * _; rw [ih]
  | swap i j l => show a j * (a i * _) = a i * (a j * _); grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem dprod_nonneg {a : Nat → ℝ} (h : ∀ i, 0 ≤ a i) (w : List Nat) : 0 ≤ dprod a w := by
  induction w with
  | nil => show (0 : ℝ) ≤ 1; grind
  | cons i w ih => exact mul_nonneg' (h i) ih

theorem ab_dprod (a : Nat → ℝ) (w : List Nat) : ab (dprod a w) = dprod (fun i => ab (a i)) w := by
  induction w with
  | nil => exact ab_of_nonneg (show (0 : ℝ) ≤ 1 by grind)
  | cons i w ih => show ab (a i * _) = ab (a i) * _; rw [ab_mul, ih]

theorem sym_contrPow (n : Nat) (a : Nat → ℝ) {φ : List Nat → ℝ} (h : Sym φ) (r : Nat) : Sym (contrPow n a r φ) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.contr n a

theorem contrPow_eq (n : Nat) (a : Nat → ℝ) {φ : List Nat → ℝ} (h : Sym φ) (r : Nat) :
    ∀ w, contrPow n a r φ w = sumVec n r (fun u => dprod a u * φ (u ++ w)) := by
  induction r with
  | zero => intro w; show φ w = 1 * φ w; rw [Semiring.one_mul]
  | succ r ih =>
    intro w
    rw [sumVec_succ]
    show sumTo n (fun j => a j * contrPow n a r φ (j :: w)) = _
    apply sumTo_congr; intro j _
    rw [ih, ← sumVec_mul_left]
    exact sumVec_congr (fun u _ _ => by
      rw [h _ _ List.perm_middle]
      exact (Semiring.mul_assoc _ _ _).symm)

theorem parI_nonneg (n : Nat) (π : Nat → Nat) (w : List Nat) : 0 ≤ parI n π w := by
  rcases parI_01 n π w with e | e <;> rw [e] <;> grind

theorem even_append (n : Nat) (u w : List Nat) : evenI n (u ++ w) = parI n (fun i => u.count i % 2) w := by
  unfold evenI parI
  apply prodTo_congr; intro i _
  show iv ((u ++ w).count i % 2 = 0) = iv (w.count i % 2 = u.count i % 2)
  rw [List.count_append]
  by_cases e : w.count i % 2 = u.count i % 2
  · rw [iv_true e, iv_true (by omega)]
  · rw [iv_false e, iv_false (by omega)]

theorem even_pair (n : Nat) (u u' w : List Nat) :
    evenI n (u ++ w) * evenI n (u' ++ w) = evenI n (u ++ u') * evenI n (u ++ w) := by
  unfold evenI parI
  rw [← prodTo_mul, ← prodTo_mul]
  apply prodTo_congr; intro i _
  show iv ((u ++ w).count i % 2 = 0) * iv ((u' ++ w).count i % 2 = 0)
    = iv ((u ++ u').count i % 2 = 0) * iv ((u ++ w).count i % 2 = 0)
  rw [List.count_append, List.count_append, List.count_append]
  by_cases e : (u.count i + w.count i) % 2 = 0
  · by_cases e' : (u'.count i + w.count i) % 2 = 0
    · rw [iv_true e, iv_true e', iv_true (by omega)]
    · rw [iv_false e', iv_false (show ¬ (u.count i + u'.count i) % 2 = 0 by omega)]; grind
  · rw [iv_false e]; grind

theorem even_sum_le (n : Nat) {a : Nat → ℝ} (h0 : ∀ i, 0 ≤ a i) {D : ℝ} (hD : sumTo n (fun i => a i * a i) ≤ D) (r : Nat) :
    sumVec n (r + r) (fun w => dprod a w * evenI n w) ≤ (dfact r : ℝ) * D ^ r := by
  have D0 : 0 ≤ D := Std.le_trans (sumTo_nonneg (fun i _ => sq_nn _)) hD
  induction r with
  | zero =>
    show 1 * parI n (fun _ => 0) [] ≤ ((1 : Nat) : ℝ) * D ^ 0
    rw [Noise.cast_one, Semiring.pow_zero]
    rcases parI_01 n (fun _ => 0) [] with e | e <;> rw [e] <;> grind
  | succ r ih =>
    have S0 : 0 ≤ sumVec n (r + r) (fun w => dprod a w * evenI n w) :=
      sumVec_nonneg (fun w => mul_nonneg' (dprod_nonneg h0 w) (parI_nonneg n _ w))
    rw [show r + 1 + (r + 1) = (r + r + 1) + 1 by omega, sumVec_succ]
    have s1 : ∀ i, i < n → sumVec n (r + r + 1) (fun w => dprod a (i :: w) * evenI n (i :: w))
        ≤ a i * a i * ((((r + r : Nat) : ℝ) + 1) * sumVec n (r + r) (fun w => dprod a w * evenI n w)) := fun i hi => by
      have sy : Sym (fun w => dprod a w * evenI n (w.erase i)) :=
        (sym_dprod a).mul (fun u u' p => sym_even n _ _ (p.erase i))
      have c := sum_count hi (r + r) sy
      have e : sumVec n (r + r) (fun w => dprod a (i :: w) * evenI n ((i :: w).erase i))
          = a i * sumVec n (r + r) (fun w => dprod a w * evenI n w) := by
        rw [← sumVec_mul_left]
        exact sumVec_congr (fun w _ _ => by rw [List.erase_cons_head]; exact Semiring.mul_assoc _ _ _)
      rw [e] at c
      have b : sumVec n (r + r + 1) (fun w => dprod a (i :: w) * evenI n (i :: w))
          ≤ sumVec n (r + r + 1) (fun w => a i * ((w.count i : ℝ) * (dprod a w * evenI n (w.erase i)))) :=
        sumVec_le (fun w _ _ => by
          have := mul_le_left (mul_nonneg' (h0 i) (dprod_nonneg h0 w)) (evenI_cons_le hi w)
          show a i * dprod a w * _ ≤ _
          grind)
      rw [sumVec_mul_left, c] at b
      grind
    refine Std.le_trans (sumTo_le s1) ?_
    rw [sumTo_mul_right]
    have c0 : (0 : ℝ) ≤ ((r + r : Nat) : ℝ) + 1 := by have := Noise.cast_nonneg (K := ℝ) (r + r); grind
    have t := Noise.mul_le_mul4 (sumTo_nonneg (fun i _ => sq_nn (a i))) hD (mul_nonneg' c0 S0) (mul_le_left c0 ih)
    refine Std.le_trans t (Std.le_of_eq ?_)
    show _ = (((2 * r + 1) * dfact r : Nat) : ℝ) * D ^ (r + 1)
    rw [Noise.cast_mul, show 2 * r + 1 = r + r + 1 by omega, Noise.cast_add (r + r), Noise.cast_one, Semiring.pow_succ]
    grind

theorem nsq_contrPow_le {n : Nat} {K : Nat → ℝ} (hK : Share n K) (δ : Nat → ℝ) {D : ℝ}
    (hD : sumTo n (fun i => δ i * δ i) ≤ D) (m r : Nat) :
    nsq n m (contrPow n δ r (evenI n)) ≤ K m * (n : ℝ) ^ m * ((dfact r : ℝ) * D ^ r) := by
  have K0 : 0 ≤ K m * (n : ℝ) ^ m :=
    Std.le_trans (sumVec_nonneg (parI_nonneg n _)) (hK m (fun _ => 0) (fun _ => Nat.zero_le _))
  have e : nsq n m (contrPow n δ r (evenI n)) = sumVec n r (fun u => sumVec n r (fun u' =>
      dprod δ (u ++ u') * evenI n (u ++ u') * sumVec n m (parI n (fun i => u.count i % 2)))) := by
    unfold nsq
    rw [sumVec_congr (G := fun w => sumVec n r (fun u => sumVec n r (fun u' =>
      dprod δ (u ++ u') * evenI n (u ++ u') * parI n (fun i => u.count i % 2) w))) (fun w _ _ => by
        rw [contrPow_eq n δ (sym_even n), ← lin_mul_right (lin_sumVec' n r)]
        exact sumVec_congr (fun u _ _ => by
          rw [← sumVec_mul_left]
          exact sumVec_congr (fun u' _ _ => by
            have := even_pair n u u' w
            rw [dprod_append, ← even_append]
            grind))), sumVec_comm]
    exact sumVec_congr (fun u _ _ => by
      rw [sumVec_comm]
      exact sumVec_congr (fun u' _ _ => sumVec_mul_left _ _ _ _))
  have b := even_sum_le n (a := fun i => ab (δ i)) (fun i => ab_nonneg _)
    (by rw [sumTo_congr (fun i _ => ab_sq (δ i))]; exact hD) r
  rw [e]
  refine Std.le_trans ?_ (mul_le_left K0 b)
  rw [sumVec_append, ← sumVec_mul_left]
  apply sumVec_le; intro u _ _
  rw [← sumVec_mul_left]
  apply sumVec_le; intro u' _ _
  have p := hK m (fun i => u.count i % 2) (fun i => by omega)
  have p0 : 0 ≤ sumVec n m (parI n (fun i => u.count i % 2)) := sumVec_nonneg (parI_nonneg n _)
  have q0 : 0 ≤ evenI n (u ++ u') := parI_nonneg n _ _
  have d := (le_ab (dprod δ (u ++ u'))).1
  have d0 := ab_nonneg (dprod δ (u ++ u'))
  rw [← ab_dprod]
  have t1 := mul_le_right (mul_nonneg' q0 p0) d
  have t2 := mul_le_left (mul_nonneg' d0 q0) p
  generalize K m * (n : ℝ) ^ m = KK at *
  grind

end ShiftAux
open PiecesAux ShiftAux

theorem piece_one {n : Nat} {U : Nat → Nat → ℝ} (h : Hada n U) (c : Nat → ℝ) (r : Nat) (y : Nat → ℝ) :
    piece n U c 1 (2 * r) y = (n : ℝ) * (c (2 * r) / (fact (2 * r) : ℝ)) * (1 / (n : ℝ)) ^ r * Am n (2 * r) y := by
  have hs := inv_sqrt_sq h.1
  have hn : (0 : ℝ) < (n : ℝ) := Noise.cast_pos h.1
  rw [piece_eq h, sumSub_congr (G := fun _ => c (2 * r) / (fact (2 * r) : ℝ) * (1 / (n : ℝ)) ^ r * Am n (2 * r) y),
    sumSub_const, choose_one]
  · grind
  · intro J hJ
    unfold Am
    rw [← poly_smul]
    refine poly_congr 1 n (2 * r) (fun w hw hl => ?_) (fun _ _ => rfl)
    have hj := getD_lt hJ (show 0 < 1 by omega)
    rw [hat_congr (A' := fun i _ => U i (J.getD 0 0) * 1) (fun i t ht => by
        rw [show t = 0 by omega, Semiring.mul_one]; rfl),
      hat_sign n 1 (fun _ _ => 1) (fun i => U i (J.getD 0 0)) _ hl, hat_const, Semiring.one_pow, Semiring.one_mul]
    have e1 : evenI n w * prodTo n (fun i => U i (J.getD 0 0) ^ w.count i)
        = evenI n w * prodTo n (fun i => (1 / sqrt (n : ℝ)) ^ w.count i) := by
      unfold evenI parI
      rw [← prodTo_mul, ← prodTo_mul]
      exact prodTo_congr (fun i hi => even_pow_eq (by
        have := h.2.2 i _ hi hj
        rw [hs]
        generalize U i (J.getD 0 0) = u at *
        generalize (n : ℝ) = N at *
        grind) _)
    have e2 : phi c 1 (List.replicate w.length 0) = c (2 * r) / (fact (2 * r) : ℝ) := by
      unfold phi
      rw [prodTo_succ, prodTo_zero, Semiring.one_mul, List.count_replicate_self, List.length_replicate, hw]
    rw [← Semiring.mul_assoc, e1, e2, prod_pow_count n _ hl, hw, Noise.pow_mul', Semiring.pow_two, hs]
    grind

theorem normEv_shift {n : Nat} (g : GSeq) {K : Nat → ℝ} (hK : Share n K) (m : Nat) (δ : Nat → ℝ) {D : ℝ}
    (hD : sumTo n (fun i => δ i * δ i) ≤ D) (b : Nat → ℝ) (hb0 : ∀ r, 0 ≤ b r)
    (hb : ∀ r, r < m → (fact (m - (r + 1)) : ℝ) * (K (m - (r + 1)) * (n : ℝ) ^ (m - (r + 1))) * ((dfact (r + 1) : ℝ) * D ^ (r + 1))
      ≤ b r * b r) :
    NormEv g n 1 (fun _ y => Am n m (fun i => y i + δ i) - Am n m y) (sumTo m (fun r => (choose m (r + 1) : ℝ) * b r)) := by
  refine (normEv_sumTo (by decide) m
    (F := fun r _ y => (choose m (r + 1) : ℝ) * poly 1 n (m - (r + 1)) (contrPow n δ (r + 1) (evenI n)) y)
    (fun r _ => mul_nonneg' (Noise.cast_nonneg _) (hb0 r)) (fun r hr => ?_)).congr (fun _ y => ?_)
  · have sy := sym_contrPow n δ (sym_even n) (r + 1)
    have l := g.lim_two n (m - (r + 1)) (m - (r + 1)) (contrPow n δ (r + 1) (evenI n)) sy
    rw [if_pos rfl] at l
    have nb : NormEv g n 1 (fun _ => poly 1 n (m - (r + 1)) (contrPow n δ (r + 1) (evenI n))) (b r) :=
      normEv_of_lim (by decide) (hb0 r) (by simp only [sq_eq]; exact l) (by
        rw [sq_eq]
        refine Std.le_trans ?_ (hb r hr)
        rw [Semiring.mul_assoc]
        exact mul_le_left (Noise.cast_nonneg _) (nsq_contrPow_le hK δ hD _ _))
    have := nb.smul (by decide) (hb0 r) (choose m (r + 1) : ℝ)
    rwa [ab_of_nonneg (Noise.cast_nonneg _)] at this
  · unfold Am
    rw [poly_shift 1 n m (sym_even n), sumTo_succ', choose_zero, Noise.cast_one]
    show _ = 1 * poly 1 n m (evenI n) y + _ - _
    grind

end Rej
