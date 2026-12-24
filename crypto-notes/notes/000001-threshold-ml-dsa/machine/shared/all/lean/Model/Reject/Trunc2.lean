import Model.Reject.Trunc1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace TruncAux
open MehAux (fact_pos')

noncomputable def tn (hc : Nat → Nat → ℝ) (n : Nat) (w : List Nat) : ℝ :=
  prodTo n (fun j => hc j (w.count j)) / (fact w.length : ℝ)
noncomputable def PP (v : ℝ) (hc : Nat → Nat → ℝ) (M n : Nat) (V : Nat → ℝ) : ℝ :=
  prodTo n (fun j => sumTo (M + 1) (fun d => hc j d * He v d (V j) / (fact d : ℝ)))

theorem sym_tn (hc : Nat → Nat → ℝ) (n : Nat) : Sym (tn hc n) := fun u u' h => by
  unfold tn; rw [h.length_eq]; congr 1
  exact prodTo_congr (fun j _ => by rw [h.count_eq])

theorem cancel_fact {m : Nat} {a b : ℝ} (h : (fact m : ℝ) * a = (fact m : ℝ) * b) : a = b :=
  Std.le_antisymm (Noise.le_of_mul_le (fact_pos' m) (by rw [h]; exact Std.le_refl _))
    (Noise.le_of_mul_le (fact_pos' m) (by rw [h]; exact Std.le_refl _))

theorem PP_eq (v : ℝ) {hc : Nat → Nat → ℝ} {M : Nat} (h : ∀ j d, M < d → hc j d = 0) (n : Nat) (V : Nat → ℝ) :
    PP v hc M n V = sumTo (n * M + 1) (fun m => poly v n m (tn hc n) V) := by
  rw [PP, prod_eq_sum_cv (fun j d => hc j d * He v d (V j)) M n (fun j d hd => by rw [h j d hd, Semiring.zero_mul])]
  refine sumTo_congr (fun m _ => cancel_fact (m := m) ?_)
  rw [← words_eq_cv, poly, ← sumVec_mul_left]
  refine sumVec_congr (fun w hw _ => ?_)
  have p := fact_pos' m
  rw [prodTo_mul, tn, W, hw]
  generalize (fact m : ℝ) = F at *
  have : F ≠ 0 := by grind
  grind

theorem nsq_tn {hc : Nat → Nat → ℝ} {M : Nat} (h : ∀ j d, M < d → hc j d = 0) (n : Nat) :
    sumTo (n * M + 1) (fun m => (fact m : ℝ) * nsq n m (tn hc n))
      = prodTo n (fun j => sumTo (M + 1) (fun d => hc j d * hc j d / (fact d : ℝ))) := by
  rw [prod_eq_sum_cv (fun j d => hc j d * hc j d) M n (fun j d hd => by rw [h j d hd, Semiring.zero_mul])]
  refine sumTo_congr (fun m _ => cancel_fact (m := m) ?_)
  rw [← words_eq_cv, nsq, ← sumVec_mul_left, ← sumVec_mul_left]
  refine sumVec_congr (fun w hw _ => ?_)
  have p := fact_pos' m
  rw [prodTo_mul, tn, hw]
  generalize (fact m : ℝ) = F at *
  have : F ≠ 0 := by grind
  grind

theorem nsq_hat {n k : Nat} {A : Nat → Nat → ℝ} (hA : Orth n k A) (m : Nat) :
    ∀ φ : List Nat → ℝ, nsq n m (hat k A φ) = nsq k m φ := by
  induction m with
  | zero => intro φ; rw [nsq, nsq, sumVec_zero, sumVec_zero]; rfl
  | succ m ih =>
    intro φ
    rw [← nsq_contr_sum hA, nsq, sumVec_succ]
    exact sumTo_congr (fun i _ => ih (contr k (A i) φ))

theorem lim_sq (g : GSeq) (n T : Nat) {ψ : List Nat → ℝ} (hψ : Sym ψ) :
    IsLim (fun N => g.E n N (fun y => sumTo T (fun m => poly 1 n m ψ y) * sumTo T (fun m => poly 1 n m ψ y)))
      (sumTo T (fun m => (fact m : ℝ) * nsq n m ψ)) := by
  have a := lim_sumTo T (x := fun N m => sumTo T (fun m' => g.E n N (fun y => poly 1 n m ψ y * poly 1 n m' ψ y)))
    (y := fun m => sumTo T (fun m' => if m = m' then (fact m : ℝ) * sumVec n m (fun w => ψ w * ψ w) else 0))
    (fun m _ => lim_sumTo T (fun m' _ => g.lim_two n m m' ψ hψ))
  have e : sumTo T (fun m => sumTo T (fun m' => if m = m' then (fact m : ℝ) * sumVec n m (fun w => ψ w * ψ w) else 0))
      = sumTo T (fun m => (fact m : ℝ) * nsq n m ψ) := sumTo_congr (fun m hm => by
    rw [sumTo_single T m _ hm (fun i _ hi => if_neg (fun e => hi e.symm)), if_pos rfl, nsq])
  rw [e] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  have L := (g.mean_E n N).toLinExp
  have e2 : (fun y => sumTo T (fun m => poly 1 n m ψ y) * sumTo T (fun m => poly 1 n m ψ y))
      = fun y => sumTo T (fun m => sumTo T (fun m' => poly 1 n m ψ y * poly 1 n m' ψ y)) := by
    funext y
    rw [← sumTo_mul_right]
    exact sumTo_congr (fun m _ => (sumTo_mul_left _ _ _).symm)
  show _ = g.E n N _
  rw [e2, lin_sumTo L]
  exact sumTo_congr (fun m _ => (lin_sumTo L T _).symm)

theorem lim_ker_sum (g : GSeq) (n T : Nat) (ψ : List Nat → ℝ) (x : Nat → ℝ) :
    IsLim (fun N => g.E n N (fun y => prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x i)) * sumTo T (fun m => poly 1 n m ψ y)))
      (sumTo T (fun m => poly r2 n m ψ x)) := by
  refine lim_congr (lim_sumTo T (fun m _ => lim_ker_poly g n m ψ x)) (ev_of_forall (fun N => ?_))
  have L := (g.mean_E n N).toLinExp
  show _ = g.E n N _
  rw [← lin_sumTo L]
  congr 1; funext y; exact sumTo_mul_left _ _ _

theorem lim_KK (g : GSeq) (n : Nat) (x x' : Nat → ℝ) :
    IsLim (fun N => g.E n N (fun y => prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x i))
      * prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x' i)))) (prodTo n (fun i => kk (x i) (x' i))) := by
  refine lim_congr (lim_prodTo n (fun i _ => lim_ker_ker g (x i) (x' i))) (ev_of_forall (fun N => ?_))
  show _ = g.E n N _
  rw [← g.E_prod n N (fun i y => ker (g.h N) (g.K N) y (x i) * ker (g.h N) (g.K N) y (x' i))]
  congr 1; funext y; exact prodTo_mul _ _ _

theorem kk_diag (x : ℝ) : kk x x = ck * exp (92 / 183 * (x * x)) := by
  unfold kk; congr 2; unfold bb; grind
theorem prod_kk (n : Nat) (x : Nat → ℝ) :
    prodTo n (fun i => kk (x i) (x i)) = ck ^ n * exp (92 / 183 * sumTo n (fun i => x i * x i)) := by
  rw [prodTo_congr (fun i _ => kk_diag (x i)), prodTo_mul, prodTo_const, prodTo_exp, sumTo_mul_left]

noncomputable def hk (M : Nat) (ξ : Nat → ℝ) (j d : Nat) : ℝ := if d ≤ M then He r2 d (ξ j) else 0
theorem hk_cut (M : Nat) (ξ : Nat → ℝ) (j d : Nat) (h : M < d) : hk M ξ j d = 0 := if_neg (by omega)

theorem sq_expand {α : Type} {E : (α → ℝ) → ℝ} (L : LinExp E) (F P : α → ℝ) :
    E (fun y => (F y - P y) * (F y - P y))
      = E (fun y => F y * F y) - 2 * E (fun y => F y * P y) + E (fun y => P y * P y) := by
  rw [← L.smul, ← lin_sub L, ← L.add]
  congr 1; funext y; grind

theorem lim_dist (g : GSeq) {n : Nat} {A : Nat → Nat → ℝ} (hA : Orth n n A) (M : Nat) {x ξ : Nat → ℝ}
    (h1 : ∀ j, j < n → tmul n A x j = ξ j) (h2 : sumTo n (fun i => x i * x i) = sumTo n (fun j => ξ j * ξ j)) :
    IsLim (fun N => g.E n N (fun y =>
        (prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x i)) - PP 1 (hk M ξ) M n (tmul n A y))
        * (prodTo n (fun i => ker (g.h N) (g.K N) (y i) (x i)) - PP 1 (hk M ξ) M n (tmul n A y))))
      (prodTo n (fun j => kk (ξ j) (ξ j)) - prodTo n (fun j => mehS r2 (ξ j) M)) := by
  have sy := sym_tn (hk M ξ) n
  have e : ∀ y, PP 1 (hk M ξ) M n (tmul n A y) = sumTo (n * M + 1) (fun m => poly 1 n m (hat n A (tn (hk M ξ) n)) y) := fun y => by
    rw [PP_eq 1 (hk_cut M ξ)]; exact sumTo_congr (fun m _ => poly_rot 1 hA m sy y)
  have meh : ∀ j, sumTo (M + 1) (fun d => hk M ξ j d * hk M ξ j d / (fact d : ℝ)) = mehS r2 (ξ j) M := fun j =>
    sumTo_congr (fun d hd => by rw [hk, if_pos (by omega)])
  have a1 := lim_KK g n x x
  rw [prod_kk, h2, ← prod_kk] at a1
  have a2 := lim_ker_sum g n (n * M + 1) (hat n A (tn (hk M ξ) n)) x
  have e2 : sumTo (n * M + 1) (fun m => poly r2 n m (hat n A (tn (hk M ξ) n)) x) = prodTo n (fun j => mehS r2 (ξ j) M) := by
    rw [sumTo_congr (fun m _ => (poly_rot r2 hA m sy x).symm), ← PP_eq r2 (hk_cut M ξ), PP]
    exact prodTo_congr (fun j hj => sumTo_congr (fun d hd => by rw [h1 j hj, hk, if_pos (by omega)]))
  rw [e2] at a2
  have a3 := lim_sq g n (n * M + 1) (sy.hat n A)
  rw [sumTo_congr (fun m _ => by rw [nsq_hat hA]), nsq_tn (hk_cut M ξ), prodTo_congr (fun j _ => meh j)] at a3
  have a := Sm.IsLim.add (lim_sub a1 (Sm.IsLim.smul 2 a2)) a3
  generalize prodTo n (fun j => mehS r2 (ξ j) M) = S at *
  generalize prodTo n (fun j => kk (ξ j) (ξ j)) = K at *
  rw [show K - 2 * S + S = K - S by grind] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  simp only [e]
  exact (sq_expand (g.mean_E n N).toLinExp _ _).symm

theorem dist_small (n : Nat) {X ε : ℝ} (hε : 0 < ε) : ∃ M0, ∀ M, M0 ≤ M → ∀ ξ : Nat → ℝ, (∀ j, j < n → ξ j * ξ j ≤ X) →
    prodTo n (fun j => kk (ξ j) (ξ j)) - prodTo n (fun j => mehS r2 (ξ j) M) ≤ ε := by
  have c0 := ck_pos
  have C0 : 0 < (ck * exp (92 / 183 * X)) ^ n := Noise.pow_pos' (mul_pos' c0 (exp_pos _)) n
  have n0 := MehAux.cast_nn n
  generalize hC : (ck * exp (92 / 183 * X)) ^ n = C at *
  have nC := mul_nonneg' n0 (Std.le_of_lt C0)
  have Wp : 0 < (n : ℝ) * C + ε := by grind
  have Wi := Noise.inv_pos' Wp
  have Wm := Field.mul_inv_cancel (a := (n : ℝ) * C + ε) (by grind)
  generalize ((n : ℝ) * C + ε)⁻¹ = w at *
  have e0 : 0 < ε * w := mul_pos' hε Wi
  have nCw := mul_nonneg' nC (Std.le_of_lt Wi)
  have e1 : ε * w ≤ 1 := by grind
  have e2 : (n : ℝ) * (ε * w) * C ≤ ε := by
    have := mul_le_left (Std.le_of_lt hε) (show (n : ℝ) * C * w ≤ 1 by grind); grind
  generalize ε * w = δ at *
  obtain ⟨M0, hM0⟩ := mehler (t := r2) (X := X) (by unfold r2; grind) (by unfold r2; grind) e0
  refine ⟨M0, fun M hM ξ hξ => ?_⟩
  have k0 : ∀ j, 0 < kk (ξ j) (ξ j) := fun j => by rw [kk_diag]; exact mul_pos' c0 (exp_pos _)
  have low : ∀ j, j < n → (1 - δ) * kk (ξ j) (ξ j) ≤ mehS r2 (ξ j) M := fun j hj => by
    have a := hM0 M hM (ξ j) (hξ j hj)
    have s := one_le_mehS r2 (ξ j) M
    have q : exp (2 * (ξ j * ξ j) / (1 + r2)) = exp (92 / 183 * (ξ j * ξ j)) * exp (92 / 183 * (ξ j * ξ j)) := by
      rw [← exp_add]; congr 1; unfold r2; grind
    have b := mul_le_left (sq_nn ck) a
    rw [← Semiring.mul_assoc (ck * ck) (1 - r2 * r2), ck_sq, Semiring.one_mul, q] at b
    rw [kk_diag]
    apply Sig.RealForm.le_of_sq_le (by grind)
    have t := mul_nonneg' (mul_nonneg' (show 0 ≤ 1 - δ by grind) (Std.le_of_lt e0)) (sq_nn (ck * exp (92 / 183 * (ξ j * ξ j))))
    generalize exp (92 / 183 * (ξ j * ξ j)) = E at *
    generalize mehS r2 (ξ j) M = S at *
    grind
  have p1 := prodTo_le (n := n) (fun j _ => mul_nonneg' (show 0 ≤ 1 - δ by grind) (Std.le_of_lt (k0 j))) low
  rw [prodTo_mul, prodTo_const] at p1
  have p2 : prodTo n (fun j => kk (ξ j) (ξ j)) ≤ C := by
    rw [← hC, ← prodTo_const]
    exact prodTo_le (fun j _ => Std.le_of_lt (k0 j)) (fun j hj => by
      rw [kk_diag]
      exact mul_le_left (Std.le_of_lt c0) (exp_le_exp (by have := hξ j hj; grind)))
  have p0 : 0 ≤ prodTo n (fun j => kk (ξ j) (ξ j)) := prodTo_nonneg (fun j _ => Std.le_of_lt (k0 j))
  have p3 := mul_le_right p0 (one_sub_pow_ge (Std.le_of_lt e0) e1 n)
  have p4 := mul_le_left (mul_nonneg' n0 (Std.le_of_lt e0)) p2
  generalize prodTo n (fun j => kk (ξ j) (ξ j)) = K at *
  generalize prodTo n (fun j => mehS r2 (ξ j) M) = S at *
  generalize (1 - δ) ^ n = Y at *
  grind

end TruncAux
end Rej
