import Model.Reject.Mu
import Model.Reject.Kappa
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

def Hada (n : Nat) (U : Nat → Nat → ℝ) : Prop :=
  0 < n ∧ Orth n n U ∧ ∀ i j, i < n → j < n → U i j * U i j * (n : ℝ) = 1
noncomputable def VV (n : Nat) (U : Nat → Nat → ℝ) (o : Nat → Int) (y : Nat → ℝ) : Nat → ℝ :=
  tmul n (fun i j => ((o i : Int) : ℝ) * U i j) y
def UJ (U : Nat → Nat → ℝ) (J : List Nat) : Nat → Nat → ℝ := fun i t => U i (J.getD t 0)
noncomputable def phi (c : Nat → ℝ) (k : Nat) (w : List Nat) : ℝ := prodTo k (fun j => c (w.count j)) / (fact w.length : ℝ)
noncomputable def cp (e : Nat → ℝ) : Nat → Nat → ℝ
  | 0, m => iv (m = 0)
  | k + 1, m => sumTo (m + 1) (fun d => e d * cp e k (m - d))
noncomputable def e2 (c : Nat → ℝ) (d : Nat) : ℝ := c d * c d / (fact d : ℝ)
noncomputable def piece (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (k m : Nat) (y : Nat → ℝ) : ℝ :=
  sgnE n (fun o => sumSub n k (fun J => poly 1 k m (phi c k) (fun t => VV n U o y (J.getD t 0))))
noncomputable def qf (c : Nat → ℝ) (M : Nat) (v : ℝ) : ℝ := sumTo (M + 1) (fun d => c d * He 1 d v / (fact d : ℝ))
noncomputable def ek (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (M k : Nat) (y : Nat → ℝ) : ℝ :=
  sgnE n (fun o => esym n k (fun j => qf c M (VV n U o y j)))
noncomputable def LM (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (M : Nat) (y : Nat → ℝ) : ℝ :=
  sgnE n (fun o => prodTo n (fun j => 1 + qf c M (VV n U o y j)))
noncomputable def chi (c : Nat → ℝ) (M : Nat) : ℝ := sumTo (M + 1) (e2 c)
def Cut (c : Nat → ℝ) (M : Nat) : Prop := c 0 = 0 ∧ ∀ d, M < d → c d = 0

namespace PiecesAux

theorem fact_ne (k : Nat) : ((fact k : Nat) : ℝ) ≠ 0 := Noise.cast_ne (fact_pos k)
theorem fact_pos' (k : Nat) : (0 : ℝ) < ((fact k : Nat) : ℝ) := Noise.cast_pos (fact_pos k)

theorem getD_lt {n k t : Nat} {J : List Nat} (hJ : IsSub n k J) (ht : t < k) : J.getD t 0 < n := by
  have hl : t < J.length := by rw [hJ.1]; exact ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  exact hJ.2.2 _ (List.getElem_mem hl)

theorem getD_inj {n k t t' : Nat} {J : List Nat} (hJ : IsSub n k J) (ht : t < k) (ht' : t' < k) :
    J.getD t 0 = J.getD t' 0 ↔ t = t' := by
  have hl : t < J.length := by rw [hJ.1]; exact ht
  have hl' : t' < J.length := by rw [hJ.1]; exact ht'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']
  have hp := List.pairwise_iff_getElem.1 hJ.2.1
  constructor
  · intro e
    have e' : J[t] = J[t'] := e
    rcases Nat.lt_trichotomy t t' with h | h | h
    · exact absurd e' (hp t t' hl hl' h)
    · exact h
    · exact absurd e'.symm (hp t' t hl' hl h)
  · intro e; subst e; rfl

theorem sign_sq {s : Int} (h : IsSign s) : ((s : Int) : ℝ) * ((s : Int) : ℝ) = 1 := by
  rcases h with e | e
  · rw [e, Ring.intCast_one]; grind
  · rw [e, show (-1 : Int) = -(1 : Int) from rfl, Ring.intCast_neg, Ring.intCast_one]; grind

theorem orth_sign' {n k : Nat} {A : Nat → Nat → ℝ} (h : Orth n k A) {o : Nat → Int} (ho : ∀ i, i < n → IsSign (o i)) :
    Orth n k (fun i j => ((o i : Int) : ℝ) * A i j) := fun j j' hj hj' => by
  rw [← h j j' hj hj']
  apply sumTo_congr; intro i hi
  have := sign_sq (ho i hi)
  show (o i : ℝ) * A i j * ((o i : ℝ) * A i j') = A i j * A i j'
  generalize ((o i : Int) : ℝ) = s at *
  grind

theorem cv_eq_cp (c : Nat → ℝ) (k : Nat) : ∀ m, cv (fun _ d => c d * c d) k m = cp (e2 c) k m := by
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    show sumTo (m + 1) _ = sumTo (m + 1) _
    exact sumTo_congr (fun d _ => by rw [ih]; rfl)

theorem lin_sgnE (n : Nat) : LinExp (sgnE n) := (mean_sgnE n).toLinExp
theorem lin_sumSub (n k : Nat) : LinExp (sumSub n k) := (pos_sumSub n k).toLinExp
theorem lin_sumVec' (n m : Nat) : LinExp (fun F : List Nat → ℝ => sumVec n m F) := (pos_sumVec n m).toLinExp

end PiecesAux
open PiecesAux

variable {n k M : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ}

theorem orth_UJ (h : Hada n U) {J : List Nat} (hJ : IsSub n k J) : Orth n k (UJ U J) := fun t t' ht ht' => by
  have := h.2.1 _ _ (getD_lt hJ ht) (getD_lt hJ ht')
  unfold UJ
  rw [this]
  by_cases e : t = t'
  · rw [iv_true e, iv_true ((getD_inj hJ ht ht').2 e)]
  · rw [iv_false e, iv_false (fun x => e ((getD_inj hJ ht ht').1 x))]

theorem rows_UJ (h : Hada n U) {J : List Nat} (hJ : IsSub n k J) : Rows n k (UJ U J) ((k : ℝ) / (n : ℝ)) := fun i hi => by
  have hn : (0 : ℝ) < (n : ℝ) := Noise.cast_pos h.1
  have e : sumTo k (fun t => UJ U J i t * UJ U J i t) = sumTo k (fun _ => 1 / (n : ℝ)) :=
    sumTo_congr (fun t ht => by
      have := h.2.2 i _ hi (getD_lt hJ ht)
      unfold UJ
      generalize U i (J.getD t 0) = u at *
      generalize (n : ℝ) = N at *
      grind)
  rw [e, sumTo_const]
  generalize (n : ℝ) = N at *
  grind

theorem orth_sign (h : Hada n U) {o : Nat → Int} (ho : ∀ i, i < n → IsSign (o i)) :
    Orth n n (fun i j => ((o i : Int) : ℝ) * U i j) := orth_sign' h.2.1 ho

theorem sym_phi (c : Nat → ℝ) (k : Nat) : Sym (phi c k) := fun u u' h => by
  unfold phi
  rw [h.length_eq, prodTo_congr (fun j _ => by rw [h.count_eq j])]

theorem nsq_phi (c : Nat → ℝ) (k m : Nat) : (fact m : ℝ) * nsq k m (phi c k) = cp (e2 c) k m := by
  have e : nsq k m (phi c k) = sumVec k m (fun w => (1 / ((fact m : ℝ) * (fact m : ℝ)))
      * prodTo k (fun j => c (w.count j) * c (w.count j))) :=
    sumVec_congr (fun w hw _ => by
      unfold phi
      rw [prodTo_mul, hw]
      have := fact_ne m
      generalize prodTo k _ = P
      generalize ((fact m : Nat) : ℝ) = F at *
      grind)
  rw [e, sumVec_mul_left, words_eq_cv (fun _ d => c d * c d), cv_eq_cp]
  have := fact_ne m
  generalize cp _ k m = P
  generalize ((fact m : Nat) : ℝ) = F at *
  grind

theorem cp_nonneg {e : Nat → ℝ} (he : ∀ d, 0 ≤ e d) (k m : Nat) : 0 ≤ cp e k m := by
  induction k generalizing m with
  | zero => exact Noise.iv_nonneg _
  | succ k ih => exact sumTo_nonneg (fun d _ => mul_nonneg' (he d) (ih _))

theorem prod_qf (hc : Cut c M) (k : Nat) (V : Nat → ℝ) :
    prodTo k (fun t => qf c M (V t)) = sumTo (k * M + 1) (fun m => poly 1 k m (phi c k) V) := by
  have h := prod_eq_sum_cv (fun t d => c d * He 1 d (V t)) M k (fun j d hd => by rw [hc.2 d hd]; grind)
  unfold qf
  rw [h]
  apply sumTo_congr; intro m _
  have e : poly 1 k m (phi c k) V = sumVec k m (fun w => (1 / (fact m : ℝ))
      * prodTo k (fun j => c (w.count j) * He 1 (w.count j) (V j))) :=
    sumVec_congr (fun w hw _ => by
      unfold phi W
      rw [prodTo_mul, hw]
      generalize prodTo k (fun j => c (w.count j)) = P
      generalize prodTo k _ = Q
      generalize ((fact m : Nat) : ℝ) = F
      grind)
  rw [e, sumVec_mul_left, words_eq_cv (fun t d => c d * He 1 d (V t))]
  have := fact_ne m
  generalize cv _ k m = P
  generalize ((fact m : Nat) : ℝ) = F at *
  grind

theorem LM_eq (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (M : Nat) (y : Nat → ℝ) :
    LM n U c M y = 1 + sumTo n (fun k => ek n U c M (k + 1) y) := by
  unfold LM ek
  have e : (fun o => prodTo n (fun j => 1 + qf c M (VV n U o y j)))
      = fun o => (fun _ => (1 : ℝ)) o + sumTo n (fun k => esym n (k + 1) (fun j => qf c M (VV n U o y j))) := by
    funext o
    rw [prod_one_add, sumTo_succ', esym_zero]
  rw [e, (lin_sgnE n).add, (mean_sgnE n).const, lin_sumTo (lin_sgnE n)]

theorem ek_eq (hc : Cut c M) (k : Nat) (y : Nat → ℝ) :
    ek n U c M k y = sumTo (k * M + 1) (fun m => piece n U c k m y) := by
  unfold ek piece esym
  rw [← lin_sumTo (lin_sgnE n)]
  congr 1; funext o
  rw [← lin_sumTo (lin_sumSub n k)]
  congr 1; funext J
  exact prod_qf hc k (fun t => VV n U o y (J.getD t 0))

theorem piece_eq (h : Hada n U) (k m : Nat) (y : Nat → ℝ) :
    piece n U c k m y = sumSub n k (fun J => poly 1 n m (fun w => evenI n w * hat k (UJ U J) (phi c k) w) y) := by
  unfold piece
  rw [← comm_sumSub n k _ (sgnE n) (lin_sgnE n)]
  apply sumSub_congr; intro J hJ
  have e : ∀ o : Nat → Int, (∀ i, i < n → IsSign (o i)) →
      poly 1 k m (phi c k) (fun t => VV n U o y (J.getD t 0)) = sumVec n m (fun w =>
        prodTo n (fun i => ((o i : Int) : ℝ) ^ w.count i) * (hat k (UJ U J) (phi c k) w * W 1 n w y)) := fun o ho => by
    have r := poly_rot 1 (orth_sign' (orth_UJ h hJ) ho) m (sym_phi c k) y
    have e1 : (fun t => VV n U o y (J.getD t 0)) = tmul n (fun i j => ((o i : Int) : ℝ) * UJ U J i j) y := rfl
    rw [e1, r]
    exact sumVec_congr (fun w _ hw => by
      rw [hat_sign n k (UJ U J) (fun i => ((o i : Int) : ℝ)) (phi c k) hw, Semiring.mul_assoc])
  rw [sgnE_congr e, lin_sumVec (lin_sgnE n)]
  exact sumVec_congr (fun w _ _ => by rw [lin_mul_right (lin_sgnE n), sgnE_count, Semiring.mul_assoc])

end Rej
