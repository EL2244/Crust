import Model.Reject.Pieces1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace PiecesAux

theorem sq_eq (a : ℝ) : a ^ (2 * 1) = a * a := Semiring.pow_two a

theorem poly_zero (v : ℝ) (n m : Nat) (y : Nat → ℝ) : poly v n m (fun _ => 0) y = 0 := by
  unfold poly
  rw [sumVec_congr (G := fun _ => (0 : ℝ)) (fun w _ _ => Semiring.zero_mul _), sumVec_const, Semiring.mul_zero]

theorem lim_sum_sq (g : GSeq) (n T : Nat) (ψ : Nat → List Nat → ℝ) (hψ : ∀ m, Sym (ψ m)) :
    IsLim (fun N => g.E n N (fun y => sumTo T (fun m => poly 1 n m (ψ m) y) * sumTo T (fun m => poly 1 n m (ψ m) y)))
      (sumTo T (fun m => (fact m : ℝ) * nsq n m (ψ m))) := by
  have e : ∀ N, g.E n N (fun y => sumTo T (fun m => poly 1 n m (ψ m) y) * sumTo T (fun m => poly 1 n m (ψ m) y))
      = sumTo T (fun m => sumTo T (fun m' => g.E n N (fun y => poly 1 n m (ψ m) y * poly 1 n m' (ψ m') y))) := fun N => by
    have l := (g.mean_E n N).toLinExp
    rw [← sumTo_congr (fun m _ => lin_sumTo l T (fun m' y => poly 1 n m (ψ m) y * poly 1 n m' (ψ m') y)),
      ← lin_sumTo l]
    congr 1; funext y
    rw [← sumTo_mul_right]
    exact sumTo_congr (fun m _ => (sumTo_mul_left _ _ _).symm)
  have h := lim_sumTo T (x := fun N m => sumTo T (fun m' => g.E n N (fun y => poly 1 n m (ψ m) y * poly 1 n m' (ψ m') y)))
    (fun m _ => lim_sumTo T (fun m' _ => g.lim_two n m m' (ψ m) (hψ m')))
  have e2 : sumTo T (fun m => sumTo T (fun m' =>
      if m = m' then (fact m : ℝ) * sumVec n m (fun w => ψ m w * ψ m' w) else 0))
      = sumTo T (fun m => (fact m : ℝ) * nsq n m (ψ m)) :=
    sumTo_congr (fun m hm => by
      rw [sumTo_single T m _ hm (fun i _ hi => if_neg (fun x => hi x.symm)), if_pos rfl]; rfl)
  rw [e2] at h
  exact lim_congr h (ev_of_forall (fun N => (e N).symm))

theorem normEv_orth (g : GSeq) (n T : Nat) (ψ : Nat → List Nat → ℝ) (hψ : ∀ m, Sym (ψ m)) {a : ℝ} (ha : 0 ≤ a)
    (hb : sumTo T (fun m => (fact m : ℝ) * nsq n m (ψ m)) ≤ a * a) :
    NormEv g n 1 (fun _ y => sumTo T (fun m => poly 1 n m (ψ m) y)) a := by
  refine normEv_of_lim (by decide) ha (L := sumTo T (fun m => (fact m : ℝ) * nsq n m (ψ m))) ?_ (by rw [sq_eq]; exact hb)
  simp only [sq_eq]
  exact lim_sum_sq g n T ψ hψ

theorem sym_even (n : Nat) : Sym (evenI n) := sym_parI n _

theorem even_sq (n : Nat) (w : List Nat) : evenI n w * evenI n w = evenI n w := by
  rcases parI_01 n (fun _ => 0) w with e | e <;> unfold evenI <;> rw [e] <;> grind

end PiecesAux
open PiecesAux

variable {n k M : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ}

theorem normEv_piece (h : Hada n U) (g : GSeq) {q : Nat} (hq : 0 < q) (k r : Nat) {x a : ℝ} (hx : (k : ℝ) / (n : ℝ) ≤ x)
    (ha : 0 ≤ a) (hb : ((dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ)) ^ q * mu x (2 * q * r) ≤ a ^ (2 * q)) :
    NormEv g n q (fun _ => piece n U c k (2 * r)) ((choose n k : ℝ) * a) := by
  have hx0 : 0 ≤ x := by
    refine Std.le_trans ?_ hx
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg' (Noise.cast_nonneg _) (Noise.inv_nonneg' (Noise.cast_nonneg _))
  have e : (dfact r : ℝ) * (dfact r : ℝ) * cp (e2 c) k (2 * r) / (fact (2 * r) : ℝ)
      = (dfact r : ℝ) * (dfact r : ℝ) * nsq k (2 * r) (phi c k) := by
    rw [← nsq_phi]
    have := fact_ne (2 * r)
    generalize ((fact (2 * r) : Nat) : ℝ) = F at *
    grind
  rw [e] at hb
  refine (normEv_sumSub hq n k (F := fun J _ => poly 1 n (2 * r) (fun w => evenI n w * hat k (UJ U J) (phi c k) w)) ha
    (fun J hJ => normEv_even (orth_UJ h hJ) (fun i hi => Std.le_trans (rows_UJ h hJ i hi) hx) hx0 g hq r
      (sym_phi c k) ha hb)).congr (fun _ y => (piece_eq h k (2 * r) y).symm)

theorem normEv_sel (h : Hada n U) (g : GSeq) (k T : Nat) (sel : Nat → Bool) (K : Nat → ℝ)
    (hK : ∀ J, IsSub n k J → ∀ m, KapAt n k (UJ U J) m (fun _ => K m)) {a : ℝ} (ha : 0 ≤ a)
    (hb : sumTo T (fun m => if sel m then K m * cp (e2 c) k m else 0) ≤ a * a) :
    NormEv g n 1 (fun _ y => sumTo T (fun m => if sel m then piece n U c k m y else 0)) ((choose n k : ℝ) * a) := by
  let ψ : List Nat → Nat → List Nat → ℝ := fun J m =>
    if sel m then (fun w => evenI n w * hat k (UJ U J) (phi c k) w) else fun _ => 0
  refine (normEv_sumSub (by decide) n k (F := fun J _ y => sumTo T (fun m => poly 1 n m (ψ J m) y)) ha
    (fun J hJ => normEv_orth g n T (ψ J) (fun m => ?_) ha (Std.le_trans (sumTo_le (fun m _ => ?_)) hb))).congr
    (fun _ y => ?_)
  · show Sym (if sel m then _ else _)
    split
    · exact (sym_even n).mul ((sym_phi c k).hat k _)
    · exact fun _ _ _ => rfl
  · show (fact m : ℝ) * nsq n m (if sel m then _ else _) ≤ _
    split
    · have a1 := hK J hJ m (phi c k) (fun _ => 0) (fun _ => Nat.zero_le _)
      have e : nsq n m (fun w => evenI n w * hat k (UJ U J) (phi c k) w)
          = sumVec n m (fun w => parI n (fun _ => 0) w * (hat k (UJ U J) (phi c k) w * hat k (UJ U J) (phi c k) w)) :=
        sumVec_congr (fun w _ _ => by
          have := even_sq n w
          show evenI n w * _ * (evenI n w * _) = evenI n w * _
          generalize evenI n w = s at *
          generalize hat k (UJ U J) (phi c k) w = u
          grind)
      rw [e, ← nsq_phi]
      have a2 := mul_le_left (Std.le_of_lt (fact_pos' m)) a1
      generalize sumVec n m _ = S at *
      generalize ((fact m : Nat) : ℝ) = F at *
      grind
    · unfold nsq
      rw [sumVec_congr (G := fun _ => (0 : ℝ)) (fun w _ _ => Semiring.zero_mul _), sumVec_const]
      grind
  · rw [lin_sumTo (lin_sumSub n k)]
    apply sumTo_congr; intro m _
    show sumSub n k (fun J => poly 1 n m (if sel m then _ else _) y) = _
    split
    · exact (piece_eq h k m y).symm
    · simp only [poly_zero]
      exact lin_zero (lin_sumSub n k)

end Rej
