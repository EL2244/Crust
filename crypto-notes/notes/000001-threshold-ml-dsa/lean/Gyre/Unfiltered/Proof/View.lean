import Gyre.Unfiltered.Proof.Base
import Gyre.Unfiltered.Proof.ViewArith
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Views
open Classical Finset

variable {α : Type}
attribute [local irreducible] Coin.unif box

def viewOf (A : Mat) (d : Vec 6 Fq) (v1 : Vec 5 Fq) (v2 : Vec 6 Fq) (xi : Vec 5 Fq) (U : Vec 6 Fq)
    (u : Vec 6 (ZMod 16)) : View :=
  (w1Of d (xOf A xi U u) u, xi + 8 • v1, xOf A xi U u - 16 • v2)

def result (s : St) (d : Vec 6 Fq) (mu : Bytes) (out : Out) (lam : Vec 5 Fq) (ok : Prop) (v : View) : Coin.P (Attempt × St) :=
  pure (shown d v lam ok, { s with set := Function.update s.set (mu ++ w1Encode v.1) out })

def after (s : St) (d : Vec 6 Fq) (mu : Bytes) (out : Out) (lam : Vec 5 Fq) (swap : Prop) (v : View) : Coin.P (Attempt × St) :=
  (if ¬ accepts d v.2.1 v.2.2 ∧ swap then Subtype.val <$> Coin.unif {v : View // ¬ accepts d v.2.1 v.2.2} else pure v)
    >>= result s d mu out lam (accepts d v.2.1 v.2.2)

theorem masks_bind (f : Vec 5 Fq × Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16) → Coin.P α) : masks >>= f =
    box 5 (-16) 31 >>= fun lam => box 6 (-64) 127 >>= fun lam' => Coin.unif (Vec 5 Fq) >>= fun xi =>
      Coin.unif (Vec 6 (ZMod 16)) >>= fun u => f (lam, lam', xi, u) := by
  simp only [masks, bind_assoc, pure_bind]

theorem draw_after (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : Option (Vec 6 Fq)) (swap : ℕ → Prop)
    (s : St) (r : Ready Fq) (mu : Bytes) : draw A s1 s2 t (fun _ => b) swap s r mu =
    Coin.unif Out >>= fun out => s.hash (take 48 out) >>= fun o => box 5 (-16) 31 >>= fun lam =>
      box 6 (-64) 127 >>= fun lam' => Coin.unif (Vec 5 Fq) >>= fun xi => Coin.unif (Vec 6 (ZMod 16)) >>= fun u =>
        after s r.d mu out lam (swap s.msgs.length)
          (viewOf A r.d (scale (sampleInBall o) s1) (scale (sampleInBall o) s2) xi
            (b.getD (A.app lam - lam') + scale (sampleInBall o) t) u) := by
  rw [draw_eq]
  refine congrArg _ (funext fun out => congrArg _ (funext fun o => ?_))
  rw [masks_bind]
  rfl

theorem xOf_surj (A : Mat) (xi : Vec 5 Fq) (w x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) :
    xOf A xi (A.app (yOf xi) + const 253696 - w + (523776 : Fq) • (x - fun k => ((u k).val : Fq)) + w) u = x := by
  have h : (16 : Fq) * 523776 = -1 := by decide +kernel
  funext k
  simp only [xOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  linear_combination (((u k).val : Fq) - x k) * h

theorem xOf_inj (A : Mat) (xi : Vec 5 Fq) (w b : Vec 6 Fq) (u : Vec 6 (ZMod 16)) :
    A.app (yOf xi) + const 253696 - w + (523776 : Fq) • (xOf A xi (b + w) u - fun k => ((u k).val : Fq)) = b := by
  have h : (16 : Fq) * 523776 = -1 := by decide +kernel
  funext k
  simp only [xOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  linear_combination (A.app (yOf xi) k - b k - w k + (const 253696 : Vec 6 Fq) k) * h

def viewEquiv (A : Mat) (d : Vec 6 Fq) (v1 : Vec 5 Fq) (v2 w : Vec 6 Fq) :
    Vec 5 Fq × Vec 6 (ZMod 16) × Vec 6 Fq ≃ View where
  toFun p := viewOf A d v1 v2 p.1 (p.2.2 + w) p.2.1
  invFun v :=
    let u : Vec 6 (ZMod 16) := fun k => v.1 k + lift (d k) ((v.2.2 + 16 • v2) k)
    (v.2.1 - 8 • v1, u, A.app (yOf (v.2.1 - 8 • v1)) + const 253696 - w +
      (523776 : Fq) • (v.2.2 + 16 • v2 - fun k => ((u k).val : Fq)))
  left_inv := by
    rintro ⟨xi, u, b⟩
    simp only [viewOf, w1Of, add_sub_cancel_right, sub_add_cancel, xOf_inj]
  right_inv := by
    rintro ⟨w1, psi, psi'⟩
    simp only [viewOf, xOf_surj, add_sub_cancel_right, sub_add_cancel]
    refine Prod.ext (funext fun k => ?_) rfl
    simp only [w1Of, add_sub_cancel_right]

theorem view_unif (A : Mat) (d : Vec 6 Fq) (v1 : Vec 5 Fq) (v2 w : Vec 6 Fq) (k : View → Coin.P α) :
    Eqv (Coin.unif (Vec 5 Fq) >>= fun xi => Coin.unif (Vec 6 (ZMod 16)) >>= fun u => Coin.unif (Vec 6 Fq) >>= fun b =>
      k (viewOf A d v1 v2 xi (b + w) u)) (Coin.unif View >>= k) :=
  ((Eqv.unif_equiv (viewEquiv A d v1 v2 w) k).trans ((Eqv.unif_prod _).trans
    (Eqv.bind_right fun xi _ => Eqv.unif_prod fun p => k (viewEquiv A d v1 v2 w (xi, p))))).symm

theorem after_unif (s : St) (d : Vec 6 Fq) (mu : Bytes) (out : Out) (lam : Vec 5 Fq) (swap : Prop) :
    Eqv (Coin.unif View >>= after s d mu out lam swap)
      (Coin.unif View >>= fun v => result s d mu out lam (accepts d v.2.1 v.2.2) v) := by
  by_cases h : swap
  · refine Eqv.symm ((Eqv.unif_redraw (fun v : View => accepts d v.2.1 v.2.2) (result s d mu out lam)).trans
      (Eqv.of_eq (congrArg _ (funext fun v => ?_))))
    unfold after
    by_cases hv : accepts d v.2.1 v.2.2
    · rw [if_pos hv, if_neg (fun h' => h'.1 hv), pure_bind]
    · rw [if_neg hv, if_pos ⟨hv, h⟩, bind_map_left]
  · refine Eqv.of_eq (congrArg _ (funext fun v => ?_))
    unfold after
    rw [if_neg (fun h' => h h'.2), pure_bind]

theorem draw_unif (A : Mat) (s1 : Vec 5 Fq) (s2 : Vec 6 Fq) (swap : ℕ → Prop) (s : St) (r : Ready Fq) (mu : Bytes) :
    Eqv (Coin.unif (Vec 6 Fq) >>= fun b => draw A s1 s2 0 (fun _ => some b) swap s r mu)
      (Coin.unif Out >>= fun out => s.hash (take 48 out) >>= fun _ => box 5 (-16) 31 >>= fun lam =>
        box 6 (-64) 127 >>= fun _ => Coin.unif View >>= fun v =>
          result s r.d mu out lam (accepts r.d v.2.1 v.2.2) v) := by
  simp only [draw_after, Option.getD_some]
  refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun out _ => ?_)
  refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun o _ => ?_)
  refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun lam _ => ?_)
  refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun lam' _ => ?_)
  refine Eqv.trans ?_ (after_unif s r.d mu out lam (swap s.msgs.length))
  refine Eqv.trans ?_ (view_unif A r.d (scale (sampleInBall o) s1) (scale (sampleInBall o) s2)
    (scale (sampleInBall o) 0) _)
  refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun xi _ => ?_)
  exact Eqv.comm _ _ _

theorem after_congr (s : St) (d : Vec 6 Fq) (mu : Bytes) (out : Out) (lam : Vec 5 Fq) {v v' : View}
    (h : accepts d v.2.1 v.2.2 ↔ accepts d v'.2.1 v'.2.2) (hv : accepts d v.2.1 v.2.2 → v = v') :
    after s d mu out lam True v = after s d mu out lam True v' := by
  by_cases ok : accepts d v.2.1 v.2.2
  · rw [hv ok]
  · unfold after
    rw [if_pos ⟨ok, trivial⟩, if_pos ⟨fun h' => ok (h.2 h'), trivial⟩, propext h]

theorem yOf_add {xi v1 : Vec 5 Fq} (h1 : infNorm v1 ≤ 196)
    (hp : ∀ i, 8 * 196 ≤ ((xi + 8 • v1) i).val ∧ ((xi + 8 • v1) i).val < q - 8 * 196) :
    yOf (xi + 8 • v1) = yOf xi + v1 := by
  funext i
  have := psiStep (xi i) (v1 i) (size_le h1 i) (hp i).1 (hp i).2
  simp only [yOf, Pi.add_apply, Pi.smul_apply]
  rw [this]
  ring

theorem xOf_add (A : Mat) {xi v1 : Vec 5 Fq} (U v2 : Vec 6 Fq) (u : Vec 6 (ZMod 16)) (h1 : infNorm v1 ≤ 196)
    (hp : ∀ i, 8 * 196 ≤ ((xi + 8 • v1) i).val ∧ ((xi + 8 • v1) i).val < q - 8 * 196) :
    xOf A (xi + 8 • v1) (U + (A.app v1 + v2)) u = xOf A xi U u - 16 • v2 := by
  rw [xOf, xOf, yOf_add h1 hp, app_add]
  abel

theorem w1Of_sub {d x v2 : Vec 6 Fq} (u : Vec 6 (ZMod 16)) (h2 : infNorm v2 ≤ 196)
    (hp : ∀ k, off (d k) + 16 * 196 ≤ lift (d k) ((x - 16 • v2) k) ∧
      lift (d k) ((x - 16 • v2) k) < off (d k) + q - 16 * 196) : w1Of d x u = w1Of d (x - 16 • v2) u := by
  funext k
  have := liftStep (d k) ((x - 16 • v2) k) (v2 k) (size_le h2 k) (hp k).1 (hp k).2
  rw [Pi.sub_apply, Pi.smul_apply, sub_add_cancel] at this
  simp only [w1Of, Pi.sub_apply, Pi.smul_apply, this]

theorem after_couple (A : Mat) (s : St) (d : Vec 6 Fq) (mu : Bytes) (out : Out) (lam xi v1 : Vec 5 Fq)
    (U v2 : Vec 6 Fq) (u : Vec 6 (ZMod 16)) (h1 : infNorm v1 ≤ 196) (h2 : infNorm v2 ≤ 196) :
    after s d mu out lam True (viewOf A d v1 v2 xi U u) =
    after s d mu out lam True (viewOf A d 0 0 (xi + 8 • v1) (U + (A.app v1 + v2)) u) := by
  refine after_congr s d mu out lam ?_ fun ok => ?_
  · simp only [viewOf, smul_zero, add_zero, sub_zero]
    exact and_congr_right fun hp => by rw [xOf_add A U v2 u h1 hp]
  · simp only [viewOf, smul_zero, add_zero, sub_zero]
    rw [xOf_add A U v2 u h1 ok.1, ← w1Of_sub u h2 ok.2]

end Gyre.Unfiltered.Views

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Views
attribute [local irreducible] Coin.unif box

theorem uniformView : UniformView := fun A s1 s2 swap swap' s r mu =>
  (draw_unif A s1 s2 swap s r mu).trans (draw_unif A s1 s2 swap' s r mu).symm

theorem coupling : AppScale → ScaleShort → Coupling := by
  intro hA hS A s1 s2 s r mu h1 h2
  rw [draw_after, draw_after]
  refine Eqv.bind_right fun out _ => Eqv.bind_right fun o _ => Eqv.bind_right fun lam _ =>
    Eqv.bind_right fun lam' _ => ?_
  refine Eqv.symm ((Eqv.unif_equiv (Equiv.addRight (8 • scale (sampleInBall o) s1)) _).trans
    (Eqv.of_eq (congrArg _ (funext fun xi => congrArg _ (funext fun u => ?_)))))
  rw [scale_zero, scale_zero, add_zero, scale_add, ← hA]
  exact (after_couple A s r.d mu out lam xi _ _ _ u (hS 5 o s1 4 h1) (hS 6 o s2 4 h2)).symm

end Gyre.Unfiltered
