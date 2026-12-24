import MoulinTracked.Proof.Lines35.LibSrc
open MoulinTracked.Proof.Signs

open MeasureTheory Matrix Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

abbrev LCoin (XS : ℕ) := (Fin XS → Bool) × Bool × Bool

noncomputable def PLines.tl (G : PLines ι Pt XS) (a : ι) (ω : LCoin XS) : ℝ :=
  ((40 * (if ω.2.1 then (1 : ℝ) else -1) +
        ∑ x : Fin XS, if x.val < G.low then (if ω.1 x then (1 : ℝ) else -1) else 0) / G.h) *
    (21 * (if ω.2.2 then (1 : ℝ) else -1) +
      ∑ x : Fin XS, if x.val < G.low then 0 else (G.w a x : ℝ) * (if ω.1 x then (1 : ℝ) else -1))

def PLines.bB (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) (s : Pt → Bool) : ι → Fin XS → Bool :=
  fun a x => (A a x == s (G.pt a x))

lemma sgn_beq (a b : Bool) :
    (if (a == b) = true then (1 : ℝ) else -1) = (if a then 1 else -1) * (if b then 1 else -1) := by
  cases a <;> cases b <;> norm_num

lemma t_eq_tl (G : PLines ι Pt XS) (A : ι → Fin XS → Bool) (ξ : Sec ι Pt) (a : ι) :
    G.t A ξ a = G.tl a (G.bB A ξ.1 a, ξ.2.1 a, ξ.2.2.1 a) := by
  unfold PLines.t PLines.tl PLines.bB sgn
  dsimp only
  simp only [sgn_beq, mul_assoc]

def PLines.bBEquiv (G : PLines ι Pt XS) (s : Pt → Bool) : (ι → Fin XS → Bool) ≃ (ι → Fin XS → Bool) where
  toFun A := G.bB A s
  invFun B := G.bB B s
  left_inv A := by funext a x; simp only [PLines.bB]; cases A a x <;> cases s (G.pt a x) <;> rfl
  right_inv B := by funext a x; simp only [PLines.bB]; cases B a x <;> cases s (G.pt a x) <;> rfl

def lcoinEquiv (ι : Type) (XS : ℕ) :
    (ι → Fin XS → Bool) × (ι → Bool) × (ι → Bool) ≃ (ι → LCoin XS) where
  toFun p a := (p.1 a, p.2.1 a, p.2.2 a)
  invFun ω := (fun a => (ω a).1, fun a => (ω a).2.1, fun a => (ω a).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_t (G : PLines ι Pt XS) (f : (ι → ℝ) → (ι → Bool) → ℝ) :
    ∑ A : ι → Fin XS → Bool, ∑ ξ : Sec ι Pt, f (G.t A ξ) ξ.2.2.2 =
      (Fintype.card (Pt → Bool) : ℝ) * ∑ ω : ι → LCoin XS, ∑ D : ι → Bool, f (fun a => G.tl a (ω a)) D := by
  have e1 : ∀ A : ι → Fin XS → Bool, ∑ ξ : Sec ι Pt, f (G.t A ξ) ξ.2.2.2 =
      ∑ s : Pt → Bool, ∑ e : ι → Bool, ∑ e2 : ι → Bool, ∑ D : ι → Bool,
        f (fun a => G.tl a (G.bB A s a, e a, e2 a)) D := fun A => by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e2 _ => sum_congr rfl fun D _ => ?_
    congr 1
    funext a
    exact t_eq_tl G A (s, e, e2, D) a
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ s : Pt → Bool, ∑ A : ι → Fin XS → Bool, ∑ e : ι → Bool, ∑ e2 : ι → Bool, ∑ D : ι → Bool,
      f (fun a => G.tl a (G.bB A s a, e a, e2 a)) D =
      ∑ ω : ι → LCoin XS, ∑ D : ι → Bool, f (fun a => G.tl a (ω a)) D := fun s => by
    rw [← (G.bBEquiv s).sum_comp]
    have : ∀ B : ι → Fin XS → Bool, G.bB ((G.bBEquiv s) B) s = B :=
      fun B => (G.bBEquiv s).right_inv B
    simp only [Equiv.coe_fn_mk, PLines.bBEquiv]
    simp only [show ∀ B : ι → Fin XS → Bool, G.bB (G.bB B s) s = B from fun B => (G.bBEquiv s).left_inv B]
    rw [← (lcoinEquiv ι XS).sum_comp]
    simp only [Fintype.sum_prod_type]
    rfl
  simp only [e2, sum_const, card_univ, nsmul_eq_mul]

end MoulinTracked.Proof.Signs35
