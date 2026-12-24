-- Counterpart under static corruption: `MoulinMajority.Proof.Check.Change`.
import Moulin.Proof.Majority.Check.Change
import MoulinMajority.Adaptive.Static.Proof.Check.Alike
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
open MoulinMajority.Check.Chk.Change (masked_zero)
variable {P : Plan} {l : List OpenedRelation} (hl : P.Reads l) (hS : P.Sized) {v v' u : Dealt} {r₀ r₁ r₂ : Kp} (τ₂ τ₄ : Sums)
  (h : P.Changed v l r₀ r₁ r₂ u v')

namespace Chg
include hl in
theorem pairs3_congr {w w' : Dealt} (hw : P.Off w w') : P.pairs3 l r₀ r₁ w' = P.pairs3 l r₀ r₁ w := by
  funext x y; rw [Plan.pairs3, Plan.weighed_congr hl r₀ hw, Plan.pairs3]
theorem masked_xy (R : Fold) {c c' : InnerProduct} (hx : c.x = c'.x) (hy : c.y = c'.y) (ρ : ℕ → Kp)
    (m : ℕ) : R.masked c ρ m = R.masked c' ρ m := by
  simp only [Fold.masked, Fold.H, hx, hy]
theorem folded_x (R : Fold) (c : InnerProduct) (ρ : ℕ → Kp) (τ : Sums) (r : Kp) :
    (R.folded c ρ τ r).x = (R.folded c 0 0 r).x := rfl
theorem folded_y (R : Fold) (c : InnerProduct) (ρ : ℕ → Kp) (τ : Sums) (r : Kp) :
    (R.folded c ρ τ r).y = (R.folded c 0 0 r).y := rfl
theorem cons_x {c c' : InnerProduct} (h : c.x = c'.x) (x₀ y₀ : Kp) :
    (c.cons x₀ y₀).x = (c'.cons x₀ y₀).x := by
  simp only [InnerProduct.cons, h]
theorem cons_y {c c' : InnerProduct} (h : c.y = c'.y) (x₀ y₀ : Kp) :
    (c.cons x₀ y₀).y = (c'.cons x₀ y₀).y := by
  simp only [InnerProduct.cons, h]
theorem field4_eq (w : Dealt) (m : ℕ) : P.field4 w l r₀ τ₂ r₁ m =
    P.fourth.masked (P.pairs3 l r₀ r₁ w (P.x₀ w) (P.y₀ w)) 0 m - P.mask4 w m := by
  have hx : (P.claim3 w l r₀ τ₂ r₁).x = (P.pairs3 l r₀ r₁ w (P.x₀ w) (P.y₀ w)).x := cons_x (folded_x _ _ _ _ _) _ _
  have hy : (P.claim3 w l r₀ τ₂ r₁).y = (P.pairs3 l r₀ r₁ w (P.x₀ w) (P.y₀ w)).y := cons_y (folded_y _ _ _ _ _) _ _
  rw [Plan.field4, masked_zero, masked_xy _ hx hy]
abbrev w0 (P : Plan) (r : Kp) : Kp := weightAt (range (P.k2 + 1)) (Nat.cast : ℕ → Moulin.Fp) 0 r
theorem w0_ne (h22 : ∀ n ∈ Icc 1 P.k2, r₂ ≠ (n : Kp)) (hS : P.Sized) : w0 P r₂ ≠ 0 := by
  refine prod_ne_zero_iff.2 fun b hb => mul_ne_zero (sub_ne_zero.2 ?_) ?_
  · rw [map_natCast]
    exact h22 b (by simp only [mem_erase, mem_range, mem_Icc] at hb ⊢; omega)
  · simp only [mem_erase, mem_range] at hb
    refine (map_ne_zero _).2 (inv_ne_zero (sub_ne_zero.2 fun e => hb.1 ?_))
    have m (n : ℕ) (hn : n < P.k2 + 1) : n ∈ (range (2 * P.fourth.len - 1) : Set ℕ) :=
      mem_coe.2 (mem_range.2 (by simp only [Plan.fourth]; omega))
    exact (hS.2.2.1.2.1 (m 0 (by omega)) (m b hb.2) e).symm
theorem ext_cons (x x' : ℕ → Kp) (hx : ∀ n, x (n + 1) = x' (n + 1)) (h0 : x' 0 = 0) (r : Kp) :
    P.fourth.ext x r 0 = w0 P r * x 0 + P.fourth.ext x' r 0 := by
  simp only [Fold.ext, Check.through, Plan.fourth, sum_range_succ', mul_one, add_zero, hx, h0,
    smul_eq_mul, mul_zero]
  ring
def move (P : Plan) (l : List OpenedRelation) (r₀ r₁ r₂ : Kp) (f : InnerProduct → ℕ → Kp) (w w' : Dealt) : Kp :=
  (P.fourth.ext (f (P.pairs3 l r₀ r₁ w 0 0)) r₂ 0 - P.fourth.ext (f (P.pairs3 l r₀ r₁ w' 0 0)) r₂ 0) / w0 P r₂
theorem move_back (f : InnerProduct → ℕ → Kp) (w w' : Dealt) :
    move P l r₀ r₁ r₂ f w' w = -move P l r₀ r₁ r₂ f w w' := by
  rw [move, move, ← neg_div, neg_sub]
theorem change_eq (i : ℕ) : P.change v l r₀ r₁ r₂ u i = if i < 3 then 0
    else if i < 2 * P.k1 + 1 then P.second.masked (combined (read u) r₀ l) 0 (i - 3) - P.second.masked (combined (read v) r₀ l) 0 (i - 3)
    else if i = 2 * P.k1 + 1 then move P l r₀ r₁ r₂ InnerProduct.x v u
    else if i = 2 * P.k1 + 2 then move P l r₀ r₁ r₂ InnerProduct.y v u
    else P.fourth.masked (P.pairs3 l r₀ r₁ u (P.x₀ v + move P l r₀ r₁ r₂ InnerProduct.x v u)
        (P.y₀ v + move P l r₀ r₁ r₂ InnerProduct.y v u)) 0 (i - (2 * P.k1 + 3)) -
      P.fourth.masked (P.pairs3 l r₀ r₁ v (P.x₀ v) (P.y₀ v)) 0 (i - (2 * P.k1 + 3)) := rfl
include hS h in
theorem changed_x₀ : P.x₀ v' = P.x₀ v + move P l r₀ r₁ r₂ InnerProduct.x v u := by
  have h1 : 0 < P.k1 := hS.2.1.1
  have e := h.2 (2 * P.k1 + 1) (by unfold Plan.quads; omega)
  rw [change_eq, if_neg (by omega), if_neg (by omega), if_pos rfl,
    show 8 * (2 * P.k1 + 1) = 16 * P.k1 + 8 by ring] at e
  exact e
include hS h in
theorem changed_y₀ : P.y₀ v' = P.y₀ v + move P l r₀ r₁ r₂ InnerProduct.y v u := by
  have h1 : 0 < P.k1 := hS.2.1.1
  have e := h.2 (2 * P.k1 + 2) (by unfold Plan.quads; omega)
  rw [change_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
    show 8 * (2 * P.k1 + 2) = 16 * P.k1 + 16 by ring] at e
  exact e
theorem cons_x_succ (c : InnerProduct) (x₀ y₀ : Kp) (n : ℕ) : (c.cons x₀ y₀).x (n + 1) = c.x n := rfl
theorem cons_y_succ (c : InnerProduct) (x₀ y₀ : Kp) (n : ℕ) : (c.cons x₀ y₀).y (n + 1) = c.y n := rfl
end Chg
open MoulinMajority.Adaptive.Chg

include h in
theorem Plan.Changed.coin (n : ℕ) (hn : n < 3) : P.coin v' n = P.coin v n := by
  have e := h.2 n (by unfold Plan.quads; omega)
  rw [change_eq, if_pos hn, add_zero] at e
  exact e
include hl h in
theorem Plan.Changed.field2 (m : ℕ) (hm : m < 2 * P.k1 - 2) : P.field2 v' l r₀ m = P.field2 v l r₀ m := by
  have e := h.2 (m + 3) (by unfold Plan.quads; omega)
  rw [change_eq, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, show 8 * (m + 3) = 24 + 8 * m by ring] at e
  rw [Plan.field2, Plan.field2, masked_zero, masked_zero _ _ (P.mask2 v), Plan.mask2, e, Plan.mask2, claim1, claim1,
    Plan.weighed_congr hl r₀ h.1]
  ring
include hl hS h in
theorem Plan.Changed.field4 (m : ℕ) (hm : m < 2 * P.k2) : P.field4 v' l r₀ τ₂ r₁ m = P.field4 v l r₀ τ₂ r₁ m := by
  have e := h.2 (2 * P.k1 + 3 + m) (by unfold Plan.quads; omega)
  rw [change_eq, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left,
    show 8 * (2 * P.k1 + 3 + m) = 16 * P.k1 + 24 + 8 * m by ring] at e
  rw [field4_eq, field4_eq, Plan.mask4, e, Plan.mask4, changed_x₀ hS h, changed_y₀ hS h, pairs3_congr hl h.1]
  ring
include hl hS h in
theorem Plan.Changed.ends (h22 : ∀ n ∈ Icc 1 P.k2, r₂ ≠ (n : Kp)) (hg : P.gap1 v' l r₀ = P.gap1 v l r₀) :
    P.ends v' l r₀ τ₂ r₁ τ₄ r₂ = P.ends v l r₀ τ₂ r₁ τ₄ r₂ := by
  have hw := w0_ne h22 hS
  have hx (b : Dealt) (n : ℕ) : (P.claim3 b l r₀ τ₂ r₁).x (n + 1) = (P.pairs3 l r₀ r₁ b 0 0).x (n + 1) := by
    rw [Plan.claim3, Plan.pairs3, cons_x_succ, cons_x_succ, folded_x]; rfl
  have hy (b : Dealt) (n : ℕ) : (P.claim3 b l r₀ τ₂ r₁).y (n + 1) = (P.pairs3 l r₀ r₁ b 0 0).y (n + 1) := by
    rw [Plan.claim3, Plan.pairs3, cons_y_succ, cons_y_succ, folded_y]; rfl
  have ex (b : Dealt) : P.ends b l r₀ τ₂ r₁ τ₄ r₂ 0 = w0 P r₂ * P.x₀ b + P.fourth.ext (P.pairs3 l r₀ r₁ b 0 0).x r₂ 0 :=
    ext_cons (P.claim3 b l r₀ τ₂ r₁).x (P.pairs3 l r₀ r₁ b 0 0).x (hx b) rfl r₂
  have ey (b : Dealt) : P.ends b l r₀ τ₂ r₁ τ₄ r₂ 1 = w0 P r₂ * P.y₀ b + P.fourth.ext (P.pairs3 l r₀ r₁ b 0 0).y r₂ 0 :=
    ext_cons (P.claim3 b l r₀ τ₂ r₁).y (P.pairs3 l r₀ r₁ b 0 0).y (hy b) rfl r₂
  have h0 : P.ends v' l r₀ τ₂ r₁ τ₄ r₂ 0 = P.ends v l r₀ τ₂ r₁ τ₄ r₂ 0 := by
    rw [ex, ex, changed_x₀ hS h, pairs3_congr hl h.1, move, mul_add, mul_div_cancel₀ _ hw]; ring
  have h1 : P.ends v' l r₀ τ₂ r₁ τ₄ r₂ 1 = P.ends v l r₀ τ₂ r₁ τ₄ r₂ 1 := by
    rw [ey, ey, changed_y₀ hS h, pairs3_congr hl h.1, move, mul_add, mul_div_cancel₀ _ hw]; ring
  have e3 : P.gap3 v' l r₀ τ₂ r₁ = P.gap3 v l r₀ τ₂ r₁ := by
    rw [Plan.gap3_eq, Plan.gap3_eq]
    exact Fold.same hS.2.1 hg (fun m hm => Plan.Changed.field2 hl h m hm) τ₂ r₁
  have e5 : P.gap5 v' l r₀ τ₂ r₁ τ₄ r₂ = P.gap5 v l r₀ τ₂ r₁ τ₄ r₂ :=
    Fold.same hS.2.2.1 e3
      (fun m hm => Plan.Changed.field4 hl hS τ₂ h m (by simp only [Plan.fourth] at hm; omega)) τ₄ r₂
  rw [Plan.gap5_eq, Plan.gap5_eq, h0, h1, sub_left_inj] at e5
  funext i
  fin_cases i
  exacts [h0, h1, e5]
include hl hS h in
theorem Plan.Changed.ends_met (hp : MoulinMajority.Adaptive.products l ≤ P.products) (hv : Met v l) (hu : Met u l)
    (h22 : ∀ n ∈ Icc 1 P.k2, r₂ ≠ (n : Kp)) : P.ends v' l r₀ τ₂ r₁ τ₄ r₂ = P.ends v l r₀ τ₂ r₁ τ₄ r₂ :=
  Plan.Changed.ends hl hS τ₂ τ₄ h h22 (by
    rw [Plan.Met.gap1 hS v' hp r₀ ((Plan.Met.congr hl h.1).2 hu), Plan.Met.gap1 hS v hp r₀ hv])
include hl hS h in
theorem Plan.Changed.back (i : ℕ) : P.change v' l r₀ r₁ r₂ v i = -P.change v l r₀ r₁ r₂ u i := by
  have hm (f : InnerProduct → ℕ → Kp) : move P l r₀ r₁ r₂ f v' v = -move P l r₀ r₁ r₂ f v u := by
    rw [← move_back, move, pairs3_congr hl h.1, move]
  rw [change_eq, change_eq, hm, hm, changed_x₀ hS h, changed_y₀ hS h, pairs3_congr hl h.1, Plan.weighed_congr hl r₀ h.1,
    add_neg_cancel_right, add_neg_cancel_right]
  split_ifs <;> simp only [neg_zero, neg_sub]
end MoulinMajority.Adaptive
