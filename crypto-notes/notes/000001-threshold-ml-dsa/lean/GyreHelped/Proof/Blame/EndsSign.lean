import GyreHelped.Proof.Blame.GoodMove
import GyreHelped.Proof.View
import GyreHelped.Proof.Layer.Lin
/-! # Public blame: true sums that pass the public test give a signature that verifies

The true sums of the four rows are the openings of one attempt of helped Gyre, so a view from them that passes the
public test is an accepted attempt, and its signature is one that a pass of the stock signer gives. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (cOf ctOf muOf passOut_valid)

variable {N : ℕ}

theorem ofRow_toRow (v : Vec 5 Fq) : ofRow (toRow v) = v := by
  funext i
  have h : (Fin.castLE (by norm_num) i : Fin (6 * 256)).val < 5 * 256 := i.isLt
  simp only [ofRow, toRow, dif_pos h]
  rfl

theorem app_nsmul (A : Mat) (n : ℕ) (v : Vec 5 Fq) : A.app (n • v) = n • A.app v := by
  induction n with
  | zero => simp only [zero_smul, app_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, app_add, ih]

/-- The true sum of a row under the challenge `c`, from the hidden rows and `s₁`. -/
def trueSum (X : Row → Vec 6 Fq) (s₁ : Vec 5 Fq) (row : Row) (c : Fin 256 → ℤ) : Vec 6 Fq :=
  X row + toRow (8 • scale (rowChal row c) s₁)

theorem trueSum_ne (X : Row → Vec 6 Fq) (s₁ : Vec 5 Fq) {row : Row} (h : row ≠ .nonce) (c : Fin 256 → ℤ) :
    trueSum X s₁ row c = X row := by
  rw [trueSum, rowChal_ne h, zero_scale, smul_zero, toRow_zero, add_zero]

/-- The view from the true sums is the attempt's view. -/
theorem view_true (Γ : Setting N) {s : Pair} (ht : Γ.t = image Γ.a.2 s) (d : Vec 6 Fq) (xi : Vec 5 Fq)
    (u : Vec 6 (ZMod 16)) (e : Pair) (c : Fin 256 → ℤ) :
    Γ.view d c (trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .digits c) (trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .nonce c)
      (trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .rounding c) = viewOf Γ.a.2 s (image Γ.a.2 e) d xi u c := by
  rw [trueSum_ne _ _ (row := .digits) (by decide), trueSum_ne _ _ (row := .rounding) (by decide)]
  have h2 : ofRow (trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .nonce c) = xi + 8 • scale c (modq s.1) := by
    rw [trueSum, show rowChal .nonce c = c from if_pos rfl, drawnRows, ← toRow_add, ofRow_toRow]
  simp only [Setting.view, viewOf, h2, drawnRows, Layer.highOf_digits]
  refine congrArg (Prod.mk _) (congrArg (Prod.mk _) ?_)
  rw [ht, show image Γ.a.2 s = Γ.a.2.app (modq s.1) + modq s.2 from rfl, app_add, app_nsmul, app_scale, scale_add]
  generalize scaled Γ.a.2 xi (image Γ.a.2 e) u = x
  generalize Γ.a.2.app xi = y
  generalize scale c (Γ.a.2.app (modq s.1)) = z
  generalize scale c (modq s.2 : Vec 6 Fq) = w
  abel

/-- **True sums that pass the public test sign.** -/
theorem verifies_true (Γ : Setting N) {s : Pair} (hs : s ∈ Stock.key.support) (ht : Γ.t = image Γ.a.2 s) (d : Vec 6 Fq)
    (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) {e : Pair} (he : e ∈ maskKey.support) (β : Binding) {c : Fin 256 → ℤ}
    {E M₂ M₃ M₄ : Vec 6 Fq} (hc : c = Γ.chal d (some β) (some E))
    (h₁ : E = trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .digits c)
    (h₂ : M₂ = trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .nonce c)
    (h₃ : M₃ = trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .rounding c)
    (h₄ : M₄ = trueSum (drawnRows Γ.a.2 d xi u e) (modq s.1) .mask c) (hp : Passes d Γ.t c (Γ.view d c E M₂ M₃)) :
    law (accepts (fixedHash Γ.H) 55 (PK.of Γ.a Γ.t) (Γ.sign β.msg c (Γ.view d c E M₂ M₃) M₄).1
      (Γ.sign β.msg c (Γ.view d c E M₂ M₃) M₄).2) = PMF.pure True := by
  have hv : Γ.view d c E M₂ M₃ = viewOf Γ.a.2 s (image Γ.a.2 e) d xi u c := by
    rw [h₁, h₂, h₃]; exact view_true Γ ht d xi u e c
  have hr := inRange_of_mem he
  have hm : centred (ofRow M₄) = e.1 := by
    rw [h₄, trueSum_ne _ _ (by decide), drawnRows, ofRow_toRow]
    exact centred_modq _ (size_le_iff.2 fun i => by have := hr.1 i; simp only [q]; omega)
  have hc' : c = cOf Γ.H (muOf Γ.H (.of Γ.a (image Γ.a.2 s)) β.msg)
      (rounded d (scaled Γ.a.2 xi (image Γ.a.2 e) u) u) := by
    rw [trueSum_ne _ _ (by decide), drawnRows] at h₁
    rw [hc, h₁, ← ht]
    simp only [Setting.chal, Layer.highOf_digits]
    rfl
  rw [hv] at hp ⊢
  have key : tryOut Γ.H Γ.a.2 s d (muOf Γ.H (.of Γ.a (image Γ.a.2 s)) β.msg) e xi u =
      ((viewOf Γ.a.2 s (image Γ.a.2 e) d xi u c, some e.1),
        some (Γ.sign β.msg c (viewOf Γ.a.2 s (image Γ.a.2 e) d xi u c) M₄).2) := by
    unfold tryOut
    dsimp only
    rw [ht] at hp
    rw [← hc', if_pos hp]
    simp only [Setting.sign, hm, Setting.mu, ht]
    rfl
  have hS := Stock.key_short hs
  have := passOut_valid hS (forward hS hr key).1
  rw [ht]
  exact (congrArg LowerBounds.Exact.law this).trans (LowerBounds.Exact.law_pure _)
end GyreHelped.Blame
