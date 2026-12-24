-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.CheckParts`.
import MoulinMajority.Adaptive.Static.Model.PackedSteps
import MoulinMajority.Adaptive.Static.Proof.Check.Change
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
variable {G : Setup} (t : Task G) (y : Course)

def three (c : InnerProduct) (a b : Kp) : InnerProduct :=
  ((plan t).second.folded c 0 0 y.r₁).cons a b
def restX (c : InnerProduct) : Kp := (plan t).fourth.ext (three t y c 0 0).x y.r₂ 0
def restY (c : InnerProduct) : Kp := (plan t).fourth.ext (three t y c 0 0).y y.r₂ 0
def h2 (W : Dealt) (e : ℕ) : Kp := ∑ s ∈ range t.slots, y.σ ^ (s + 1) *
  (plan t).second.masked (c₁ t y (atSlot t W s) (slotAt s)) 0 e + (plan t).second.masked (c₁' t y W) 0 e
def h4 (c : ℕ → InnerProduct) (c' : InnerProduct) (a b : ℕ → Kp) (a' b' : Kp)
    (e : ℕ) : Kp :=
  ∑ s ∈ range t.slots, y.σ ^ (s + 1) * (plan t).fourth.masked (three t y (c s) (a s) (b s)) 0 e +
    (plan t).fourth.masked (three t y c' a' b') 0 e
abbrev slots (W : Dealt) (s : ℕ) : InnerProduct := c₁ t y (atSlot t W s) (slotAt s)
abbrev x₀ (W : Dealt) (s : ℕ) : Kp := ch t (atSlot t W s) false 0
abbrev y₀ (W : Dealt) (s : ℕ) : Kp := ch t (atSlot t W s) false 8
abbrev x₀' (W : Dealt) : Kp := ch t W true (16 * (plan t).k1 + 16)
abbrev y₀' (W : Dealt) : Kp := ch t W true (16 * (plan t).k1 + 24)

variable (W : Dealt)
theorem sum2_eq (e : ℕ) : sum2 t y W e = h2 t y W e - mask2 t W e := by
  simp only [sum2, h2, Chk.Change.masked_zero _ _ (mask2 t W)]
  ring
theorem sum4_eq (e : ℕ) : sum4 t y W e =
    h4 t y (slots t y W) (c₁' t y W) (x₀ t W) (y₀ t W) (x₀' t W) (y₀' t W) e - mask4 t W e := by
  have hx : (c₃' t y W).x = (three t y (c₁' t y W) (x₀' t W) (y₀' t W)).x := by
    funext n; cases n <;> rfl
  have hy : (c₃' t y W).y = (three t y (c₁' t y W) (x₀' t W) (y₀' t W)).y := by
    funext n; cases n <;> rfl
  have e3 : (plan t).fourth.masked (c₃' t y W) 0 e =
      (plan t).fourth.masked (three t y (c₁' t y W) (x₀' t W) (y₀' t W)) 0 e :=
    Chg.masked_xy _ hx hy _ _
  have h3 (s : ℕ) : c₃ t y (atSlot t W s) (slotAt s) = three t y (slots t y W s) (x₀ t W s) (y₀ t W s) := rfl
  simp only [sum4, h4, Chk.Change.masked_zero _ _ (mask4 t W), e3, h3]
  ring
theorem c₅_x (s : ℕ) : (c₅ t y (atSlot t W s) (slotAt s)).x 0 =
    Chg.w0 (plan t) y.r₂ * x₀ t W s + restX t y (slots t y W s) := by
  show (plan t).fourth.ext (c₃ t y (atSlot t W s) (slotAt s)).x y.r₂ 0 = _
  exact Chg.ext_cons (P := plan t) (c₃ t y (atSlot t W s) (slotAt s)).x (three t y (slots t y W s) 0 0).x (fun _ => rfl) rfl y.r₂
theorem c₅_y (s : ℕ) : (c₅ t y (atSlot t W s) (slotAt s)).y 0 =
    Chg.w0 (plan t) y.r₂ * y₀ t W s + restY t y (slots t y W s) := by
  show (plan t).fourth.ext (c₃ t y (atSlot t W s) (slotAt s)).y y.r₂ 0 = _
  exact Chg.ext_cons (P := plan t) (c₃ t y (atSlot t W s) (slotAt s)).y (three t y (slots t y W s) 0 0).y (fun _ => rfl) rfl y.r₂
theorem c₅'_x : (c₅' t y W).x 0 = Chg.w0 (plan t) y.r₂ * x₀' t W + restX t y (c₁' t y W) := by
  show (plan t).fourth.ext (c₃' t y W).x y.r₂ 0 = _
  exact Chg.ext_cons (P := plan t) (c₃' t y W).x (three t y (c₁' t y W) 0 0).x (fun _ => rfl) rfl y.r₂
theorem c₅'_y : (c₅' t y W).y 0 = Chg.w0 (plan t) y.r₂ * y₀' t W + restY t y (c₁' t y W) := by
  show (plan t).fourth.ext (c₃' t y W).y y.r₂ 0 = _
  exact Chg.ext_cons (P := plan t) (c₃' t y W).y (three t y (c₁' t y W) 0 0).y (fun _ => rfl) rfl y.r₂
theorem gap5_z : gap5 t y W = (c₅' t y W).z - (c₅' t y W).x 0 * (c₅' t y W).y 0 -
    ∑ s ∈ range t.slots, y.σ ^ (s + 1) * ((c₅ t y (atSlot t W s) (slotAt s)).x 0 * (c₅ t y (atSlot t W s) (slotAt s)).y 0) := by
  simp [gap5, InnerProduct.gap]

variable {t y}
theorem w0_ne (h4 : (plan t).fourth.Ok) (h22 : ∀ n ∈ Icc 1 (plan t).k2, y.r₂ ≠ (n : Kp)) : Chg.w0 (plan t) y.r₂ ≠ 0 := by
  refine prod_ne_zero_iff.2 fun b hb => mul_ne_zero (sub_ne_zero.2 ?_) ?_
  · rw [map_natCast]
    exact h22 b (by simp only [mem_erase, mem_range, mem_Icc] at hb ⊢; omega)
  · simp only [mem_erase, mem_range] at hb
    refine (map_ne_zero _).2 (inv_ne_zero (sub_ne_zero.2 fun e => hb.1 ?_))
    have m (n : ℕ) (hn : n < (plan t).k2 + 1) : n ∈ (range (2 * (plan t).fourth.len - 1) : Set ℕ) :=
      mem_coe.2 (mem_range.2 (by simp only [Plan.fourth]; omega))
    exact (h4.2.1 (m 0 (by omega)) (m b hb.2) e).symm
theorem val_ch (b : Bool) (m : ℕ) (c : Fin 8) : W b (top t b + m + c) = coords (ch t W b m) c := by
  simp [ch]
end MoulinMajority.Adaptive.Packed.Check
