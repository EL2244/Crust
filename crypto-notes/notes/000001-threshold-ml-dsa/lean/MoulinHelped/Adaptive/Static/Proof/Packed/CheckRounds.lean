-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckRounds`.
import Moulin.Proof.Majority.Check.Roots
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckPlan
import MoulinHelped.Proof.Packed.CheckStack
open MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open MoulinHelped.Packed MoulinHelped.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
attribute [local irreducible] instFintypeF4
variable {G : Setup} (t : Task G) (y : Course) (V : Dealt)

def firstStack : InnerProduct :=
  MoulinHelped.Packed.Check.stack (plan t).second t.slots y.σ (fun s => c₁ t y (atSlot t V s) (slotAt s)) (c₁' t y V)
def thirdStack : InnerProduct :=
  MoulinHelped.Packed.Check.stack (plan t).fourth t.slots y.σ (fun s => c₃ t y (atSlot t V s) (slotAt s)) (c₃' t y V)

theorem sum_cons (c : InnerProduct) (a b : Kp) (n : ℕ) :
    ∑ i ∈ Ico 1 (n + 1), (c.cons a b).x i * (c.cons a b).y i = ∑ i ∈ Ico 0 n, c.x i * c.y i := by
  rw [← sum_Ico_add' (fun i => (c.cons a b).x i * (c.cons a b).y i) 0 n 1]
  rfl
theorem gap1_stack : gap1 t y V = (MoulinHelped.Packed.Check.longer (plan t).second t.slots).gap (firstStack t y V) := (MoulinHelped.Packed.Check.gap_stack ..).symm
theorem gap3_stack : gap3 t y V = (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).gap (thirdStack t y V) := (MoulinHelped.Packed.Check.gap_stack ..).symm
theorem gap3_folded : gap3 t y V =
    ((MoulinHelped.Packed.Check.longer (plan t).second t.slots).folded (firstStack t y V) (mask2 t V) y.τ₂ y.r₁).gap 0 ((plan t).second.size * (t.slots + 1)) := by
  rw [firstStack, MoulinHelped.Packed.Check.folded_stack, gap3, gapOf]
  have e (c : InnerProduct) (a b : Kp) :
      ∑ i ∈ Ico ((plan t).fourth.first * (plan t).fourth.size) ((plan t).fourth.len * (plan t).fourth.size),
        (c.cons a b).x i * (c.cons a b).y i = ∑ i ∈ Ico 0 (plan t).second.size, c.x i * c.y i := by
    show ∑ i ∈ Ico (1 * 1) (((plan t).k2 + 1) * 1), _ = ∑ i ∈ Ico 0 (plan t).k2, _
    rw [mul_one, mul_one]
    exact sum_cons c a b (plan t).k2
  simp only [c₃, c₃', Fold.gap, InnerProduct.gap, e]
  rfl
theorem gap5_folded : gap5 t y V =
    ((MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).folded (thirdStack t y V) (mask4 t V) y.τ₄ y.r₂).gap 0 ((plan t).fourth.size * (t.slots + 1)) := by
  rw [thirdStack, MoulinHelped.Packed.Check.folded_stack, gap5]
  have e (f : ℕ → Kp) : ∑ n ∈ Ico 0 (plan t).fourth.size, f n = f 0 := by
    rw [show (plan t).fourth.size = 1 from rfl, ← range_eq_Ico, sum_range_one]
  simp only [e]
  rfl
theorem sum2_stack (m : ℕ) : sum2 t y V m = (MoulinHelped.Packed.Check.longer (plan t).second t.slots).masked (firstStack t y V) (mask2 t V) m :=
  (MoulinHelped.Packed.Check.masked_stack ..).symm
theorem sum4_stack (m : ℕ) : sum4 t y V m = (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).masked (thirdStack t y V) (mask4 t V) m :=
  (MoulinHelped.Packed.Check.masked_stack ..).symm

variable {t} (hs : Sized t)
include hs in
theorem card_bad1 : #(Bad1 t y V) ≤ 2 * (plan t).k1 - 2 := by
  by_cases h : gap1 t y V = 0
  · have e : Bad1 t y V = ∅ := eq_empty_of_forall_notMem fun r hr => (mem_all.1 hr).1 h
    rw [e]; exact Nat.zero_le _
  have hc : (MoulinHelped.Packed.Check.longer (plan t).second t.slots).gap (firstStack t y V) ≠ 0 := by rwa [← gap1_stack]
  have hZ (r : Kp) (hr : r ∈ Bad1 t y V) :
      ((MoulinHelped.Packed.Check.longer (plan t).second t.slots).folded (firstStack t y V) (mask2 t V) y.τ₂ r).gap 0 (MoulinHelped.Packed.Check.longer (plan t).second t.slots).size = 0 := by
    have h3 : gap3 t { y with r₁ := r } V = 0 := (mem_all.1 hr).2
    rw [gap3_folded] at h3
    exact h3
  exact Fold.roots_of ((MoulinHelped.Packed.Check.longer_ok _ _).2 hs.check.2.1) hc (mask2 t V) y.τ₂ hZ
include hs in
theorem card_bad2 : #(Bad2 t y V) ≤ 2 * (plan t).k2 := by
  by_cases h : gap3 t y V = 0
  · have e : Bad2 t y V = ∅ := eq_empty_of_forall_notMem fun r hr => (mem_all.1 hr).1 h
    rw [e]; exact Nat.zero_le _
  have hc : (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).gap (thirdStack t y V) ≠ 0 := by rwa [← gap3_stack]
  have hZ (r : Kp) (hr : r ∈ Bad2 t y V) :
      ((MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).folded (thirdStack t y V) (mask4 t V) y.τ₄ r).gap 0 (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).size = 0 := by
    have h5 : gap5 t { y with r₂ := r } V = 0 := (mem_all.1 hr).2
    rw [gap5_folded] at h5
    exact h5
  have := Fold.roots_of ((MoulinHelped.Packed.Check.longer_ok _ _).2 hs.check.2.2.1) hc (mask4 t V) y.τ₄ hZ
  have e : (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).len = (plan t).k2 + 1 := rfl
  rw [e] at this
  omega
include hs in
theorem complete3 (h1 : gap1 t y V = 0) (hτ : ∀ e < 2 * (plan t).k1 - 2, nth y.τ₂ e = sum2 t y V e) : gap3 t y V = 0 := by
  have hc : (MoulinHelped.Packed.Check.longer (plan t).second t.slots).gap (firstStack t y V) = 0 := by rwa [← gap1_stack]
  have hτ' (m : ℕ) (hm : m < 2 * (MoulinHelped.Packed.Check.longer (plan t).second t.slots).len - 2) :
      nth y.τ₂ m = (MoulinHelped.Packed.Check.longer (plan t).second t.slots).masked (firstStack t y V) (mask2 t V) m :=
    (hτ m hm).trans (sum2_stack t y V m)
  rw [gap3_folded]
  exact Fold.complete ((MoulinHelped.Packed.Check.longer_ok _ _).2 hs.check.2.1) hc hτ' y.r₁
include hs in
theorem complete5 (h3 : gap3 t y V = 0) (hτ : ∀ e < 2 * (plan t).k2, nth y.τ₄ e = sum4 t y V e) : gap5 t y V = 0 := by
  have hc : (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).gap (thirdStack t y V) = 0 := by rwa [← gap3_stack]
  have e : (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).len = (plan t).k2 + 1 := rfl
  have hτ' (m : ℕ) (hm : m < 2 * (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).len - 2) :
      nth y.τ₄ m = (MoulinHelped.Packed.Check.longer (plan t).fourth t.slots).masked (thirdStack t y V) (mask4 t V) m :=
    (hτ m (by rw [e] at hm; omega)).trans (sum4_stack t y V m)
  rw [gap5_folded]
  exact Fold.complete ((MoulinHelped.Packed.Check.longer_ok _ _).2 hs.check.2.2.1) hc hτ' y.r₂
omit hs
theorem rounds : Rounds := fun _ _ _ hs y V =>
  ⟨card_bad1 y V hs, card_bad2 y V hs, complete3 y V hs, complete5 y V hs⟩
end MoulinHelped.Adaptive.Packed.Check
