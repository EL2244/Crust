import Refine.MoulinHelped.Proof.Tags.Base
/-! # tags.rs: the entries of one field of the tag test

A side of the test in one field holds the tagged share x (n values in the key's part), k elements of the test's values t
(the coin last), the two sums s of the triples, the dealt values of a resharing, and the opened coin. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped Finset
open Refine.Helped (Laws ElemLaws)
open Refine.Helped.Ext (ExtIs Names)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) {N : Usize} (a : ZMod m) [NeZero N.val]

structure SideIs (sd : tags.Side F N) (n : ℕ) (x : ℕ → ZMod m) (k : ℕ) (t s : ℕ → ZMod m) : Prop where
  held : Holds L sd.held.val (2 * n + 3 * N.val) x
  test : Holds L sd.test.val (N.val * k) t
  sums : Holds L sd.sums.val (2 * N.val) s
  key : N.val ∣ n
  small : n ≤ 2 ^ 20 ∧ 6 < k ∧ k ≤ 64 ∧ N.val ≤ 32

/-- The element of the test with the number b, and the four entries of a side: the coin, tk - a and V - b, x - b', and g x'. -/
def tAt (t : ℕ → ZMod m) (b : ℕ) : Extension.Root a N.val := elt a t (N.val * b)
def first (k : ℕ) (t : ℕ → ZMod m) : Extension.Root a N.val := tAt a t (k - 1)
def second (n : ℕ) (x t : ℕ → ZMod m) (more ρ : Extension.Root a N.val) (b : ℕ) : Extension.Root a N.val :=
  if b = 0 then tkOf a n x - tAt a t 0 else if b = 1 then weigh a ρ (n / N.val + 1) (vAt a n x) - tAt a t 1 else more
def third (n : ℕ) (x t s : ℕ → ZMod m) (ρ e d : Extension.Root a N.val) : Extension.Root a N.val :=
  e * (d + tAt a t 1) + d * tAt a t 0 + tAt a t 2 + elt a s 0 - weigh a ρ (n / N.val + 1) (tagAt a n x) - tAt a t 4
def fourth (t s : ℕ → ZMod m) (y : Extension.Root a N.val) : Extension.Root a N.val := y * tAt a t 3 + tAt a t 5 + elt a s N.val

variable {L a} {sd : tags.Side F N} {n : ℕ} {x : ℕ → ZMod m} {k : ℕ} {t s : ℕ → ZMod m}
theorem side_at (h : SideIs L sd n x k t s) (b : Usize) (hb : b.val < k) : tags.Side.at I sd b ⦃ e => ExtIs L a e (tAt a t b.val) ⦄ := by
  unfold tags.Side.at
  erw [Moulin.secret_deref, bind_tc_ok]
  exact ext_elt (a := a) (by simpa using h.test) b (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb)
theorem sums_at (h : SideIs L sd n x k t s) (b : Usize) (hb : b.val < 2) :
    extension.Ext.at N I (alloc.vec.Vec.deref sd.sums) b ⦃ e => ExtIs L a e (elt a s (N.val * b.val)) ⦄ :=
  ext_elt (by simpa using h.sums) b (by rw [← Nat.mul_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hb)
theorem vAt_elements (hd : N.val ∣ n) (b : ℕ) :
    elt (N := N) a (fun i => if i < N.val then x (n + i) else x (i - N.val)) (N.val * b) = vAt a n x b := by
  unfold vAt
  split
  · subst_vars; exact elt_congr fun c hc => by simp [hc]
  · exact elt_congr fun c hc => by
      have b1 : 1 ≤ b := by omega
      have : N.val ≤ N.val * b := Nat.le_mul_of_pos_right _ b1
      rw [if_neg (by omega)]; congr 1
      rw [show N.val * b = N.val * (b - 1) + N.val by rw [← Nat.mul_succ]; congr 1; omega]; omega
theorem tagAt_tags (b : ℕ) :
    elt (N := N) a (fun k => x (n + 2 * N.val + (n / N.val + 1) * (k % N.val) + k / N.val)) (N.val * b) = tagAt a n x b := by
  unfold elt tagAt; congr 1; funext c
  have hc := c.isLt
  show x _ = x _
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mul_add_div (NeZero.pos _), Nat.div_eq_of_lt hc]
  simp only [Nat.add_zero]
end Refine.Helped.Tags
