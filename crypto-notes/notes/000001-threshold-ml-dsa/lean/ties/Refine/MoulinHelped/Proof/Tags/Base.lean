import Refine.MoulinCore.Proof.Secret
import Refine.MoulinHelped.Proof.Engine.Ext
import Rust.MoulinHelped.Funs
/-! # tags.rs: the parts of a tagged share, and the small calls of the tag test

A tagged share holds, in each field, the key's part (n values, d to an element), a random element v_0, the tag key tk,
and a tag for each element of v_0 and the key's part, listed by coefficient. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Tags
open Polynomial Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority moulin_helped Finset
open Refine.Helped (Laws ElemLaws)
open Refine.Helped.Ext (ExtIs Names)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) {N : Usize} (a : ZMod m) [NeZero N.val]

/-- The list l holds the n values x. -/
def Holds (l : List F) (n : ℕ) (x : ℕ → ZMod m) : Prop := ∃ h : l.length = n, ∀ i (hi : i < n), L.good (l[i]'(h ▸ hi)) ∧ L.val (l[i]'(h ▸ hi)) = x i
/-- The element whose d values stand at place p of x. -/
def elt (x : ℕ → ZMod m) (p : ℕ) : Extension.Root a N.val := (Extension.vals a N.val).symm fun c => x (p + c.val)
/-- The elements of a tagged share with n values in the key's part: v_b for b ≤ n / d (v_0 first), tk, and the tag of v_b. -/
def vAt (n : ℕ) (x : ℕ → ZMod m) (b : ℕ) : Extension.Root a N.val := if b = 0 then elt a x n else elt a x (N.val * (b - 1))
def tkOf (n : ℕ) (x : ℕ → ZMod m) : Extension.Root a N.val := elt a x (n + N.val)
def tagAt (n : ℕ) (x : ℕ → ZMod m) (b : ℕ) : Extension.Root a N.val :=
  (Extension.vals a N.val).symm fun c => x (n + 2 * N.val + (n / N.val + 1) * c.val + b)
/-- The sum of r^(b + 1) y_b for b < k. -/
def weigh (r : Extension.Root a N.val) (k : ℕ) (y : ℕ → Extension.Root a N.val) : Extension.Root a N.val := ∑ b ∈ range k, r ^ (b + 1) * y b
/-- The values of elements y_0 to y_(k-1), listed by coefficient. -/
def byCoef (k : ℕ) (y : ℕ → Extension.Root a N.val) (i : ℕ) : ZMod m := Extension.vals a N.val (y (i % k)) ⟨i / k % N.val, Nat.mod_lt _ (NeZero.pos _)⟩
/-- The values of elements y_0 to y_(k-1), element by element. -/
def byElem (y : ℕ → Extension.Root a N.val) (i : ℕ) : ZMod m := Extension.vals a N.val (y (i / N.val)) ⟨i % N.val, Nat.mod_lt _ (NeZero.pos _)⟩

variable {L a}
theorem Holds.length {l : List F} {n x} (h : Holds L l n x) : l.length = n := h.1
theorem Holds.get {l : List F} {n x} (h : Holds L l n x) {i} (hi : i < n) : L.good (l[i]'(h.1 ▸ hi)) ∧ L.val (l[i]'(h.1 ▸ hi)) = x i := h.2 i hi
theorem Holds.goods {l : List F} {n x} (h : Holds L l n x) : ∀ y ∈ l, L.good y := fun _ hy => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact (h.2 i (h.1 ▸ hi)).1
theorem Holds.congr {l : List F} {n x x'} (h : Holds L l n x) (e : ∀ i < n, x i = x' i) : Holds L l n x' :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.trans (e i hi)⟩⟩
theorem holds_nil (x : ℕ → ZMod m) : Holds L ([] : List F) 0 x := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Holds.append {l l' : List F} {n n' x} (h : Holds L l n x) (h' : Holds L l' n' fun i => x (n + i)) : Holds L (l ++ l') (n + n') x := by
  refine ⟨by simp [h.1, h'.1], fun i hi => ?_⟩
  by_cases c : i < n
  · rw [List.getElem_append_left (by rw [h.1]; exact c)]; exact h.2 i c
  · rw [List.getElem_append_right (by rw [h.1]; omega)]
    have := h'.2 (i - l.length) (by rw [h.1]; omega)
    simp only [h.1] at this ⊢; rwa [Nat.add_sub_cancel' (by omega)] at this
theorem Holds.push {l : List F} {n x} (h : Holds L l n x) {y : F} (hy : L.good y ∧ L.val y = x n) : Holds L (l ++ [y]) (n + 1) x :=
  h.append ⟨rfl, fun i hi => by obtain rfl : i = 0 := (by omega); simpa using hy⟩
theorem Holds.drop {l : List F} {n x} (h : Holds L l n x) (k : ℕ) (hk : k ≤ n) : Holds L (l.drop k) (n - k) fun i => x (k + i) :=
  ⟨by simp [h.1], fun i hi => by simpa using h.2 (k + i) (by omega)⟩
theorem Holds.take {l : List F} {n x} (h : Holds L l n x) (k : ℕ) (hk : k ≤ n) : Holds L (l.take k) k x :=
  ⟨by simp [h.1, hk], fun i hi => by simpa using h.2 i (by omega)⟩
theorem elt_congr {x y : ℕ → ZMod m} {p q : ℕ} (e : ∀ c < N.val, x (p + c) = y (q + c)) : elt (N := N) a x p = elt a y q := by
  unfold elt; congr 1; funext c; exact e c.val c.isLt
theorem ext_elt {s : Slice F} {n x} (h : Holds L s.val n x) (i : Usize) (hi : N.val * i.val + N.val ≤ n) :
    extension.Ext.at N I s i ⦃ e => ExtIs L a e (elt a x (N.val * i.val)) ⦄ := by
  refine spec_mono (Ext.at_spec L a s i (h.1 ▸ hi) h.goods) fun e he => ?_
  convert he using 1
  unfold elt
  exact congrArg _ (funext fun c => ((h.2 _ (by have := c.isLt; omega)).2).symm)
end Refine.Helped.Tags
