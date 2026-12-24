import Sponge.Spend
import Lang.CostSound
import Lang.Trace
/-! A static bound on the calls of the permutation that the hash events of a run need. -/
namespace Threshold.Sponge
open Skel Lang

/-- (x, y): at most x + y ⌊L / 136⌋ calls, if arrays without a bound in Γ have at most L entries. -/
def spent : Sizes → Stmt → Option (Nat × Nat)
  | Γ, .seq a b => (spent Γ a).bind fun x => (spent Γ b).map fun y => (x.1 + y.1, x.2 + y.2)
  | Γ, .ite _ a b => (spent Γ a).bind fun x => (spent Γ b).map fun y => (max x.1 y.1, max x.2 y.2)
  | Γ, .for _ lo hi body => (spent Γ body).bind fun x => (times lo hi x.1).bind fun u => (times lo hi x.2).map (u, ·)
  | Γ, .call h body _ _ _ arrs => spent (h.sizes (arrs.map (·.bound Γ))) body
  | Γ, .xof d dst parts => (dst.bound Γ).bind fun n =>
    let o := parts.countP (·.bound Γ == none)
    let k := (parts.map fun y => (y.bound Γ).getD 0).sum
    if d = .shake128 → o = 0 ∧ k < 168 then some (hashCost d k n + o, o) else none
  | _, _ => some (0, 0)
theorem hashCost_open (d : Dom) (a b L : Nat) : ∀ o, hashCost d (a + o * L) b ≤ hashCost d a b + o + o * (L / 136)
  | 0 => by simp
  | o + 1 => by
    have h1 := hashCost_add d (a + o * L) L b
    have h2 := hashCost_open d a b L o
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc]; omega
theorem times_le {lo hi : Expr} {x u l h : Nat} {s : Lang.St} (e : times lo hi x = some u) (hl : lo.eval s = some l) (hh : hi.eval s = some h) :
    (h - l) * x ≤ u := by
  unfold times at e
  split at e
  · cases e; exact Nat.le_refl _
  · split at e
    · cases e; cases hl; cases hh; exact Nat.le_refl _
    · cases e; cases hh; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
    · cases e

variable {L : Nat}
/-- The arrays keep to their bounds, or to L. -/
def Sz (L : Nat) (Γ : Sizes) (s : Lang.St) : Prop := ∀ a, (s.arr a).size ≤ (Γ.getD a none).getD L
theorem Sz.change {Γ s} (h : Sz L Γ s) (a : Nat) (f : Array Nat → Array Nat) (hf : ∀ x, (f x).size = x.size) : Sz L Γ (s.change a f) :=
  fun b => by rw [size_arr_change s a b f hf]; exact h b
theorem Sz.write {Γ s} (h : Sz L Γ s) (r : Region) (b : Array Nat) : Sz L Γ (s.write r b) := h.change _ _ fun _ => size_splice' ..
theorem Sz.back {Γ} (t : Lang.St) (j : Nat) (ps : List Arr) (rs : List Region) {s} (h : Sz L Γ s) : Sz L Γ (back t j ps rs s) := by
  induction ps generalizing j rs s with
  | nil => exact h
  | cons p ps ih =>
    cases rs with
    | nil => exact h
    | cons r rs => refine ih _ _ ?_; split; exact h.write _ _; exact h
inductive Und (L : Nat) : Sizes → List (Array Nat) → Prop
  | nil : Und L [] []
  | cons {b Γ x l} : x.size ≤ b.getD L → Und L Γ l → Und L (b :: Γ) (x :: l)
theorem Und.append {Γ Δ l k} (h : Und L Γ l) (h' : Und L Δ k) : Und L (Γ ++ Δ) (l ++ k) := by
  induction h with
  | nil => exact h'
  | cons hb _ ih => exact .cons hb ih
theorem Und.get {Γ l} (h : Und L Γ l) (a : Nat) : (l.getD a #[]).size ≤ (Γ.getD a none).getD L := by
  induction h generalizing a with
  | nil => exact Nat.zero_le _
  | cons hb _ ih =>
    cases a with
    | zero => exact hb
    | succ a => exact ih a
theorem Sz.frame {ps as} (hu : Und L ps as) (h : Head) (vs : List Nat) : Sz L (h.sizes ps) (h.frame vs as) := fun a => by
  have hl : ∀ l : List Arr, Und L (l.map fun l => some (l.size.getD 0)) (l.map fun l => zeros (l.size.getD 0)) := fun l => by
    induction l with
    | nil => exact .nil
    | cons x l ih => exact .cons (by simp [zeros]) ih
  have := (hu.append (hl h.locals)).get a
  simpa [Head.frame, Head.sizes, Lang.St.arr, List.getD_eq_getElem?_getD] using this

theorem und_ins : ∀ {Γ : Sizes} {ins : List Bytes}, Γ.length = ins.length →
    (∀ j b, ins[j]? = some b → b.length ≤ (Γ.getD j none).getD L) → Und L Γ (ins.map (·.toArray))
  | [], [], _, _ => .nil
  | _ :: _, b :: _, hl, h => .cons (h 0 b rfl) (und_ins (Nat.succ.inj hl) fun j => h (j + 1))
end Threshold.Sponge
