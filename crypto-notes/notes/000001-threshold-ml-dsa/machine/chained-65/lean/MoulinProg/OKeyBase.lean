import MoulinProg.ODef
import MoulinProg.OPartsCode
import MoulinProg.LBytes
/-! Scalar contracts on values, and small facts. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
namespace KeyP

theorem tabD {α : Type} {n k : Nat} (g : Nat → α) (d : α) (h : k < n) : (tab n g).getD k d = g k := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem tabL {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem wcut {a : Vec} {s o n : Nat} {f : Nat → Zp p} (h : Wd s a o n f) (k m u l : Nat) (hm : k + m ≤ n) (hu : u = o + s * k) (hl : l = s * m) :
    Wd s (slice a u l) 0 m fun i => f (k + i) := by
  have h1 := h.sub hm
  subst hu hl
  have := h1.slice (u := o + s * k) (l := s * m) (Nat.le_refl _) (Nat.le_refl _) h1.1
  rwa [Nat.sub_self] at this
theorem isV_of {a : Vec} {n : Nat} {f : Nat → Zp p} (hs : a.size = n) (h : ∀ j, j < n → rd a j = (f j).val) : IsV a n f := ⟨hs, h⟩
theorem to_val {r : Nat} {x : Zp p} (h : r < p ∧ (nat r : Zp p) = x) : r = x.val := by rw [← h.2, val_nat h.1]
theorem addE (hp : Md p) {a b : Nat} {x y : Zp p} (ha : a = x.val) (hb : b = y.val) : j_add.Does O [a, b, p] [] fun r _ => r = (x + y).val := by
  subst ha hb
  exact (j_add.spec O _ _ hp (val_lt x) (val_lt y)).mono fun r _ h => to_val (by rwa [nat_val, nat_val] at h)
theorem subE (hp : Md p) {a b : Nat} {x y : Zp p} (ha : a = x.val) (hb : b = y.val) : j_sub.Does O [a, b, p] [] fun r _ => r = (x - y).val := by
  subst ha hb
  exact (j_sub.spec O _ _ hp (val_lt x) (val_lt y)).mono fun r _ h => to_val (by rwa [nat_val, nat_val] at h)
theorem cenE {a : Nat} {x : FP} (ha : a = x.val) : j_cen.Does O [a] [] fun r _ => r = ((cenP x : Int) : Fq).val := by
  subst ha
  exact (j_cen.spec O _ (val_lt x)).mono fun r _ h => to_val (p := Fields.q) h
theorem ld8E {a : Vec} {o n k u : Nat} {f : Nat → Zp p} (h : Wd 8 a o n f) (ba : Bnd a 256) (hk : k < n) (hu : u = o + 8 * k) :
    load64.Does O [] [slice a u 8] fun r _ => r = (f k).val := by
  have := h.1
  exact (load64.spec O _ (size_slice (by omega)) ba.slice).mono fun r _ e => by rw [e.1, le_slice_zero (Nat.le_refl _), hu, h.2 k hk]
theorem ld4E {a : Vec} {o n k u : Nat} {f : Nat → Zp p} (h : Wd 4 a o n f) (ba : Bnd a 256) (hk : k < n) (hu : u = o + 4 * k) :
    load32.Does O [] [slice a u 4] fun r _ => r = (f k).val := by
  have := h.1
  exact (load32.spec O _ (size_slice (by omega)) ba.slice).mono fun r _ e => by rw [e.1, le_slice_zero (Nat.le_refl _), hu, h.2 k hk]
theorem and_bit {a b : Prop} [Decidable a] [Decidable b] : bit a &&& bit b = bit (a ∧ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [bit, ha, hb]
theorem size_y {th : Vec} {y : Y} (h : th.toList = bytesOf y) : th.size = 64 := by rw [size_of_toList h]; simp [bytesOf]
theorem rowV_eq (V : List (List Int)) (x : Nat → Zp p) (l : Nat) :
    lsum (List.range 2816) (fun k => (((V.getD l []).getD k 0 : Int) : Zp p) * x (0 + 1 * k)) = rowV V x l := by
  simp only [Nat.zero_add, Nat.one_mul]; rfl
end KeyP
end Threshold.JPf
