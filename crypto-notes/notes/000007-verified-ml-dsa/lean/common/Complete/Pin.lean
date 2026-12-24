import Orc.GenHideA
/-! Draws that are taken again one by one, and a union of three events. -/
namespace MlDsa.Complete
open Skel Skel.Dist Classical

/-- L depends on the draw i in u through op i, and g does not depend on it. The mean of f over these draws is at most B. -/
theorem smooth {α I V : Type} [DecidableEq I] {d : Dist α} (hd : d.mass = 1) (e₀ : I → α) {U : List I} (hU : U.Nodup) (a : α)
    (op : I → α → V → V) {g : (I → α) → Rat} (h0 : ∀ v, 0 ≤ g v) (u : List I) (hn : u.Nodup)
    (hu : ∀ i ∈ u, i ∈ U ∧ ∀ v x, g (setAt v i x) = g v) (L : (I → α) → V) (hL : ∀ i ∈ u, ∀ v x, L (setAt v i x) = op i x (L (setAt v i a)))
    (f : V → Rat) {B : Rat} (hB : ∀ y, u.foldl (fun f i y => d.E fun x => f (op i x y)) f y ≤ B) :
    (prodF (fun _ => d) e₀ U).E (fun v => g v * f (L v)) ≤ (prodF (fun _ => d) e₀ U).E g * B := by
  induction u generalizing f L with
  | nil => rw [← E_mul_right]; exact E_mono _ fun v => Rat.mul_le_mul_of_nonneg_left (hB _) (h0 v)
  | cons i u ih =>
    have n := List.nodup_cons.1 hn
    have m := hu i List.mem_cons_self
    refine Rat.le_trans (le_of_eq' ?_) (ih n.2 (fun j hj => hu j (List.mem_cons_of_mem _ hj)) (fun v => L (setAt v i a)) (fun j hj v x => ?_) _ hB)
    · rw [Cover.Hid.resample hd e₀ hU m.1, E_comm]
      exact E_congr _ fun v => (E_congr _ fun x => by rw [m.2, hL i List.mem_cons_self]).trans (E_mul_left ..)
    · have c : j ≠ i := fun z => n.1 (z ▸ hj)
      rw [setAt_comm _ c, setAt_comm _ c, hL j (List.mem_cons_of_mem _ hj)]
/-- A pair is bad only if its first part is, or its second part is, or a third event happens that is rare for each good second part. -/
theorem three {α β : Type} (d : Dist α) (e : Dist β) (p : α → Bool) (q : β → Bool) (r s : α → β → Bool) {x y z : Rat}
    (hp : d.Pr p ≤ x) (hq : e.Pr q ≤ y) (hr : ∀ b, q b = false → d.Pr (r · b) ≤ z) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ a b, p a = false → r a b = false → s a b = false) : d.E (fun a => e.Pr (s a)) ≤ x + (y + z) := by
  have k : ∀ a b, ind (s a b) ≤ ind (p a) + (ind (q b) + if q b then 0 else ind (r a b)) := fun a b => by
    have := h a b
    revert this
    cases p a <;> cases q b <;> cases r a b <;> cases s a b <;> simp <;> decide +kernel
  have b : e.E (fun b => d.E fun a => if q b then 0 else ind (r a b)) ≤ z := E_le_const _ hz fun b _ => by
    cases c : q b
    · exact hr b c
    · exact Rat.le_trans (le_of_eq' (E_zero d)) hz
  have c : d.E (fun a => e.E fun _ => ind (p a)) ≤ x :=
    Rat.le_trans (E_mono _ fun A => E_le_const _ (ind_nonneg _) fun _ _ => Rat.le_refl) hp
  have f : d.E (fun _ => e.E fun b => ind (q b)) ≤ y := E_le_const _ hy fun _ _ => hq
  refine Rat.le_trans (E_mono _ fun a => E_mono _ (k a)) ?_
  simp only [E_add]
  rw [E_comm] at b
  grind
end MlDsa.Complete
