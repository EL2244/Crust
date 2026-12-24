import Target.Shuffle
import Target.Thin
import Target.ThinTail
import Target.ShuffleEndA
/-! The explicit map has uniform challenges and is injective, but for four small terms. -/
namespace MlDsa.Target
open Skel Skel.Dist Classical
open Problems (unifT)
open FinSum (FinT univ card)
variable {T C : Type} [FinT T] [FinT C] [Nonempty C] [Ranked T] [Ranked C] {r : Nat} [NeZero r] {R w L a S K q : Nat} {c β : Rat}

theorem rounds_mono {i q n R : Nat} (h : i ≤ q) (hc : 0 < c) : (i : Rat) * ((((i + n : Nat) : Rat) / (2 * n)) ^ R / c + n * c) / 4 ≤
    q * ((((q + n : Nat) : Rat) / (2 * n)) ^ R / c + n * c) / 4 := by
  have n0 : (0 : Rat) ≤ (2 * (n : Rat))⁻¹ := inv_nonneg' (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  have i0 : (0 : Rat) ≤ ((i + n : Nat) : Rat) / (2 * n) := Rat.mul_nonneg Rat.natCast_nonneg n0
  have a : ((i + n : Nat) : Rat) / (2 * n) ≤ ((q + n : Nat) : Rat) / (2 * n) :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) n0
  have c0 := inv_nonneg' (Rat.le_of_lt hc)
  have b := Rat.mul_le_mul_of_nonneg_right (pow_le_pow_left i0 a R) c0
  have d := Rat.add_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n := R) i0) c0) (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt hc))
  exact Rat.mul_le_mul_of_nonneg_right (mul_le_mul' (Rat.natCast_le_natCast.2 h) (Rat.add_le_add_right.2 b) Rat.natCast_nonneg d)
    (by decide +kernel)
theorem sum_four {x y y' t p u v s : Rat} (h1 : x ≤ y + p + t) (h2 : p ≤ u) (h3 : y ≤ y' + (v + s)) : x ≤ y' + (t + u + v + s) := by grind
theorem sum_two {x y z v s s' : Rat} (h1 : x ≤ y + v) (h2 : y ≤ z + s) (h3 : s ≤ s') : x ≤ z + (v + s') := by grind
theorem E_add_const {α : Type} (d : Dist α) {f g : α → Rat} {e : Rat} (he : 0 ≤ e) (h : ∀ x, f x ≤ g x + e) : d.E f ≤ d.E g + e := by
  have a := E_mono d h
  have b := E_le_const d (f := fun _ => e) he fun _ _ => Rat.le_refl
  rw [E_add] at a
  exact Rat.le_trans a (Rat.add_le_add_left.2 b)

/-- The walk back finds the key in a slot. -/
theorem back_forth {lo : Nat} {size : C → Nat} (hs : ∀ c, lo ≤ size c) (hT : total T ≤ total C * lo) (hl : lo ≤ r)
    (l : List (Round (total C * r))) (v : C × Fin r) (hv : v.2 < size v.1) (k : T) : back w l size v = some k ↔ forth w l size k = v := by
  have hr := Nat.le_trans hT (Nat.mul_le_mul_left _ hl)
  have a : live size (place v) = true := by unfold live; rw [slot_place]; exact decide_eq_true hv
  have b : live size (start r C k) = true := live_low hs (by rw [start_val hr]; exact Nat.lt_of_lt_of_le (rank_lt k) hT)
  rw [back]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · split at h
    · next z =>
      have y : walk (live size) (shuffle l.reverse) w (place v) = start r C k :=
        Fin.ext (by rw [start_val hr, ← Option.some.inj h, rank_unrank _ z.2])
      have := walk_back (π' := shuffle l) (fun x => by have := shuffle_back l.reverse x; rwa [List.reverse_reverse] at this) a b y
      exact (congrArg slotOf this).trans (slot_place v)
    · cases h
  · rw [walk_back (shuffle_back l) b a (slot_inj (h.trans (slot_place v).symm)), start_val hr, if_pos ⟨hv, rank_lt k⟩, unrank_rank]
/-- For sizes in the band. -/
theorem walk_near {lo : Nat} {size : C → Nat} (hs : ∀ c, lo ≤ size c) (hT : total T ≤ total C * lo) (hl : lo ≤ r)
    (hq : total T + (total C * r - total C * lo) ≤ q) (hc : 0 < c) (hw : w < total C * r)
    (hβ : ((total C * r - total C * lo : Nat) : Rat) ≤ β * (total C * r - w : Nat)) {g : (T → C) → Rat} (hg : Test g) :
    (inj (slotOf (0 : Fin (total C * r))).1 (univ T) (shades r size)).E g ≤ (iid (unifT (Round (total C * r))) R).E (fun l =>
      if ∀ (k : T) v, back w l size v = some k ↔ forth w l size k = v then g fun k => (forth w l size k).1 else 0) + (total T * β ^ (w + 1) +
        q * ((((q + total C * r : Nat) : Rat) / (2 * (total C * r : Nat))) ^ R / c + (total C * r : Nat) * c) / 4) := by
  have H := lanes (T := T) hs hT hl
  have n : card (Fin (total C * r)) = total C * r := FinSum.card_fin _
  have a := walk_law H (0 : Fin (total C * r)) (β := β) (w := w) (by rw [n]; exact hw) (by
    rw [n, count_fin _ fun x => decide (total C * lo ≤ x), count_ge]; exact hβ) (g := fun ι => g fun k => (slotOf (ι k)).1) fun _ => hg _
  rw [inj_map (fun p => (slotOf p).1), card_total T] at a
  have b := shuffle_near (0 : Fin (total C * r)) H.nodup R hc (f := fun π =>
    if ∀ t : T, live size (walk (live size) π w (start r C t)) = true then g fun t => (slotOf (walk (live size) π w (start r C t))).1 else 0)
    (fun π => by dsimp only; split; exact hg _; exact ⟨Rat.le_refl, by decide⟩) fun π π' e => by simp only [walk_local H e]
  refine sum_two a (Rat.le_trans b (Rat.add_le_add_right.2 (E_mono _ fun l => ?_))) (rounds_mono (Nat.le_trans (reads_length ..) hq) hc)
  split
  · next ok =>
    have one : ∀ (k : T) v, back w l size v = some k ↔ forth w l size k = v := fun k v => by
      by_cases hv : v.2 < size v.1
      · exact back_forth hs hT hl l v hv k
      · rw [back, if_neg fun z => hv z.1]
        exact ⟨nofun, fun e => absurd (e ▸ of_decide_eq_true (ok k)) hv⟩
    rw [if_pos one]
    exact Rat.le_refl
  · split
    · exact (hg _).1
    · exact Rat.le_refl

theorem explicit_near (hr : r = a + a / S) (ha : a ≤ L) (hS : 8 ≤ S) (hK : 5 * K * S ^ 2 ≤ a) (hT : total T ≤ total C * (a - a / S))
    (hq : total T + total C * (2 * (a / S)) ≤ q) (hc : 0 < c) (hw : w < total C * r)
    (hβ : ((total C * (2 * (a / S)) : Nat) : Rat) ≤ β * (total C * r - w : Nat)) {g : (T → C) → Rat} (hg : Test g) :
    (unifT (T → C)).E g ≤ (explicit (T := T) (C := C) (r := r) R w L a).E (fun m =>
      if ∀ k v, m.2 v = some k ↔ m.1 k = v then g fun k => (m.1 k).1 else 0) +
      ((total T : Rat) * total T / (2 * (total C * L : Nat)) + total C * (2 / 2 ^ K) + total T * β ^ (w + 1) +
        q * ((((q + total C * r : Nat) : Rat) / (2 * (total C * r : Nat))) ^ R / c + (total C * r : Nat) * c) / 4) := by
  have d : a / S ≤ a := Nat.div_le_self a S
  have r0 := NeZero.ne r
  have ⟨hl, e', L0, la⟩ : a - a / S ≤ r ∧ r - (a - a / S) = 2 * (a / S) ∧ 0 < L ∧ a - a / S ≤ L := by generalize a / S = j at *; omega
  have e : total C * r - total C * (a - a / S) = total C * (2 * (a / S)) := by rw [← Nat.mul_sub, e']
  have β0 : 0 ≤ β := byContradiction fun z => by
    have p : (0 : Rat) < (total C * r - w : Nat) := Rat.natCast_pos.2 (by omega)
    have := Rat.mul_pos (show 0 < -β by grind) p
    have := Rat.le_trans Rat.natCast_nonneg hβ
    grind
  have t := thin (T := T) (slotOf (0 : Fin (total C * r))).1 (L := L) (a := a) L0
    (by rw [card_total, card_total]; exact Nat.le_trans hT (Nat.mul_le_mul_left _ la)) (shades r) (fun size => ∀ c, a - a / S ≤ size c ∧ size c ≤ a + a / S)
    (fun size h => ⟨fun c => shades_count c (hr ▸ (h c).2), by rw [card_total]; exact Nat.le_trans hT (shades_length (fun c => (h c).1) hl)⟩) hg
  have u := sizes_tail (C := C) ha hS hK
  rw [card_total T] at t
  rw [card_total C] at t u
  refine sum_four t u ?_
  have z : (0 : Rat) ≤ total T * β ^ (w + 1) +
      q * ((((q + total C * r : Nat) : Rat) / (2 * (total C * r : Nat))) ^ R / c + (total C * r : Nat) * c) / 4 :=
    Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg β0)) (Rat.le_trans (by simp [Rat.div_def]) (rounds_mono (Nat.zero_le q) hc))
  rw [explicit, drawn, E_bind, E_congr _ fun l => E_map .., E_comm]
  refine E_add_const _ z fun size => ?_
  split
  · next h => exact walk_near (fun c => (h c).1) hT hl (e ▸ hq) hc hw (e ▸ hβ) hg
  · exact Rat.add_nonneg (E_nonneg _ fun l => by split; exact (hg _).1; exact Rat.le_refl) z
end MlDsa.Target
