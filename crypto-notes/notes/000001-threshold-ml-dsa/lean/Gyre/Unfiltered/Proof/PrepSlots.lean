import Gyre.Unfiltered.Proof.PrepGood
import Gyre.Unfiltered.Proof.PrepNum
import Gyre.Unfiltered.Proof.PrepTail
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Prepare
open Classical Finset

variable {A : Mat} {bit bit' : ℕ → Fq} {slot : ℕ → ℕ} {β : Fin 2830 → Fin 23 → Fin 2} {ρ : Rest}

attribute [local irreducible] Coin.unif passing tail

theorem const_eq (m : ℤ) : (const m : Fq) = m := by simp [const]

theorem keep_eq {xi y lam : Vec 5 Fq} {lam' u r4 r23 : Vec 6 Fq} {ub b : ℕ → Vec 6 Fq}
    (hxi : ∀ c : Fin (5 * 256), num bit (23 * slot c) 23 = xi c)
    (hy : ∀ c : Fin (5 * 256), num bit (23 * slot c + 3) 20 - const 523776 = y c)
    (hlam : ∀ c : Fin (5 * 256), num bit (65090 + 5 * c) 5 - const 16 = lam c)
    (hlam' : ∀ c : Fin (6 * 256), num bit (71490 + 7 * c) 7 - const 64 = lam' c)
    (hu : ∀ c : Fin (6 * 256), num bit (82242 + 4 * c) 4 = u c)
    (hr4 : ∀ c : Fin (6 * 256), num bit (23 * slot (1280 + c)) 4 = r4 c)
    (hr23 : ∀ c : Fin (6 * 256), num bit (23 * slot (1280 + c)) 23 = r23 c)
    (hub : ∀ i < 4, ∀ c : Fin (6 * 256), bit (82242 + 4 * c + i) = ub i c)
    (hb : ∀ i < 23, ∀ c : Fin (6 * 256), bit (23 * slot (1280 + c) + i) = b i c) :
    keep A bit slot = tail xi lam (16 • (A.app (y - lam) + lam' + const 253696) + u) u r4 r23 ub b := by
  rw [← funext hxi, ← funext hy, ← funext hlam, ← funext hlam', ← funext hu, ← funext hr4, ← funext hr23]
  exact tail_congr _ _ _ _ _ _ (fun i hi => funext (hub i hi)) fun i hi => funext (hb i hi)

theorem keep_congr (h : ∀ i < 88386, bit i = bit' i) (hs : ∀ c < 2816, slot c < 2830) :
    keep A bit slot = keep A bit' slot := by
  have a (c : Fin (5 * 256)) : slot c < 2830 := hs c (by omega)
  have a' (c : Fin (6 * 256)) : slot (1280 + c) < 2830 := hs _ (by omega)
  refine keep_eq (fun c => num_congr h (by have := a c; omega)) (fun c => ?_) (fun c => ?_) (fun c => ?_)
    (fun c => num_congr h (by omega)) (fun c => num_congr h (by have := a' c; omega))
    (fun c => num_congr h (by have := a' c; omega)) (fun i hi c => h _ (by omega))
    fun i hi c => h _ (by have := a' c; omega)
  · rw [num_congr h (by have := a c; omega)]
  · rw [num_congr h (by omega)]
  · rw [num_congr h (by omega)]

theorem slot_lt {n m : ℕ} {p : Fin n → Prop} (h : passing m p = some slot) : ∀ c < m, slot c < n :=
  fun c hc => ((passing_spec h).1 c hc).1

theorem slots_congr (h : ∀ i < 88386, bit i = bit' i) : slots A bit = slots A bit' := by
  have e : factor bit = factor bit' := by
    funext i
    unfold factor
    rw [ones_congr h (by omega), ones_congr (len := 13) h (by omega)]
  unfold slots
  rw [e]
  refine bind_congr fun a => bind_congr fun f => bind_congr fun test => ?_
  cases hp : passing 2816 fun s => ¬ IsSquare (test s) with
  | none => rw [Option.elim_none, Option.elim_none]
  | some slot => exact keep_congr h (slot_lt hp)

theorem Fits.bit_slot (hf : Fits bit β ρ) {s : ℕ} (hs : s < 2830) {i : ℕ} (hi : i < 23) :
    bit (23 * s + i) = ((numOf (nth β s) / 2 ^ i % 2 : ℕ) : Fq) := by
  rw [nth_of_lt _ hs, hf.slot ⟨s, hs⟩ ⟨i, hi⟩]
  exact congrArg Nat.cast (bit_of_number (β ⟨s, hs⟩) ⟨i, hi⟩).symm

theorem keep_after (hf : Fits bit β ρ) (hs : ∀ c < 2816, slot c < 2830) :
    Eqv (whole Coin.call (keep A bit slot)) (after A ρ fun c => nth β (slot c)) := by
  have a (c : Fin (5 * 256)) : slot c < 2830 := hs c (by omega)
  have a' (c : Fin (6 * 256)) : slot (1280 + c) < 2830 := hs _ (by omega)
  rw [keep_eq (xi := fun c => numOf (nth β (slot c)))
    (y := fun c => (numOf (nth β (slot c)) / 8 : ℕ) - 523776)
    (lam := fun c => ((-16 + (ρ.1 c).val : ℤ) : Fq)) (lam' := fun c => ((-64 + (ρ.2.1 c).val : ℤ) : Fq))
    (u := fun c => ((ρ.2.2 c).val : Fq)) (r4 := fun c => ((numOf (nth β (slot (1280 + c))) % 16 : ℕ) : Fq))
    (r23 := fun c => (numOf (nth β (slot (1280 + c))) : Fq))
    (ub := fun i c => ((ρ.2.2 c).val / 2 ^ i % 2 : ℕ))
    (b := fun i c => (numOf (nth β (slot (1280 + c))) / 2 ^ i % 2 : ℕ))
    (fun c => num_whole (numOf_lt _) fun j hj => hf.bit_slot (a c) hj) (fun c => ?_) (fun c => ?_) (fun c => ?_)
    (fun c => num_whole (ZMod.val_lt _) (hf.u c)) (fun c => ?_)
    (fun c => num_whole (numOf_lt _) fun j hj => hf.bit_slot (a' c) hj) (fun i hi c => hf.u c i hi)
    fun i hi c => hf.bit_slot (a' c) hi]
  · exact tail_shows _ _ _ _ _ _ _ _
  · have hlt := numOf_lt (nth β (slot c))
    rw [num_eq (s := 3) (W := numOf (nth β (slot c))) fun j hj => by
      rw [Nat.add_assoc, hf.bit_slot (a c) (by omega)], Nat.mod_eq_of_lt (by omega), const_eq]
    norm_num
  · rw [num_whole (ρ.1 c).isLt (hf.lam c), const_eq]
    push_cast
    ring
  · rw [num_whole (ρ.2.1 c).isLt (hf.lam' c), const_eq]
    push_cast
    ring
  · rw [num_eq (s := 0) (W := numOf (nth β (slot (1280 + c)))) fun j hj => by
      rw [hf.bit_slot (a' c) (by omega), Nat.zero_add], pow_zero, Nat.div_one]
    rfl

theorem Fits.ones_slot (hf : Fits bit β ρ) (s : Fin 2830) {o len : ℕ} (h : o + len ≤ 23) :
    ones bit (23 * s + o) len = ((∑ i ∈ range len, (nth (β s) (o + i)).val : ℕ) : Fq) := by
  rw [Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : o + j < 23 := by have := mem_range.1 hj; omega
  rw [Nat.add_assoc, nth_of_lt _ hj']
  exact hf.slot s ⟨o + j, hj'⟩

theorem Fits.test_eq (hf : Fits bit β ρ) (a : Fin 2830 → Fq) :
    ((fun s : Fin 2830 => nth ((fun i : Fin 5660 => nth a (i / 2)) * factor bit) (2 * s)) *
      fun s : Fin 2830 => nth ((fun i : Fin 5660 => nth a (i / 2)) * factor bit) (2 * s + 1)) - 0
      = fun s => a s ^ 2 * slotX (β s) := by
  funext s
  have e0 : 2 * s.val / 2 = s := by omega
  have e1 : (2 * s.val + 1) / 2 = s := by omega
  have low := hf.ones_slot s (o := 0) (len := 13) (by omega)
  have top := hf.ones_slot s (o := 13) (len := 10) (by omega)
  simp only [Nat.add_zero, Nat.zero_add] at low
  rw [sub_zero, Pi.mul_apply, nth_of_lt _ (show 2 * s.val < 5660 by omega),
    nth_of_lt _ (show 2 * s.val + 1 < 5660 by omega), Pi.mul_apply, Pi.mul_apply]
  unfold factor slotX
  dsimp only
  rw [e0, e1, nth_of_lt a s.isLt, if_pos (by omega), if_neg (by omega), low, top, const_eq, const_eq, const_eq]
  push_cast
  ring

theorem slots_form (hf : Fits bit β ρ) : Eqv (whole Coin.call (slots A bit))
    (Coin.unif (Fin 5660 → Fq) >>= fun g => cons (List.ofFn g) (Coin.unif (Fin 2830 → Fq) >>= fun a =>
      tested A ρ (fun s => a s ^ 2 * slotX (β s), (passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (β s))).map
        fun slot (c : Fin 2816) => nth β (slot c)))) := by
  unfold slots
  rw [whole_fresh]
  refine (Eqv.bind_right fun a _ => whole_product Coin.call _ _ _).trans
    ((Eqv.comm _ _ _).trans (Eqv.bind_right fun g _ => ?_))
  rw [cons_bind]
  refine Eqv.bind_right fun a _ => Eqv.cons ?_ _
  rw [whole_multiply, hf.test_eq a]
  refine Eqv.cons ?_ _
  dsimp only
  cases hp : passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (β s)) with
  | none => exact Eqv.refl _
  | some slot => exact keep_after hf (slot_lt hp)

end Gyre.Unfiltered.Prepare
