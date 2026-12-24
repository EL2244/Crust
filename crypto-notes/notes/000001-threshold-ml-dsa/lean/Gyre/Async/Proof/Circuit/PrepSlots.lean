import Gyre.Async.Proof.Arith.Key
import Gyre.Async.Proof.Arith.PrepGood
import Gyre.Async.Proof.Arith.PrepNum
import Gyre.Async.Proof.Arith.PrepSlots
import Gyre.Async.Proof.Circuit.PrepTail
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Prep
open Classical Finset
open Gyre.Async.Arith.Prepare (num ones factor cons numOf cons_bind const_eq nth_of_lt num_eq num_whole num_congr ones_congr bit_of_number numOf_lt slot_lt)

variable {A : Arith.Mat} {bit bit' coef : ℕ → Fq} {slot : ℕ → ℕ} {β : Fin 2830 → Fin 23 → Fin 2} {ρ : Rest} {δ : Nines}

attribute [local irreducible] Coin.unif passing tail

theorem keep_eq {xi y lam : Vec 5 Fq} {lam' u r4 r23 : Vec 6 Fq} {ub b : ℕ → Vec 6 Fq}
    (hxi : ∀ c : Fin (5 * 256), num bit (23 * slot c) 23 = xi c)
    (hy : ∀ c : Fin (5 * 256), num bit (23 * slot c + 3) 20 - const 523776 = y c)
    (hlam : ∀ c : Fin (5 * 256), coef c + 9 • num bit (65090 + 6 * c) 6 - const 284 = lam c)
    (hlam' : ∀ c : Fin (6 * 256), coef (1280 + c) + 9 • bit (72770 + c) - const 5 = lam' c)
    (hu : ∀ c : Fin (6 * 256), num bit (74306 + 4 * c) 4 = u c)
    (hr4 : ∀ c : Fin (6 * 256), num bit (23 * slot (1280 + c)) 4 = r4 c)
    (hr23 : ∀ c : Fin (6 * 256), num bit (23 * slot (1280 + c)) 23 = r23 c)
    (hub : ∀ i < 4, ∀ c : Fin (6 * 256), bit (74306 + 4 * c + i) = ub i c)
    (hb : ∀ i < 23, ∀ c : Fin (6 * 256), bit (23 * slot (1280 + c) + i) = b i c) :
    keep A bit coef slot = tail xi lam (16 • (A.app (y - lam) + lam' + const 261880) + u) u r4 r23 ub b := by
  rw [← funext hxi, ← funext hy, ← funext hlam, ← funext hlam', ← funext hu, ← funext hr4, ← funext hr23]
  exact tail_congr _ _ _ _ _ _ (fun i hi => funext (hub i hi)) fun i hi => funext (hb i hi)

theorem keep_congr (h : ∀ i < 80450, bit i = bit' i) (hs : ∀ c < 2816, slot c < 2830) :
    keep A bit coef slot = keep A bit' coef slot := by
  have a (c : Fin (5 * 256)) : slot c < 2830 := hs c (by omega)
  have a' (c : Fin (6 * 256)) : slot (1280 + c) < 2830 := hs _ (by omega)
  refine keep_eq (fun c => num_congr h (by have := a c; omega)) (fun c => ?_) (fun c => ?_) (fun c => ?_)
    (fun c => num_congr h (by omega)) (fun c => num_congr h (by have := a' c; omega))
    (fun c => num_congr h (by have := a' c; omega)) (fun i hi c => h _ (by omega))
    fun i hi c => h _ (by have := a' c; omega)
  · rw [num_congr h (by have := a c; omega)]
  · rw [num_congr h (by omega)]
  · rw [h _ (by omega)]

theorem tests_congr (h : ∀ i < 80450, bit i = bit' i) (f : Fin 5660 → Fq) : tests A bit coef f = tests A bit' coef f := by
  unfold tests
  refine bind_congr fun test => ?_
  cases hp : passing 2816 fun s => ¬ IsSquare (test s) with
  | none => rw [Option.elim_none, Option.elim_none]
  | some slot => exact keep_congr h (slot_lt hp)

theorem slots_congr (h : ∀ i < 80450, bit i = bit' i) (t t2 : Fin 5635 → Fq) : slots A t t2 bit = slots A t t2 bit' := by
  have e : factor bit = factor bit' := by
    funext i
    unfold factor
    rw [ones_congr h (by omega), ones_congr (len := 13) h (by omega)]
  unfold slots
  simp only [e, tests_congr h]

theorem Fits.bit_slot (hf : Fits bit β ρ) {s : ℕ} (hs : s < 2830) {i : ℕ} (hi : i < 23) :
    bit (23 * s + i) = ((numOf (nth β s) / 2 ^ i % 2 : ℕ) : Fq) := by
  rw [nth_of_lt _ hs, hf.slot ⟨s, hs⟩ ⟨i, hi⟩]
  exact congrArg Nat.cast (bit_of_number (β ⟨s, hs⟩) ⟨i, hi⟩).symm

theorem keep_after (hf : Fits bit β ρ) (hd : Digits coef δ) (hs : ∀ c < 2816, slot c < 2830) :
    Eqv (whole Coin.call (keep A bit coef slot)) (after A ρ δ fun c => nth β (slot c)) := by
  have a (c : Fin (5 * 256)) : slot c < 2830 := hs c (by omega)
  have a' (c : Fin (6 * 256)) : slot (1280 + c) < 2830 := hs _ (by omega)
  rw [keep_eq (xi := fun c => numOf (nth β (slot c)))
    (y := fun c => (numOf (nth β (slot c)) / 8 : ℕ) - 523776)
    (lam := fun c => ((-288 + ((δ.1 c).val + 9 * (ρ.1 c).val : ℕ) : ℤ) : Fq))
    (lam' := fun c => ((-9 + ((δ.2 c).val + 9 * (ρ.2.1 c).val : ℕ) : ℤ) : Fq))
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
  · rw [num_whole (ρ.1 c).isLt (hf.lam c), const_eq, hd.lam, nsmul_eq_mul]
    push_cast
    ring
  · rw [hf.lam', const_eq, hd.lam', nsmul_eq_mul]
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

theorem tests_form (hf : Fits bit β ρ) (hd : Digits coef δ) (a : Fin 2830 → Fq) :
    Eqv (whole Coin.call (tests A bit coef ((fun i : Fin 5660 => nth a (i / 2)) * factor bit)))
      (tested A ρ δ (fun s => a s ^ 2 * slotX (β s), (passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (β s))).map
        fun slot (c : Fin 2816) => nth β (slot c))) := by
  unfold tests
  rw [whole_multiply, hf.test_eq a]
  refine Prepare.Eqv.cons ?_ _
  dsimp only
  cases hp : passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (β s)) with
  | none => exact Eqv.refl _
  | some slot => exact keep_after hf hd (slot_lt hp)

theorem append_open {m n : ℕ} (x y l : Fin m → Fq) (x' y' l' : Fin n → Fq) :
    Fin.append x x' * Fin.append y y' - Fin.append l l' = Fin.append (x * y - l) (x' * y' - l') :=
  funext fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem keep_coef {coef' : ℕ → Fq} (h : ∀ c < 2816, coef c = coef' c) : keep A bit coef slot = keep A bit coef' slot :=
  keep_eq (fun _ => rfl) (fun _ => rfl) (fun c => by rw [h _ (by omega)]) (fun c => by rw [h _ (by omega)]) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl

def cubed (A : Arith.Mat) (bit : ℕ → Fq) (s : Fin 5635 → Fq) (o : Option (Fin 5632 → Fq)) : Coin.P Prepare.Seen :=
  Coin.unif (Fin 5660 → Fq) >>= fun g => Coin.unif (Fin 2830 → Fq) >>= fun a => Prepare.cons (List.ofFn (Fin.append g s))
    (o.elim (pure ([], none)) fun trits =>
      whole Coin.call (tests A bit (Key.coefOf trits) ((fun i : Fin 5660 => nth a (i / 2)) * factor bit)))

attribute [local irreducible] tests in
theorem slots_form (t : Fin 5635 → Fq) : Eqv (whole Coin.call (slots A t (t * t) bit))
    (cubed A bit (fun i => t i * (t i * t i)) ((passing 5632 fun i => t i * (t i * t i) ≠ 0).map
      fun place (i : Fin 5632) => Key.tritOf (nth t (place i)))) := by
  unfold slots cubed
  rw [whole_fresh]
  refine Eqv.trans (Eqv.bind_right fun a _ => ?_) (Eqv.comm _ _ _)
  rw [whole_fresh]
  refine Eqv.trans (Eqv.of_eq (bind_congr fun l => ?_))
    (Eqv.unif_equiv (Equiv.subLeft ((fun i : Fin 5660 => nth a (i / 2)) * factor bit)) _).symm
  rw [whole_multiply, append_open, sub_zero]
  simp only [Fin.append_left, Fin.append_right, Equiv.subLeft_apply]
  unfold Prepare.cons
  refine congrArg₂ _ rfl ?_
  have e : (fun i => ((fun i : Fin 5660 => nth a (i / 2)) * factor bit - l) i • (1 : Fq) + l i) =
      (fun i : Fin 5660 => nth a (i / 2)) * factor bit := funext fun i => by simp
  rw [e]
  show whole Coin.call ((passing 5632 fun i => t i * (t i * t i) ≠ 0).elim _ _) = _
  cases passing 5632 fun i => t i * (t i * t i) ≠ 0 with
  | none => rfl
  | some place =>
    have ht (j : ℕ) : tritAt t (t * t) (fun i => (t * (t * t)) i) j = Key.tritOf (nth t j) := by
      simp only [tritAt, show (fun i => (t * (t * t)) i) = t * (t * t) from rfl, Key.nth_mul, Key.tritOf, smul_eq_mul]
    simp only [Option.elim_some, Option.map_some, ht]
    refine congrArg (whole Coin.call) ?_
    unfold tests
    refine bind_congr fun test => congrArg _ (funext fun slot => keep_coef fun c hc => ?_)
    rw [Key.coefOf, nth_of_lt _ (show 2 * c < 5632 by omega), nth_of_lt _ (show 2 * c + 1 < 5632 by omega)]

end Gyre.Async.Circuit.Prep
