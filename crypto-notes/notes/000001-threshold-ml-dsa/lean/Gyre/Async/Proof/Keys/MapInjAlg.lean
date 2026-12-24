import Gyre.Async.Proof.Arith.KeyTrits
import Gyre.Async.Proof.Keys.Run
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith
theorem digit_inj {x y : Fin 3} (h : ((x.val : ℕ) : Fq) = (y.val : ℕ)) : x = y := by
  revert x y; decide +kernel
theorem pair_inj {x y x' y' : Fin 3} (h : 3 * (((x.val : ℕ) : Fq) - 1) + (((y.val : ℕ) : Fq) - 1) =
    3 * (((x'.val : ℕ) : Fq) - 1) + (((y'.val : ℕ) : Fq) - 1)) : x = x' ∧ y = y' := by
  revert x y x' y'; decide +kernel
theorem trit_digit {a : Fq} (h : a * (a * a) ≠ 0) : ∃ j : Fin 3, Key.tritOf a = ((j.val : ℕ) : Fq) - 1 := by
  obtain ⟨j, hj⟩ := Key.trit_moves a h
  exact ⟨j, by simpa using hj 0⟩
theorem trits_inj {a b a' b' : Fq} (h1 : a * (a * a) ≠ 0) (h2 : b * (b * b) ≠ 0) (h3 : a' * (a' * a') ≠ 0)
    (h4 : b' * (b' * b') ≠ 0) (h : 3 * Key.tritOf a + Key.tritOf b = 3 * Key.tritOf a' + Key.tritOf b') :
    Key.tritOf a = Key.tritOf a' ∧ Key.tritOf b = Key.tritOf b' := by
  obtain ⟨x, e1⟩ := trit_digit h1; obtain ⟨y, e2⟩ := trit_digit h2
  obtain ⟨x', e3⟩ := trit_digit h3; obtain ⟨y', e4⟩ := trit_digit h4
  rw [e1, e2, e3, e4] at h ⊢
  obtain ⟨rfl, rfl⟩ := pair_inj h
  exact ⟨rfl, rfl⟩
theorem root_step (k k' : Fin 3) : Key.ω ^ k'.val * Key.ω ^ (k - k').val = Key.ω ^ k.val := by
  revert k k'; decide +kernel
theorem slot_inj {a a' : Fq} {k k' : Fin 3} (h0 : a * (a * a) ≠ 0) (h : Key.ω ^ k.val * a = Key.ω ^ k'.val * a')
    (ht : Key.tritOf a = Key.tritOf a') : a = a' := by
  have e : a' = Key.ω ^ (k - k').val * a :=
    mul_left_cancel₀ (pow_ne_zero k'.val Key.ω_ne) (by rw [← h, ← mul_assoc, root_step])
  obtain ⟨j, hj⟩ := Key.trit_moves a h0
  have e0 := hj 0
  rw [Fin.val_zero, pow_zero, one_mul, ht, e, hj] at e0
  have := digit_inj (sub_left_inj.1 e0)
  rw [e, show k - k' = 0 from add_right_cancel this, Fin.val_zero, pow_zero, one_mul]
theorem nine_inj {x y : Fin 9} (h : ((((x.val : ℤ) + -4 : ℤ)) : Fq) = (((y.val : ℤ) + -4 : ℤ) : Fq)) : x = y := by
  revert x y; decide +kernel
theorem three_getD {l m n : ℕ} (x : Fin l → Fq) (y : Fin m → Fq) (z : Fin n → Fq) :
    (∀ i : Fin l, (List.ofFn x ++ List.ofFn y ++ List.ofFn z).getD i 0 = x i) ∧
    (∀ i : Fin m, (List.ofFn x ++ List.ofFn y ++ List.ofFn z).getD (l + i) 0 = y i) ∧
    ∀ i : Fin n, (List.ofFn x ++ List.ofFn y ++ List.ofFn z).getD (l + m + i) 0 = z i := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, Nat.add_assoc, Nat.add_sub_cancel_left]
theorem raw_inj {x y : Raw} (h : ∀ k < 3, x.blank.chunk k = y.blank.chunk k) : x = y := by
  have at' (p : ℕ) (hp : p < 3840) : (List.ofFn x.blank.s1 ++ List.ofFn x.blank.s2 ++ List.ofFn x.blank.ω).getD p 0 =
      (List.ofFn y.blank.s1 ++ List.ofFn y.blank.s2 ++ List.ofFn y.blank.ω).getD p 0 := by
    have := congrFun (h (p / 1280) (by omega)) ⟨p % 1280, Nat.mod_lt _ (by norm_num)⟩
    simpa only [Game.Blank.chunk, Nat.div_add_mod] using this
  obtain ⟨a1, a2, a3⟩ := three_getD x.blank.s1 x.blank.s2 x.blank.ω
  obtain ⟨b1, b2, b3⟩ := three_getD y.blank.s1 y.blank.s2 y.blank.ω
  refine Prod.ext (funext fun i => nine_inj ?_) (Prod.ext (funext fun i => nine_inj ?_) (funext fun i => ?_))
  · exact (a1 i).symm.trans ((at' _ (by omega)).trans (b1 i))
  · exact (a2 i).symm.trans ((at' _ (by omega)).trans (b2 i))
  · exact (a3 i).symm.trans ((at' _ (by omega)).trans (b3 i))
end Gyre.Async.Coupling
