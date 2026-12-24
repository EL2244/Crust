import Refine.OgiveGame.Statement.Programs
/-! # Wires as linear forms

A form is a number. For group e, its bit 1024 e stands for the constant, bit 1024 e + 1 + f for random wire f, and bit 1024 e + 256 + t for gate t. -/
namespace Refine.Ogive.Play.Kit
open Finset
open _root_.Ogive.Wires (Wire Store)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0
theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by revert a b; decide
theorem bit_decide (z : ZMod 2) : bit (decide (z = 1)) = z := by revert z; decide
theorem bit_one {b : Bool} : bit b = 1 ↔ b := by revert b; decide
def atom (rand gate : ℕ → Bool) (a : ℕ) : Bool := if a = 0 then true else if a < 256 then rand (a - 1) else gate (a - 256)
def val (x : ℕ → Bool) (e u : ℕ) : ZMod 2 := ∑ a ∈ range 1024, bit (u.testBit (1024 * e + a) && x a)
/-- The form of one atom at all three groups, and the part of a form at one group. -/
def spread (a : ℕ) : ℕ := 2 ^ a ||| 2 ^ (1024 + a) ||| 2 ^ (2048 + a)
def part (h u : ℕ) : ℕ := u &&& (2 ^ 1024 - 1) <<< (1024 * h)
variable (x : ℕ → Bool) {e : ℕ}
theorem val_zero : val x e 0 = 0 := by simp [val, bit]
theorem val_xor (u v : ℕ) : val x e (u ^^^ v) = val x e u + val x e v := by
  simp only [val, ← sum_add_distrib, ← bit_xor, Nat.testBit_xor, Bool.and_xor_distrib_right]
theorem val_single {u a : ℕ} (ha : a < 1024) (h : ∀ b < 1024, u.testBit (1024 * e + b) = decide (b = a)) : val x e u = bit (x a) := by
  rw [val, sum_eq_single a (fun b hb ne => by rw [h b (mem_range.1 hb)]; simp [ne, bit]) (by simp [ha]), h a ha]; simp
theorem val_spread (he : e < 3) {a : ℕ} (ha : a < 1024) : val x e (spread a) = bit (x a) := val_single x ha fun b hb => by
  simp only [spread, Nat.testBit_or, Nat.testBit_two_pow, ← Bool.decide_or]
  exact decide_eq_decide.2 (by omega)
theorem val_one : val x e 1 = bit (decide (e = 0) && x 0) := by
  by_cases h : e = 0
  · subst h
    simpa using val_single x (u := 1) (e := 0) (a := 0) (by omega) fun b _ => by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; exact decide_eq_decide.2 (by omega)
  · refine (sum_eq_zero fun b _ => ?_).trans (by simp [h, bit])
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_false (by omega)]; rfl
theorem val_part (h u : ℕ) : val x e (part h u) = if h = e then val x e u else 0 := by
  have key (b) (hb : b < 1024) : (part h u).testBit (1024 * e + b) = (u.testBit (1024 * e + b) && decide (h = e)) := by
    rw [part, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← Bool.decide_and]
    exact congrArg _ (decide_eq_decide.2 (by omega))
  split <;> rename_i k
  · exact sum_congr rfl fun b hb => by rw [key b (mem_range.1 hb), decide_eq_true k, Bool.and_true]
  · exact sum_eq_zero fun b hb => by rw [key b (mem_range.1 hb), decide_eq_false k, Bool.and_false]; rfl
theorem val_rand (rand gate : ℕ → Bool) (he : e < 3) {f : ℕ} (hf : f < 255) : val (atom rand gate) e (spread (1 + f)) = bit (rand f) := by
  rw [val_spread _ he (by omega), atom, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem val_gate (rand gate : ℕ → Bool) (he : e < 3) {t : ℕ} (ht : t < 768) : val (atom rand gate) e (spread (256 + t)) = bit (gate t) := by
  rw [val_spread _ he (by omega), atom, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

/-- The form of a wire of the model, and the test that its numbers fit. -/
def form : Wire → ℕ
  | .zero => 0 | .one => 1 | .rand f => spread (1 + f) | .only f g => part g (spread (1 + f)) | .gate t => spread (256 + t)
  | .add x y => form x ^^^ form y
def fits : Wire → Bool
  | .zero | .one => true | .rand f | .only f _ => f < 255 | .gate t => t < 768 | .add x y => fits x && fits y
theorem piece_form {J : ℕ} (g : Fin 3) (s : Store J) (n : Fin J) {w : Wire} (h : fits w) :
    w.piece g s n = val (atom (s.bit · n = 1) (s.z · n = 1)) g (form w) := by
  induction w with
  | zero => exact (val_zero _).symm
  | one =>
    rw [form, val_one, Wire.piece]
    fin_cases g <;> rfl
  | rand f => rw [form, val_rand _ _ g.2 (of_decide_eq_true h), bit_decide]; rfl
  | «only» f g' =>
    rw [form, val_part, val_rand _ _ g.2 (of_decide_eq_true h), bit_decide, Wire.piece]
    by_cases k : g = g'
    · rw [if_pos k, if_pos (congrArg _ k.symm)]
    · rw [if_neg k, if_neg fun q => k (Fin.ext q.symm)]; rfl
  | gate t => rw [form, val_gate _ _ g.2 (of_decide_eq_true h), bit_decide]; rfl
  | add x y a b =>
    rw [fits, Bool.and_eq_true] at h
    rw [form, val_xor, ← a h.1, ← b h.2]; rfl
end Refine.Ogive.Play.Kit
