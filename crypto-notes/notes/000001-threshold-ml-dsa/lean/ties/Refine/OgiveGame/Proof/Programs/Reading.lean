import Refine.OgiveGame.Statement.Programs
import Refine.Ogive.Proof.Bytes.Bits
/-! # Bytes of a stream as numbers -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common
open Rust (le fix number)
open Fips204 (part)
open Refine.Mldsa (read)

theorem read_len (x : Stream) (a n : ℕ) : (read x a n).length = n := by simp [Mldsa.read]
theorem part_read (x : Stream) {a k n : ℕ} (h : a + k ≤ n) : part (read x 0 n) a k = read x a k := by
  refine List.ext_getElem (by simp [Fips204.part, Mldsa.read]; omega) fun i _ _ => ?_
  simp [Fips204.part, Mldsa.read]
theorem ofFn_fix {n : ℕ} {b : Bytes} (h : n ≤ b.length) : List.ofFn (fix n b) = b.take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  have : i < b.length := by simp at h1; omega
  simp [fix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
theorem le_ofFn {n : ℕ} (x : Rime.B n) : Rime.le x = number (List.ofFn x) := by
  induction n with
  | zero => simp [Rime.le, number]
  | succ n ih =>
    have := ih fun i => x i.succ
    simp only [Rime.le, number, List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, Fin.sum_univ_succ] at this ⊢
    rw [← this, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Nat.cast_ofNat]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem le_fix {n : ℕ} {b : Bytes} (h : n ≤ b.length) : Rime.le (fix n b) = number (b.take n) := by rw [le_ofFn, ofFn_fix h]
theorem le_cell (x : Stream) (n m : ℕ) : Rime.le (cell x n m) = number (read x (n * m) n) := by
  rw [cell, le_fix (read_len ..).ge, List.take_of_length_le (read_len ..).le]
theorem num_read (x : Stream) {n m N : ℕ} (h : n * m + n ≤ N) : num (read x 0 N) (n * m) n = Rime.le (cell x n m) := by
  rw [num, part_read x h, le_cell]
theorem field_eq (b : Bytes) (a w : ℕ) : field b a w = number b / 2 ^ a % 2 ^ w := Nat.eq_of_testBit_eq fun e => by
  rw [field_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, number_testBit, Nat.add_comm]
theorem field_take (b : Bytes) {a w n : ℕ} (h : a + w ≤ 8 * n) : field (b.take n) a w = field b a w := Nat.eq_of_testBit_eq fun e => by
  have := bitAt_part b 0 n (a + e)
  simp only [Fips204.part, List.drop_zero, Nat.mul_zero, Nat.zero_add] at this
  rw [field_testBit, field_testBit, this]
  by_cases c : e < w
  · simp [show a + e < 8 * n by omega]
  · simp [c]
theorem upTo_ofFn {α : Type} (n : ℕ) (f : ℕ → α) : upTo n f = List.ofFn fun i : Fin n => f i :=
  List.ext_getElem (by simp [upTo]) fun i _ _ => by simp [upTo]
/-- The half-bytes of a string, the low half first. -/
theorem nibbles (b : Bytes) : upTo (2 * b.length) (fun m => field b (4 * m) 4) = b.flatMap fun x => [x.val % 16, x.val / 16] := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    have lt := x.2
    have e (a : ℕ) : field (x :: b) (8 + a) 4 = field b a 4 := by
      rw [field_eq, field_eq, number, List.map_cons, Nat.ofDigits_cons, pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      show (x.val + 256 * number b) / 256 = _
      omega
    have n : number (x :: b) = x.val + 256 * number b := by rw [number, List.map_cons, Nat.ofDigits_cons]; rfl
    rw [List.flatMap_cons, ← ih, List.length_cons, show 2 * (b.length + 1) = 2 * b.length + 1 + 1 from rfl, upTo, upTo, List.range_succ_eq_map,
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.cons_append, List.nil_append, Function.comp_def]
    congr 1
    · rw [field_eq, n]; omega
    congr 1
    · rw [field_eq, n]
      show (x.val + 256 * number b) / 16 % 16 = _
      omega
    exact List.map_congr_left fun m _ => by rw [← e]; congr 1; omega

/-! ## Pads, the shift and masks -/
theorem val_cast {m k : ℕ} [NeZero m] (h : k < m) : ((k : ℕ) : ZMod m).val = k := ZMod.val_natCast_of_lt h
theorem pad_eq (ρ : Row) (hρ : ρ ∈ rows) (b : Bytes) (hb : b.length = ρ.padBytes) : ρ.pad b =
    (if ρ.Even then some ((model ρ).plainPad ρ.w (fix _ b)) else (model ρ).digitPad (fix _ b, fix _ (b.drop 384))).map vals := by
  unfold Row.pad Row.padBytes at *
  dsimp only
  split
  · rename_i h
    rw [if_pos h, Row.h, if_pos h] at hb
    have m : (model ρ).m = 2 ^ ρ.w := by rcases h with h | h <;> simp [_root_.Ogive.Row.m, model, Row.w, h]
    rw [Option.map_some, upTo_ofFn, vals]
    refine congrArg _ (congrArg _ (funext fun p => ?_))
    rw [_root_.Ogive.Row.plainPad, val_cast ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_eq m.symm), le_fix hb.ge, List.take_of_length_le hb.le, field_eq]
  · rename_i h
    rw [if_neg h] at hb
    have L : ρ.L ≠ 0 := fun e => h (.inl e)
    have m : (model ρ).m = 16 * ρ.L := if_neg L
    have d : List.ofFn (fix 1100 (b.drop 384)) = b.drop 384 := by
      rw [ofFn_fix (by simp [hb]), List.take_of_length_le (by simp [hb])]
    unfold _root_.Ogive.Row.digitPad
    simp only [d, List.length_map, show (model ρ).L = ρ.L from rfl]
    split
    · rename_i c
      rw [if_neg (by omega), Option.map_some, upTo_ofFn, vals]
      refine congrArg _ (congrArg _ (funext fun p => ?_))
      have a := Nat.mod_lt (Rime.le (fix 384 b) / 16 ^ p.val) (show 0 < 16 by omega)
      have a' (k : ℕ) := Nat.mod_lt k (Nat.pos_of_ne_zero L)
      have p2 := p.2
      rw [val_cast (by rw [m]; nlinarith [a' ((List.filter (·.val < 256 / ρ.L * ρ.L) (b.drop 384)).getD p 0).val]), le_fix (by omega),
        ← field_take b (n := 384) (by omega), field_eq, pow_mul, getElem!_pos _ _ (by simpa using by omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
      rfl
    · rw [if_pos (by omega)]; rfl
theorem shift_eq (φ : Fns) (g : Group) (coin d k) :
    lateShift φ g coin d k = Ogive.shiftOf (cell (φ.flow g.τ.form "shift" [coin, d, le 2 k]) 1536 0) := by
  unfold lateShift Ogive.shiftOf Fns.H cell
  generalize φ.flow _ _ _ = x
  have n := nibbles (read x 0 1536)
  rw [read_len, show 2 * 1536 = 3072 from rfl] at n
  simp only [Nat.mul_zero, ofFn_fix (read_len x 0 1536).ge, List.take_of_length_le (read_len x 0 1536).le, ← n]
  split
  · rename_i c
    rw [if_neg (by omega)]
    refine congrArg _ (funext fun p => ?_)
    have := p.2
    rw [getElem!_pos _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  · rw [if_pos (by omega)]
theorem mask_eq (x : Stream) : mask x = vals fun i : Fin 640 => ((Rime.le (cell x 10 i) : ℕ) : ZMod Ogive.p') := by
  rw [mask, upTo_ofFn, vals]
  exact congrArg _ (funext fun i => by rw [ZMod.val_natCast, le_cell]; rfl)
theorem covers : Covers := ⟨pad_eq, shift_eq, mask_eq⟩
end Refine.Ogive.Play
