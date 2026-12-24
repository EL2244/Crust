import MoulinMajority.Counted.Proof.Programs.ByteWord
import MoulinMajority.Proof.BytePack
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n s x y B D N W : ℕ}
open MoulinMajority.Byte (size_cons span_cons pack_length)

theorem wd_half (a : ℕ) : wd a ≤ a / 2 + 3 := by
  have := Nat.lt_two_pow_self (n := a / 2)
  rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by rw [pow_add]; omega))
theorem cat_assoc (p q : ℕ × ℕ) (x y z : Vals) : cat p x (cat q y z) = cat (p + q) (cat p x y) z := by
  funext i; simp only [cat, Prod.fst_add, Prod.snd_add, Nat.sub_sub]
  congr 1 <;> split_ifs <;> first | rfl | omega
theorem unpack_append : ∀ (f g : Form) (d : Bytes), unpack (f ++ g) d = cat (Form.span f) (unpack f d) (unpack g (d.drop f.size))
  | [], g, d => by funext i; simp [cat, Form.span, Form.size]
  | y :: f, g, d => by
    rw [List.cons_append, unpack, unpack, unpack_append f g, cat_assoc, span_cons, size_cons y f, List.drop_drop]
theorem unpack_far : ∀ (f : Form) (d : Bytes) (i : ℕ), (f.map (·.2)).sum ≤ i → unpack f d i = 0
  | [], _, _, _ => rfl
  | y :: f, d, i, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have e : (span y).1 ≤ y.2 ∧ (span y).2 ≤ y.2 := by unfold span; split_ifs <;> simp
    rw [unpack, cat, if_neg (by omega), if_neg (by omega), unpack_far f _ _ (by omega), unpack_far f _ _ (by omega)]
theorem slice {X W s w : ℕ} (b : ℕ) (h : s + w ≤ W) : lo (hi (lo (hi X (W * b)) W) s) w = lo (hi X (W * b + s)) w :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [lo, hi, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases e : i < w
    · simp [e, show i + s < W by omega, show i + s + W * b = i + (W * b + s) by omega]
    · simp [e]
def digit (X w i : ℕ) : ℕ := lo (hi X (w * i)) w
def inChunk (T : ℕ → ℕ) (w i : ℕ) : ℕ := lo (hi (T (hi i 7)) (w * lo i 7)) w
theorem inChunk_eq (X w : ℕ) : inChunk (digit X (w * 128)) w = digit X w := funext fun i => by
  have : lo i 7 < 128 := lo_lt i 7
  rw [inChunk, digit, digit, slice _ (by nlinarith), mul_assoc, ← mul_add, show 128 * hi i 7 + lo i 7 = i from Nat.div_add_mod i 128]
theorem ev_inChunk {T : ℕ → ℕ} {w i : ℕ} {c'' m''} (h : Ev E v T (lower n (sized a)) c m) (hw : Ev E v w (upto W) c' m')
    (hi' : Ev E v i (sized b) c'' m'') (e : i < 128 * n) : Ev E v (inChunk T w i) (sized (W + 1))
      (ap .low (ap .shr (ap .get c (ap .shr c'' (.num 7))) (ap .mul c' (ap .low c'' (.num 7)))) c')
      (m + 2 * m' + 2 * m'' + 2 * a + 4 * b + 10 * wd W + 50) := by
  have A := ev_at h (hi'.shr (ev_num 7 4)) (Nat.div_lt_of_lt_mul e)
  have B : Ev E v (lo i 7) (sized 8) _ _ := (hi'.low (ev_num 7 4)).tight (size_lt.2 (lo_lt i 7))
  have C : Ev E v w (sized (wd W)) _ _ := hw.as fun _ => upto_sized
  have D := (inferInstance : Ev E v (w * lo i 7) (sized _) _ _)
  exact (((A.shr D).low C).tight (size_lt.2 ((lo_lt ..).trans_le (Nat.pow_le_pow_right two_pos hw.most)))).le (by omega)
def grown (p : ℕ × ℕ) (x : Vals) (y : Bool × ℕ) (i t : ℕ) : Twin :=
  (if i < p.1 then (x i).1 else if y.1 = false ∧ i - p.1 < y.2 then t else 0, if i < p.2 then (x i).2 else if y.1 = true ∧ i - p.2 < y.2 then t else 0)
theorem cat_one (p : ℕ × ℕ) (x : Vals) (y : Bool × ℕ) (d : Bytes) (i : ℕ) : cat p x (unpack [y] d) i =
    grown p x y i (digit (integer (d.take (Form.size [y]))) (width y.1) (i - if y.1 = true then p.2 else p.1)) := by
  obtain ⟨h, n⟩ := y
  cases h <;> simp [cat, unpack, grown, span, digit, lo, hi]
end MoulinMajority.Counted.Programs.Byte
