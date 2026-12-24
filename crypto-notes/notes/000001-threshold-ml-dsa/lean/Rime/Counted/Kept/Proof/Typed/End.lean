import Rime.Counted.Kept.Proof.Typed.Gate
import Rime.Counted.Kept.Proof.Typed.Value
open Cost Rime.Counted.Strings
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 8000
set_option maxRecDepth 4000
namespace Rime.Counted.Kept.Typed
open Classical Cost.Val Rime.Counted Rime.Counted.Answers Cost.Flat Rime.Counted.Kept.Library.Sound
open Common (Bytes)
open Cost.Kept (Table value)
open Cost.Data (code)
open Rime.Counted.Strings (nearIn pubHead)
variable {E : Library} {w : Table} {x : Caps} {av σ : ℕ → ℕ} {tv : ℕ → ℕ → ℕ} {p n R R' k : ℕ}

def nearBy (x : Caps) (s n h r₁ : ℕ) (c : Prop) : Prop := 64 ≤ n ∧ slice s 26 38 = 0 ∧ (h = spell "rime/keygen/description" ∨ h = spell "rime/keygen/sub" ∨
  n < 2 ^ 64 ∧ ((∃ f ∈ forms x n, h = spell f.1 ∧ laidOut s n 64 f.2) ∨ h = spell "rime/keygen/view" ∧ slice s 64 8 = 64 ∧ slice s 136 8 = 2 ∧
      slice s 146 8 % 2 ^ 6 = 0 ∧ 162 + slice s 146 8 ≤ n ∧ r₁ = n - (162 + slice s 146 8) ∨
    h = spell "rime/masked-65/session" ∧ slice s 64 8 = 64 ∧ slice s 136 8 = n - (144 + ctTail x) ∧ 144 + ctTail x ≤ n ∧ c))
def tailAt (x : Caps) (R k : ℕ) : Prop :=
  slice R 0 8 = 2 ∧ setMask x.ρ.n x.ρ.t / 2 ^ slice R 8 2 % 2 ^ 1 = 1 ∧ slice R 10 8 = 64 * x.ρ.t ∧ slice R (18 + 64 * x.ρ.t) 8 = k
theorem forms_row (n : ℕ) : forms x n = (shapes (rowT x)).map fun f => (f.1, slots (rowT x) n 64 f.2) := rfl
theorem yes_row : (typedX (rowT x)).val σ av tv = if nearBy x (av 1) (av 2) (av 3) (slice (av 4) 10 8) (tailAt x (av 4) 0) ∨
    pubHead x (av 1) (av 2) (av 3) ∧ av 5 ≠ 0 then 1 else 0 := by
  have h (s) : Yes av tv σ (headX s) ↔ av 3 = spell s := yes_is
  have f : Yes av tv σ (ors ((shapes (rowT x)).map fun f => and' (headX f.1) (laidX (rowT x) 64 f.2))) ↔
      ∃ f ∈ forms x (av 2), av 3 = spell f.1 ∧ laidOut (av 1) (av 2) 64 f.2 := by
    simp only [yes_ors, forms_row, List.mem_map, exists_exists_and_eq_and, yes_and, h, yes_laid]
  have s : Yes av tv σ (.shr (.st 2) 64 64) ↔ ¬ av 2 < 2 ^ 64 := by unfold Yes; simp only [X.val]; omega
  have c : Yes av tv σ (ctX (rowT x)) ↔ av 3 = spell "rime/masked-65/session" ∧ slice (av 1) 64 8 = 64 ∧ slice (av 1) 136 8 = av 2 - (144 + ctTail x) ∧ 144 + ctTail x ≤ av 2 ∧
      tailAt x (av 4) 0 := by
    simp only [ctX, ands, yes_and, h, yes_isN, yes_eq, yes_le, yes_mask, val_cut, X.val, rowT, rowOf, tailAt]
    rfl
  rw [typedX, val_ite]
  refine if_congr ?_ rfl rfl
  simp only [ands, yes_and, yes_le, yes_is, val_cut, X.val]
  rw [ors, ors, ors, ors, ors, ors, ors, ors, ors]
  simp only [yes_or, yes_and, yes_not, s, f, c, h, yes_zero, or_false, not_not, viewX, pubX, ands, yes_isN, yes_is, yes_le, yes_eq, val_cut, X.val, yes_st,
    nearBy, pubHead]
  exact regroup
theorem row_gate {z s h U l : ℕ} (e : n ∈ lengths → l = n) : (gatedX (rowT x)).val 0 (gateAt l (windAt z s n h R U)) (fun _ _ => 0) =
    if nearBy x s n h (slice R 10 8) (tailAt x R 0) ∨ pubHead x s n h ∧ U ≠ 0 then 1 else 0 := by
  refine (gated_val fun (c : n ∈ lengths) => show gateAt l _ (8 + n) ≠ 0 from ?_).trans yes_row
  rw [gateAt, if_neg (by omega), Nat.add_sub_cancel_left, if_pos ⟨c, e c⟩]; exact one_ne_zero
theorem tail_iff : laidOut R (ctTail x) 0 [aSet x x.ρ.t, free (64 * x.ρ.t), free (192 * Rime.bits 1 * x.ρ.K)] ↔ tailAt x R (rowOf x).wraps := by
  have : ctTail x = 0 + 8 + 2 + 8 + 64 * x.ρ.t + 8 + 192 * Rime.bits 1 * x.ρ.K := by unfold ctTail; omega
  simp only [laidOut, aSet, free, true_and, ← this, and_true]
  rfl
def mark (k R R' : ℕ) : ℕ := if R' = k then R else R / 2 ^ 64 * 2 ^ 64
theorem mark_le : mark k R R' ≤ R := by unfold mark; split_ifs; exacts [le_rfl, Nat.div_mul_le_self ..]
theorem mark_view : slice (mark k R R') 10 8 = slice R 10 8 := by unfold mark slice; split_ifs <;> omega
theorem mark_tail {a : ℕ} (ht : x.ρ.t ≤ 5) : tailAt x (mark k (slice p a 18) (slice p (a + (18 + 64 * x.ρ.t)) 8)) 0 ↔ tailAt x (slice p a 400) k := by
  have z : slice (slice p a 18) (18 + 64 * x.ρ.t) 8 = 0 := by
    rw [slice, Nat.div_eq_of_lt (slice_lt.trans_le (Nat.pow_le_pow_right two_pos (by omega))), Nat.zero_mod]
  have e (b m N) (h : b + m ≤ N) : slice (slice p a N) b m = slice p (a + b) m := slice_slice h
  unfold mark; split_ifs with c
  · unfold tailAt
    rw [z, e 0 8 18 (by decide), e 8 2 18 (by decide), e 10 8 18 (by decide), e 0 8 400 (by decide), e 8 2 400 (by decide), e 10 8 400 (by decide), e _ 8 400 (by omega)]
    simp only [c]
  · refine iff_of_false (fun h => ?_) fun h => c (by rw [← e _ 8 400 (by omega)]; exact h.2.2.2)
    have := h.1; generalize slice p a 18 = u at this; unfold slice at this; omega
theorem near_mark (ht : x.ρ.t ≤ 5) (hR : R = mark (rowOf x).wraps (slice p (spot p + 144) 18) (slice p (spot p + (162 + 64 * x.ρ.t)) 8)) :
    nearIn x (p % 2 ^ 2048) n (p % 2 ^ 208) (slice p (154 + (n - (n - slice (p % 2 ^ 2048) 146 8))) 8) (slice p (n - ctTail x) 400) ↔
    nearBy x (p % 2 ^ 2048) n (p % 2 ^ 208) (slice R 10 8) (tailAt x R 0) := by
  have d : spell "rime/keygen/view" ≠ spell "rime/masked-65/session" := by decide +kernel
  rw [show spot p + (162 + 64 * x.ρ.t) = spot p + 144 + (18 + 64 * x.ρ.t) by omega] at hR
  have v : slice R 10 8 = slice p (spot p + 144 + 10) 8 := by rw [hR, mark_view, slice_slice (by decide)]
  have t : tailAt x R 0 ↔ tailAt x (slice p (spot p + 144) 400) (rowOf x).wraps := hR ▸ mark_tail ht
  rw [v, t]
  unfold nearIn nearBy
  rw [tail_iff, slice_low (N := 2048) (a := 146) (by decide), slice_low (N := 2048) (a := 136) (by decide)]
  refine and_congr_right' (and_congr_right' (or_congr_right (or_congr_right (and_congr_right' (or_congr_right (or_congr ?_ ?_))))))
  · refine and_congr_right fun h => and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right fun c => ?_)))
    rw [show spot p = slice p 146 8 from if_neg (h ▸ d), show 154 + (n - (n - slice p 146 8)) = slice p 146 8 + 144 + 10 by omega]
  · refine and_congr_right fun h => and_congr_right' (and_congr_right fun e => and_congr_right fun c => ?_)
    rw [show spot p = slice p 136 8 from if_pos h, show slice p 136 8 + 144 = n - ctTail x by omega]
theorem row_ok (r : x.ρ ∈ Rime.rows) : (rowT x).Ok := let o := (row_facts r).1; ⟨o.n, o.t, o.K, o.low, o.high, o.tail, by show 0 < 500000; decide, o.pub⟩
theorem length_value {m j t : ℕ} {u v : Val} : value E w (.comp (ap .sub .id (by' .sub .id t)) (ap .add (by' .mul (.comp .fst (.comp .fst .fst)) k) (.comp .snd (.comp .fst .fst))))
    (pair (pair (pair (num m) (num j)) u) v) = some (num (m * k + j - (m * k + j - t))) := by
  simp only [value_id, value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_sub, op_mul, Option.bind_some, Option.map_some, fst_pair, snd_pair]
theorem short_value {m j : ℕ} {u v : Val} : value E w shortC (pair (pair (pair (num m) (num j)) u) v) = some (num ((m % 2 ^ 8 * 136 + j) % 2 ^ 11)) := by
  simp only [value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_mul, op_low, Option.bind_some, Option.map_some, fst_pair, snd_pair]
theorem close_value {F l : ℕ} : value E w (closeC k) (pair (num R) (pair (num R') (pair (num F) (num l)))) = some (pair (num (mark k R R')) (num (if F = 0 then 1 else 0))) := by
  simp only [value_ite, value_comp, value_pair, value_fst, value_snd, value_num, op_shl, op_shr, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair, num.injEq, mark]
  split_ifs <;> simp only [Option.bind_some, Option.map_some, one_ne_zero, not_true, *] at *
theorem parts_value {m j A B : ℕ} {K u : Val} {c c₁ c₂ : Code} (q : value E w c (pair (pair (num m) (num B)) (pair (num A) K)) = some u)
    (a : value E w c₁ (pair (pair (pair (num m) (num j)) (num B)) (pair (num A) K)) = some (num n)) (b : value E w c₂ u = some (pair (num R) (num k))) (hn : n < 2 ^ 65) :
    value E w (.pair (by' .low headI 1) (.pair (by' .low headI 2048) (.pair (by' .low (Answers.live headI c₁) 65)
      (.pair (by' .low headI 208) (.comp c₂ (.comp c (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst)) .snd)))))))
      (pair (pair (pair (num m) (num j)) (num B)) (pair (num A) K)) = some (windV (A % 2 ^ 1) (A % 2 ^ 2048) n (A % 2 ^ 208) R k) := by
  have h : (n * 2 ^ 1 + A % 2 ^ 1) / 2 ^ 1 % 2 ^ 65 = n := by omega
  simp only [value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_shl, op_shr, op_low, Option.bind_some, Option.map_some, fst_pair, snd_pair, q, a, b, h, windV]
theorem test_value (r : x.ρ ∈ Rime.rows) (y : Bytes) {m j : ℕ} (hj : j < 136) (hy : y.length = 136 * m + j) :
    value E w (testT x) (pair (pair (code (m, j)) (num (pack y / 2 ^ (1088 * m)))) (pair (num (head (pack y) m)) (kept x (pack y) m))) =
      some (num (if typed x y then 1 else 0)) := by
  obtain ⟨o, -, f2⟩ := row_facts r
  have hs : pack y < 2 ^ (1088 * (m + 1)) := Nat.size_le.1 (by rw [size_pack]; omega)
  have ty := (typed_in (x := x) y).trans typedIn_iff
  have hp : pack y % 2 ^ 2048 % 2 ^ 208 = pack y % 2 ^ 208 := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  rw [hp, near_mark o.t.2 rfl, under_iff, ← good_iff slice_lt (by omega)] at ty
  generalize pack y = z at *
  obtain ⟨l, q⟩ := feed_last (E := E) (w := w) (x := x) hs
  have h1 : head z m % 2 ^ 2048 = z % 2 ^ 2048 := by
    cases m with
    | zero => rw [head, show min (0 + 1) 7 = 0 + 1 from rfl, Nat.mod_eq_of_lt hs]
    | succ m => exact head_low (by omega) (by omega)
  have h2 : head z m % 2 ^ 208 = z % 2 ^ 208 := head_low (by omega) (by omega)
  have lo (a k : ℕ) : (a % 2 ^ k).size ≤ k := Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have W := parts_value (j := j) q (length_value (k := 136) (t := 2 ^ 64)) (close_value (k := (rowOf x).wraps)) (by omega)
  rw [h1, h2, show m * 136 + j = y.length by omega] at W
  have e := (gatedX (rowT x)).run (σ := 0) (Γ := 0) (gate_reads (Nat.mod_lt (m % 2 ^ 8 * 136 + j) (Nat.two_pow_pos 11)) (wind_reads (E := E) (lo (head z m) 1) (lo z 2048) (n := y.length - (y.length - 2 ^ 64)) (Nat.size_le.2 (by omega)) (lo z 208)
    (R := mark (rowOf x).wraps (slice z (spot z + 144) 18) (slice z (spot z + (162 + 64 * x.ρ.t)) 8))
    (Nat.size_le.2 (mark_le.trans_lt (slice_lt.trans_le (Nat.pow_le_pow_right two_pos (by decide)))))
    (U := if fail (slice z (pubStart x) (pubImages x)) = 0 then 1 else 0) (by split_ifs <;> decide))) (fun _ h => absurd h (Nat.not_lt_zero _)) (gated_ok (row_ok r))
  rw [row_gate fun c => by have := lengths_small.2 _ c; omega] at e
  rw [show code (m, j) = pair (num m) (num j) from rfl, testT, value_comp, value_pair, short_value, Option.bind_some, partsC, W, Option.map_some, Option.bind_some]
  exact (value_to e).trans (congrArg _ (congrArg num (if_congr ((or_congr_right (and_congr_right' (by simp [fail]))).trans ty.symm) rfl rfl)))
end Rime.Counted.Kept.Typed
