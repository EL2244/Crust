import Rime.Counted.Kept.Proof.Library.SoundValue
import Rime.Counted.Kept.Proof.Typed.Bits
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 8000
namespace Rime.Counted.Kept.Typed
open Classical Cost.Val Rime.Counted Rime.Counted.Answers Cost.Flat Rime.Counted.Kept.Library.Sound
open Common (Bytes)
open Cost.Kept (Table value)
open Cost.Data (code)
open Rime.Counted.Strings (underCode nearIn pubHead)
variable {E : Library} {w : Table} {x : Caps} {k v : Val} {c c' : Code} {d y W m A B X M a : ℕ}

theorem value_to {u : Val} (h : To E v c u m) : value E w c v = some u := by obtain ⟨_, -, e⟩ := h; rw [value, e]; rfl
theorem op_add : value E w (.op .add) (pair (num d) (num y)) = some (num (d + y)) := (rfl)
theorem op_sub : value E w (.op .sub) (pair (num d) (num y)) = some (num (d - y)) := (rfl)
theorem op_mul : value E w (.op .mul) (pair (num d) (num y)) = some (num (d * y)) := (rfl)
theorem op_mod : value E w (.op .mod) (pair (num d) (num y)) = some (num (d % y)) := (rfl)
theorem op_shl : value E w (.op .shl) (pair (num d) (num y)) = some (num (d * 2 ^ y)) := (rfl)
theorem op_shr : value E w (.op .shr) (pair (num d) (num y)) = some (num (d / 2 ^ y)) := (rfl)
theorem op_low : value E w (.op .low) (pair (num d) (num y)) = some (num (d % 2 ^ y)) := (rfl)
theorem op_eq : value E w (.op .eq) (pair (num d) (num y)) = some (num (if d = y then 1 else 0)) := by
  simp only [value_op, Op.run, fst_pair, snd_pair, num.injEq]
theorem barrel_value : ∀ j y, value E w (barrel W j) (pair (num d) (num y)) = some (num (y / 2 ^ (8 * (d % 2 ^ j)) % 2 ^ W))
  | 0, y => by
    simp only [barrel, value_comp, value_pair, value_snd, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair,
      pow_zero, Nat.mod_one, mul_zero, Nat.div_one]
  | j + 1, y => by
    have l := Nat.mod_lt d (Nat.two_pow_pos j)
    simp only [barrel, value_ite, value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair, num.injEq, Nat.mod_pow_succ, pow_one]
    split_ifs with e <;> simp only [Option.bind_some, Option.map_some, barrel_value j] <;> refine congrArg _ (congrArg _ (Nat.eq_of_testBit_eq fun i => ?_)) <;>
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] <;> by_cases c : i < W <;> simp only [c, decide_false, Bool.false_and]
    · rw [e, decide_eq_true (show _ < W + 8 * 2 ^ j - 8 by omega), Bool.true_and, mul_zero, add_zero]
    · rw [show d / 2 ^ j % 2 = 1 by omega, decide_eq_true (show _ < W + 8 * 2 ^ j - 8 by omega), Bool.true_and, mul_one, mul_add, add_assoc]
theorem pick_value (h : y < 2 ^ 2048) : value E w (pickC W) (pair (num d) (num y)) = some (num (y / 2 ^ (8 * d) % 2 ^ W)) := by
  simp only [value_ite, value_comp, value_pair, value_fst, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair,
    num.injEq, barrel_value]
  split_ifs with e
  · rw [Nat.mod_eq_of_lt (show d < 2 ^ 8 by omega)]
  · rw [Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos (by omega))), Nat.zero_mod]
theorem open_value : value E w openC (pair (pair (num m) (num B)) (pair (num A) k)) = some (pair (num (m * 136)) (pair (num (spot A)) (pair (num B) k))) := by
  simp only [spot, value_ite, value_id, value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair, num.injEq]
  split_ifs <;> simp only [Option.bind_some, Option.map_some, one_ne_zero, not_true, *] at *
theorem window_value {old : Code} {b e : ℕ} (hX : X < 2 ^ (8 * M)) (hB : B < 2 ^ 1088) (hb : b ≤ 18) (h : value E w old k = some (num (slice X (a + e) b))) :
    value E w (windowC (8 * b) (e + b) old) (pair (num M) (pair (num a) (pair (num B) k))) = some (num (slice (X + 2 ^ (8 * M) * B) (a + e) b)) := by
  have l : B * 2 ^ (8 * b) < 2 ^ 2048 := (Nat.mul_lt_mul_of_pos_right hB (Nat.two_pow_pos _)).trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  simp only [value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair, h, pick_value l, ← window_step hX, add_assoc]
theorem under_value {p : ℕ} (j : ℕ) (h : p < 2 ^ (23 * 2 ^ j)) : value E w (underCode j) (num p) = some (num (if under23 j p then 1 else 0)) :=
  value_to (To.of (Strings.under_ev j p h) fun _ q => q.1)
theorem fields_value {p : ℕ} : value E w fieldsC (num p) = some (num (if under23 5 (p % 2 ^ 736) ∧ under23 4 (p / 2 ^ 736 % 2 ^ 368) then 1 else 0)) := by
  have a := under_value (E := E) (w := w) (p := p % 2 ^ 736) 5 (Nat.mod_lt p (Nat.two_pow_pos 736))
  have b := under_value (E := E) (w := w) (p := p / 2 ^ 736 % 2 ^ 368) 4 (Nat.mod_lt (p / 2 ^ 736) (Nat.two_pow_pos 368))
  simp only [value_ite, value_id, value_comp, value_pair, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair, num.injEq, a, b]
  by_cases e : under23 5 (p % 2 ^ 736) <;> simp only [e, if_true, if_false, one_ne_zero, true_and, false_and, Option.bind_some, num.injEq]
def fail (p : ℕ) : ℕ := if Good p then 0 else 1
theorem fail_value {S N : ℕ} (hX : X < 2 ^ (8 * M)) (hB : B < 2 ^ 1088) (h : k.snd.snd.fst = num (fail (X / 2 ^ S % 2 ^ N)))
    (h' : k.snd.snd.snd = num (X * 2 ^ 22 / 2 ^ (8 * M))) :
    value E w (failC S (S + N + 22)) (pair (num M) (pair (num a) (pair (num B) k))) = some (num (fail ((X + 2 ^ (8 * M) * B) / 2 ^ S % 2 ^ N))) := by
  have f : value E w (freshC S (S + N + 22)) (pair (num M) (pair (num a) (pair (num B) k))) =
      some (num ((X * 2 ^ 22 / 2 ^ (8 * M) + B * 2 ^ 22) % 2 ^ (S + N + 22 - 8 * M) / 2 ^ (S - 8 * M + 22 - (8 * M - S) % 23))) := by
    simp only [value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair, h', show M * 2 ^ 3 = 8 * M by omega]
  have u : value E w (.comp (.comp .fst (.comp .snd .snd)) carryZ) (pair (num M) (pair (num a) (pair (num B) k))) = some (num (fail (X / 2 ^ S % 2 ^ N))) := by
    simp only [value_comp, value_fst, value_snd, Option.bind_some, snd_pair, h]
  obtain ⟨G, f, g⟩ : ∃ G, value E w (freshC S (S + N + 22)) (pair (num M) (pair (num a) (pair (num B) k))) = some (num G) ∧
      (Good ((X + 2 ^ (8 * M) * B) / 2 ^ S % 2 ^ N) ↔ Good (X / 2 ^ S % 2 ^ N) ∧ under23 5 (G % 2 ^ 736) ∧ under23 4 (G / 2 ^ 736 % 2 ^ 368)) := ⟨_, f, good_step hX hB⟩
  rw [value_ite, value_comp, f, Option.bind_some, fields_value, Option.bind_some, u, value_num]
  by_cases e : under23 5 (G % 2 ^ 736) ∧ under23 4 (G / 2 ^ 736 % 2 ^ 368)
  · rw [if_pos e, if_neg (by simp), fail, fail, if_congr (g.trans (and_iff_left e)) rfl rfl]
  · rw [if_neg e, if_pos rfl, fail, if_neg fun q => e (g.1 q).2]
def carry (x : Caps) (a X l : ℕ) : Val := pair (num (slice X (a + 144) 18)) (pair (num (slice X (a + (162 + 64 * x.ρ.t)) 8))
  (pair (num (fail (slice X (pubStart x) (pubImages x)))) (num l)))
def Reads (k u : Val) : Prop := k.fst = u.fst ∧ k.snd.fst = u.snd.fst ∧ k.snd.snd.fst = u.snd.snd.fst ∧ k.snd.snd.snd = u.snd.snd.snd
theorem feed_value (hX : X < 2 ^ (1088 * m)) (hB : B < 2 ^ 1088) (h : Reads k (carry x (spot A) X (X * 2 ^ 22 / 2 ^ (1088 * m)))) :
    value E w (feedT x) (pair (pair (num m) (num B)) (pair (num A) k)) = some (carry x (spot A) (X + 2 ^ (1088 * m) * B) (B / 2 ^ 1066)) := by
  rw [show 1088 * m = 8 * (m * 136) by omega] at *
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have a := window_value (E := E) (w := w) (old := .fst) (b := 18) (e := 144) hX hB le_rfl (congrArg some h₁)
  have b := window_value (E := E) (w := w) (old := .comp .fst .snd) (b := 8) (e := 162 + 64 * x.ρ.t) hX hB (by decide) (value_comp.trans (congrArg some h₂))
  have c := fail_value (E := E) (w := w) (a := spot A) (S := 8 * pubStart x) (N := 8 * pubImages x) hX hB h₃ h₄
  have d : value E w (by' .shr blockZ 1066) (pair (num (m * 136)) (pair (num (spot A)) (pair (num B) k))) = some (num (B / 2 ^ 1066)) := by
    simp only [value_comp, value_pair, value_fst, value_snd, value_num, op_add, op_sub, op_mul, op_mod, op_shl, op_shr, op_low, op_eq, Option.bind_some, Option.map_some, fst_pair, snd_pair]
  rw [show 162 + 64 * x.ρ.t + 8 = 170 + 64 * x.ρ.t by omega] at b
  rw [feedT, takeC, mul_add, value_comp, open_value, Option.bind_some, value_pair, a, Option.bind_some, value_pair, b, Option.bind_some, value_pair, c, d]
  simp only [Option.bind_some, Option.map_some, carry, slice]
def kept (x : Caps) (z m : ℕ) : Val :=
  if m = 0 then num 0 else carry x (spot z) (z % 2 ^ (1088 * m)) (z % 2 ^ (1088 * m) * 2 ^ 22 / 2 ^ (1088 * m))
theorem carry_head {z l : ℕ} (h : X < 2 ^ (1088 * (m + 1))) : carry x (spot (head z m)) X l = carry x (spot z) X l := by
  rw [carry, carry, slice_head h (by decide), slice_head h (by omega)]
theorem kept_reads {z : ℕ} : Reads (kept x z m) (carry x (spot (head z m)) (z % 2 ^ (1088 * m)) (z % 2 ^ (1088 * m) * 2 ^ 22 / 2 ^ (1088 * m))) := by
  rw [carry_head ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right two_pos (by omega))), kept]
  split_ifs with e
  · simp only [e, carry, slice, mul_zero, pow_zero, Nat.mod_one, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, fail, if_pos good_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
theorem feed_kept {z : ℕ} : value E w (feedT x) (pair (pair (num m) (num (z / 2 ^ (1088 * m) % 2 ^ 1088))) (pair (num (head z m)) (kept x z m))) =
    some (kept x z (m + 1)) := by
  have l := Nat.mod_lt z (Nat.two_pow_pos (1088 * m))
  have e : z % 2 ^ (1088 * m) + 2 ^ (1088 * m) * (z / 2 ^ (1088 * m) % 2 ^ 1088) = z % 2 ^ (1088 * (m + 1)) := by rw [Nat.mul_succ, pow_add, Nat.mod_mul]
  rw [feed_value l (Nat.mod_lt _ (Nat.two_pow_pos _)) kept_reads, ← top_next l, e, carry_head (Nat.mod_lt _ (Nat.two_pow_pos _)), kept, if_neg m.succ_ne_zero, Nat.mul_succ]
theorem feed_last {z : ℕ} (h : z < 2 ^ (1088 * (m + 1))) : ∃ l, value E w (feedT x) (pair (pair (num m) (num (z / 2 ^ (1088 * m)))) (pair (num (head z m)) (kept x z m))) =
    some (carry x (spot z) z l) := by
  refine ⟨z / 2 ^ (1088 * m) / 2 ^ 1066, ?_⟩
  rw [feed_value (Nat.mod_lt z (Nat.two_pow_pos (1088 * m))) (Nat.div_lt_of_lt_mul (by rwa [← pow_add])) kept_reads, Nat.mod_add_div, carry_head h]
end Rime.Counted.Kept.Typed
