import Refine.GlazeNamed.Proof.Game.Laws.Words
/-! # The law of Sample1 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes unif)
open Mldsa (read)
open Fips204 (R)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Rime.Lemmas.Sampler

theorem same_lane (B : Blk) (X : ℕ → Bool) (g : ℕ) :
    Spec.lane B X g = (Gauss.lane 4 X B g fun r => X (369 + 4 * r + g), Gauss.tied 4 X B g) := by
  have a : (fun t => 4 * t + g) = (g + 4 * ·) := funext fun _ => by omega
  have b : (fun t => 4 * (9 + t) + g) = (36 + g + 4 * ·) := funext fun _ => by omega
  have c : (fun r => X (369 + 4 * r + g)) = fun r => X (369 + g + 4 * r) := funext fun _ => congrArg X (by omega)
  simp only [Spec.lane, Gauss.lane, Gauss.tied, Gauss.index, Gauss.high, Gauss.low, a, b, c]
  cases X (32 + g) <;> rfl
theorem four_ties (p : ℕ → Bool) : 4 ≤ ((List.range (4 * (1 + 0))).filter p).length ↔ ∀ g < 4, p g = true := by
  rw [show 4 ≤ ((List.range (4 * (1 + 0))).filter p).length ↔ ((List.range 4).filter p).length = (List.range 4).length from
    ⟨fun h => le_antisymm (List.length_filter_le ..) h, fun h => h.ge⟩, List.length_filter_eq_length_iff]
  simp
/-- Words of 8 bytes in a row. -/
def wordBytes {n : ℕ} (w : Fin n → Word 64) : Bytes := (List.ofFn fun p => le 8 (w p)).flatten
theorem wordBytes_at : ∀ {n : ℕ} (w : Fin n → Word 64) (p : Fin n), ((wordBytes w).drop (8 * p)).take 8 = le 8 (w p)
  | n + 1, w, p => by
    rw [wordBytes, List.ofFn_succ, List.flatten_cons]
    refine p.cases (List.take_left' (le_length ..)) fun p => ?_
    rw [Fin.val_succ, Nat.mul_succ, add_comm, ← List.drop_drop, List.drop_left' (le_length ..)]
    exact wordBytes_at (fun p => w p.succ) p
theorem wordBytes_length {n : ℕ} (w : Fin n → Word 64) : (wordBytes w).length = n * 8 := by
  simp [wordBytes, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]
theorem plane_words {n : ℕ} (w : Fin n → Word 64) (i : ℕ) :
    Nonce.plane n (wordBytes w) i = fun p => if h : p < n then (w ⟨p, h⟩).val.testBit i else false := funext fun p => by
  rw [Nonce.plane]
  split
  · rename_i h
    rw [decide_eq_true h, Bool.true_and, wordBytes_at w ⟨p, h⟩, number_word ((w _).isLt.trans_eq (by norm_num))]
  · rename_i h
    rw [decide_eq_false h, Bool.false_and]
/-- A try on the bytes of words is the try of the game. -/
theorem try_words (v : ℕ × ℕ) (w : Fin (369 + 4 * (ladder v.1 v.2).sum) → Word 64) :
    (let X := Nonce.plane (369 + 4 * (ladder v.1 v.2).sum) (wordBytes w); let B := blk v.1 v.2
    if Gauss.fails 1 0 X B B then none else some (Vector.ofFn fun c : Fin 256 => Gauss.first 1 0 X B 0 c)) = (Spec.tryOne v w).map Vector.ofFn := by
  simp only [Spec.tryOne, same_lane, Gauss.fails, List.any_eq_true, List.mem_range, decide_eq_true_eq, four_ties, ite_self, Gauss.first,
    plane_words, mul_zero, zero_add]
  split <;> simp only [Option.map_none, Option.map_some]
/-- Some try passes: lane 0 ties on one of two strings at most. -/
theorem try_passes (v : ℕ × ℕ) : ∃ w, (Spec.tryOne v w).isSome := by
  let w (a : Bool) (p : Fin (369 + 4 * (ladder v.1 v.2).sum)) : Word 64 := if p.val = 36 ∧ a then ⟨2 ^ 64 - 1, by norm_num⟩ else 0
  have X (a i) (hi : i < 64) : (fun p => if h : p < _ then (w a ⟨p, h⟩).val.testBit i else false) = fun p => decide (p = 36 ∧ a) := funext fun p => by
    by_cases c : p = 36 ∧ a
    · rw [dif_pos (by omega), decide_eq_true c]
      simp only [w, if_pos c, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    · rw [decide_eq_false c]
      split
      · simp only [w, if_neg c, Fin.val_zero, Nat.zero_testBit]
      · rfl
  have n : ∀ a : Bool, bitsNat (fun p => decide (p = 36 ∧ a)) (0 + 4 * ·) 8 = 0 ∧ bitsNat (fun p => decide (p = 36 ∧ a)) (36 + 0 + 4 * ·) 36 = a.toNat := by
    decide
  obtain ⟨a, ha⟩ : ∃ a : Bool, ((a.toNat : ℕ) : ℤ) ≠ ((blk v.1 v.2).thr.getD 0 0).fdiv (2 ^ 60) := by
    generalize Int.fdiv _ _ = z
    by_cases c : z = 0
    · exact ⟨true, by rw [c]; decide⟩
    · exact ⟨false, Ne.symm c⟩
  refine ⟨w a, ?_⟩
  rw [Spec.tryOne, if_neg]
  · rfl
  rintro ⟨i, hi, t⟩
  have := t 0 (by norm_num)
  beta_reduce at this
  rw [X _ i hi] at this
  unfold Spec.lane at this
  dsimp only at this
  rw [(n a).1, (n a).2, decide_eq_true_eq] at this
  exact ha this
theorem law_sample1 (v : ℕ × ℕ) :
    Law (Nonce.sample1 v) ((Common.given ((unif _).map (Spec.tryOne v)) (·.isSome)).map fun y => Vector.ofFn (y.getD 0)) := by
  obtain ⟨w, hw⟩ := try_passes v
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hw
  unfold Nonce.sample1
  rw [show Gauss.words v 1 = 369 + 4 * (ladder v.1 v.2).sum by rw [Gauss.words]]
  refine (Law.first (g := wordBytes) (bytes_word _ (fun b p => Fin.ofNat _ (number ((b.drop (8 * p.val)).take 8))) (fun x => funext fun p => ?_)
    wordBytes_length ?_) _ (fun x => (Spec.tryOne v x).isSome = true) (fun x => Vector.ofFn ((Spec.tryOne v x).getD 0)) (fun x => ?_)
    ⟨opening (wordBytes w), 0, ?_⟩).congr (fun _ _ => rfl) ?_
  · rw [wordBytes_at, number_word ((x p).isLt.trans_eq (by norm_num)), Fin.ofNat_val_eq_self]
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm _ 8, pow_mul]; norm_num
  · refine (try_words v x).trans ?_
    cases Spec.tryOne v x <;> simp
  · rw [firstKept_first (v := Vector.ofFn y) (by rw [read_opening _ (wordBytes_length w)]; exact (try_words v w).trans (by rw [hy]; rfl))]
    rfl
  · rw [given_map, PMF.map_comp]; rfl

end Refine.Glaze.Play
