import Ogive.Proof.Rows.VectorsRound
/-! # The line noise 1, by the kernel -/
noncomputable section
namespace Ogive.Ints
open Common Finset Fips204.Twin Lanes
open Fips204.Keccak (shake256)
open Rime (le)
open Rime.Lemmas.Sampler (Blk)
namespace Lines
theorem le_eq {s : ℕ → Fin 256} {N : ℕ} (n a : ℕ) (h : ∀ i < a + n, s i = .ofNat 256 (N / 256 ^ i)) :
    le (fun i : Fin n => s (a + i)) = N / 256 ^ a % 256 ^ n := by
  induction n with
  | zero => simp [le, Nat.mod_one]
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    rw [le] at *
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ, ← this, Fin.val_last, h _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, mul_comm]
    rfl
/-- The strings of a draw of w words, read from the number N. -/
def strings (w N i x : ℕ) : Bool := Nat.blt x w && (Nat.mod (Nat.shiftRight N (Nat.mul 64 x)) 18446744073709551616).testBit i
theorem string_eq {s : ℕ → Fin 256} {N w : ℕ} (h : ∀ i < 8 * w, s i = .ofNat 256 (N / 256 ^ i)) :
    string (fun (x : Fin w) (i : Fin 8) => s (8 * x + i)) = strings w N := funext₂ fun i x => by
  rw [string, strings]
  split_ifs with c
  · rw [le_eq 8 (8 * x) fun i hi => h i (by omega), Nat.blt_eq.mpr c, Bool.true_and, show 256 ^ (8 * x) = 2 ^ (64 * x) by rw [pow_mul, pow_mul]; rfl,
      ← Nat.shiftRight_eq_div_pow]
    rfl
  · rw [Bool.eq_false_iff.2 (c <| Nat.blt_eq.mp ·), Bool.false_and]
open Classical in
theorem draw_eq (T : Blk) (b) (h : ∀ i < 64, ¬ Tied (4 * 1) T (string b i) 0) :
    draw T 1 b = some fun k : Fin (1 * 256) => value (4 * 1) T (string b (k % 64)) (k / 64) := by
  refine if_neg fun ⟨i, hi, c⟩ => h i hi ?_
  have := eq_of_subset_of_card_le (filter_subset _ (range (4 * 1))) (by simpa using c)
  exact (mem_filter.1 (this.ge (mem_range.2 (by omega)))).2
/-- Evaluates the entries of a list once. -/
def force (l : List ℕ) : (List ℕ → Bool) → Bool := l.rec (fun k => k []) fun a _ r k => now a fun x => r fun u => k (x :: u)
theorem force_eq (l : List ℕ) (k : List ℕ → Bool) : force l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (now_eq a fun x => force l fun u => k (x :: u)).trans (ih fun u => k (a :: u))
/-- Evaluates a table once. -/
def withTable (T : Blk) (k : Blk → Bool) : Bool := force T.m fun m => force T.al fun a => force (T.thr.map Int.natAbs) fun t =>
  decide (T.thr = t.map Int.ofNat) && k ⟨m, t.map Int.ofNat, a⟩
theorem withTable_spec {T k} (h : withTable T k = true) : k T = true := by
  simp only [withTable, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.1] at h
  exact h.2
/-- No string has a tie in lane 0, and the first eight values give the pad values g₁ and g₂. -/
def Gives (T : Blk) (X : ℕ → ℕ → Bool) (g₁ g₂ : ℤ) : Prop := let v (i : ℕ) := value (4 * 1) T (X i) 0
  (∀ i < 64, ¬ Tied (4 * 1) T (X i) 0) ∧ v 0 + 2 ^ 14 * v 1 + 2 ^ 28 * v 2 + 2 ^ 42 * v 3 = g₁ ∧ v 4 + 2 ^ 14 * v 5 + 2 ^ 28 * v 6 + 2 ^ 42 * v 7 = g₂
instance (T X g₁ g₂) : Decidable (Gives T X g₁ g₂) := by unfold Gives Tied; infer_instance
theorem noise_eq {b d g₁ g₂} (h : Gives padTable (string b) g₁ g₂) : noise b d = some (g₁, g₂, le d) := by
  rw [noise, draw_eq _ _ h.1, ← h.2.1, ← h.2.2]; rfl
theorem gives : Gives padTable (strings 665 (hN [110, 111, 105, 115, 101, 32, 49] 40)) 98390079866554199 383938632176772230 := by
  have h : withTable padTable (fun T => now (hN [110, 111, 105, 115, 101, 32, 49] 40) fun N =>
    decide (Gives T (strings 665 N) 98390079866554199 383938632176772230)) = true := by decide +kernel
  have := withTable_spec h
  rw [now_eq] at this
  exact of_decide_eq_true this
end Lines
open Lines

theorem noiseVector : NoiseVector := by
  have w : words (4 * 1) padTable = 665 := by decide +kernel
  have d : hN [100, 105, 116, 104, 101, 114] 1 / 256 ^ 0 % 256 ^ 8 = 8968003844623117144 := by decide +kernel
  rw [NoiseVector, noise_eq (by rw [string_eq fun i hi => shake_eq _ 40 i (by omega), w]; exact gives), ← d,
    ← le_eq 8 0 fun i hi => shake_eq _ 1 i (by omega)]
  simp only [zero_add]
end Ogive.Ints
