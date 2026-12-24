import Graupel.Turns.Count.Statement
/-! The count of passing vectors, read from one large number. With B above the number of all vectors, the sum of
B ^ score over all vectors is a power of the sum over one place. Its digits in base B count the vectors of each score. -/
namespace Graupel.Turns
open Finset

theorem sum_pow_score (T n B : ℕ) :
    (∑ a : ZMod 128, B ^ placeScore T a) ^ n = ∑ d : Fin n → ZMod 128, B ^ score T d := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (ZMod 128))) (fun _ a => B ^ placeScore T a)
  simp only [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at this
  rw [this]
  exact sum_congr rfl fun d _ => by rw [score, prod_pow_eq_pow_sum]

theorem passing_le (T n b : ℕ) : passing T n b ≤ 128 ^ n := by
  have := card_filter_le (univ : Finset (Fin n → ZMod 128)) fun d => score T d ≤ b
  simpa [passing] using this

theorem passing_mono (T n : ℕ) {b b' : ℕ} (h : b ≤ b') : passing T n b ≤ passing T n b' :=
  card_le_card fun d => by simp only [mem_filter, mem_univ, true_and]; exact fun x => x.trans h

theorem passing_eq (T n b B : ℕ) (hB : 128 ^ n + 1 < B) :
    passing T n b = (∑ a : ZMod 128, B ^ placeScore T a) ^ n % B ^ (b + 1) % (B - 1) := by
  have B0 : 0 < B := Nat.zero_lt_of_lt hB
  rw [sum_pow_score, ← sum_filter_add_sum_filter_not univ fun d : Fin n → ZMod 128 => score T d ≤ b]
  set L := ∑ d ∈ univ.filter fun d : Fin n → ZMod 128 => score T d ≤ b, B ^ score T d with hL
  have high : B ^ (b + 1) ∣ ∑ d ∈ univ.filter fun d : Fin n → ZMod 128 => ¬ score T d ≤ b, B ^ score T d :=
    dvd_sum fun d hd => pow_dvd_pow _ (by have := (mem_filter.1 hd).2; omega)
  have low : L < B ^ (b + 1) := by
    have : L ≤ passing T n b * B ^ b := by
      rw [hL, passing, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun d hd => Nat.pow_le_pow_right B0 (mem_filter.1 hd).2
    have h2 := passing_le T n b
    calc L ≤ 128 ^ n * B ^ b := this.trans (Nat.mul_le_mul_right _ h2)
      _ < B * B ^ b := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = B ^ (b + 1) := by ring
  obtain ⟨c, hc⟩ := high
  rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
  have one : B ≡ 1 [MOD B - 1] := ((Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl).symm
  have : L ≡ passing T n b [MOD B - 1] := by
    rw [hL, passing, card_eq_sum_ones]
    exact Nat.ModEq.sum fun d _ => by simpa using one.pow (score T d)
  have h2 := passing_le T n b
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- The score of the residue v < 128, on natural numbers alone. -/
def natScore (T v : ℕ) : ℕ :=
  if v < 64 then (if T ≤ 32 * v then 32 * v - T else T - 32 * v) ^ 2 / (10 * T) else (4096 + T - 32 * v) ^ 2 / (10 * T)
theorem natScore_val (T : ℕ) (a : ZMod 128) : natScore T a.val = placeScore T a := by
  have : a.val < 128 := ZMod.val_lt a
  unfold natScore placeScore centred
  split_ifs <;> congr 2 <;> omega

/-- The sum of 2 ^ (600 score) over the residues below k whose score is at most b. -/
def onePlace (T b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => onePlace T b k + if natScore T k ≤ b then 1 <<< (600 * natScore T k) else 0
theorem onePlace_eq (T b k : ℕ) :
    onePlace T b k ≡ ∑ v ∈ range k, (2 ^ 600) ^ natScore T v [MOD (2 ^ 600) ^ (b + 1)] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [onePlace, sum_range_succ]
    refine ih.add ?_
    split_ifs with h
    · rw [Nat.shiftLeft_eq, one_mul, pow_mul]
    · exact (Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow _ (by omega))).symm

/-- The power p ^ e modulo M by squaring, for e below 2 ^ fuel. -/
def powMod (p M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else if e % 2 = 0 then powMod p M f (e / 2) ^ 2 % M else powMod p M f (e / 2) ^ 2 % M * p % M
theorem powMod_eq (p M f e : ℕ) (h : e < 2 ^ f) : powMod p M f e ≡ p ^ e [MOD M] := by
  induction f generalizing e with
  | zero => obtain rfl : e = 0 := by omega
            rfl
  | succ f ih =>
    have := (ih (e / 2) (by omega)).pow 2
    rw [← pow_mul] at this
    unfold powMod
    split_ifs with h0 h1
    · subst h0; rfl
    · rw [show e / 2 * 2 = e by omega] at this
      exact (Nat.mod_modEq _ _).trans this
    · refine (Nat.mod_modEq _ _).trans ?_
      have := ((Nat.mod_modEq _ _).trans this).mul_right p
      rwa [← pow_succ, show e / 2 * 2 + 1 = e by omega] at this

/-- The count in a form that the kernel computes. -/
def tally (T n b : ℕ) : ℕ :=
  powMod (onePlace T b 128) (1 <<< (600 * (b + 1))) 7 n % 1 <<< (600 * (b + 1)) % (1 <<< 600 - 1)
theorem tally_eq (T n b : ℕ) (h : n ≤ 85) : tally T n b = passing T n b := by
  have : 128 ^ n + 1 < 2 ^ 600 :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) h) 1) (by decide +kernel)
  have one := onePlace_eq T b 128
  rw [passing_eq T n b _ this, tally, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul]
  generalize 2 ^ 600 = B at one ⊢
  have all : ∑ v ∈ range 128, B ^ natScore T v = ∑ a : ZMod 128, B ^ placeScore T a := by
    rw [← Fin.sum_univ_eq_sum_range (fun v => B ^ natScore T v) 128]
    exact sum_congr rfl fun (a : ZMod 128) _ => congrArg (B ^ ·) (natScore_val T a)
  rw [all] at one
  exact congrArg (· % (B - 1)) ((powMod_eq _ _ 7 n (by omega)).trans (one.pow n))
end Graupel.Turns
