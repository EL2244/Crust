import Moulin.Statement.Test
/-! # A key and a challenge that pass their tests, and a key that fails -/
namespace Moulin.Witness
open Common Finset

def spread (a b c i : ℕ) : ℤ := ((i * i * a + i * b + c) % 10007 % 9 : ℕ) - 4
/-- A key with coefficients spread over `[-4, 4]` like a uniform one. -/
def key : Pair := (fun i => spread 7919 104729 17 i, fun i => spread 6151 98317 5 i)
theorem key_range : (∀ i, |key.1 i| ≤ 4) ∧ ∀ i, |key.2 i| ≤ 4 := by
  constructor <;> intro i <;> simp only [key, spread] <;> rw [abs_le] <;> omega
/-- A sum as a plain loop, which the kernel runs fast. -/
def loop (F : ℕ → ℤ) (n : ℕ) : ℤ := Nat.rec 0 (fun e acc => acc + F e) n
theorem sum_loop (F : ℕ → ℤ) : ∀ n, ∑ e ∈ range n, F e = loop F n
  | 0 => rfl
  | n + 1 => by rw [sum_range_succ, sum_loop F n]; rfl
def auto (g : ℕ → ℤ) (k : ℕ) : ℤ :=
  loop (fun e => (if e ≤ k then g (k - e) else -g (256 + k - e)) * if e = 0 then g 0 else -g (256 - e)) 256
theorem auto_eq (g : ℕ → ℤ) (k : Fin 256) : Poly.mul (fun i => g i) (Poly.conj fun i => g i) k = auto g k := by
  rw [auto, ← sum_loop, ← Fin.sum_univ_eq_sum_range, Poly.mul]
  refine sum_congr rfl fun e _ => ?_
  have s : (k - e).val = if e.val ≤ k.val then k.val - e.val else 256 + k.val - e.val := by
    rw [Fin.sub_def]; dsimp only; split <;> omega
  have n : e ≠ 0 → (-e).val = 256 - e.val := fun h => by
    have : e.val ≠ 0 := fun z => h (Fin.ext z)
    rw [Fin.neg_def]; dsimp only; omega
  congr 1
  · by_cases h : e ≤ k
    · rw [if_pos h, if_pos (Fin.le_def.1 h), s, if_pos (Fin.le_def.1 h)]
    · rw [if_neg h, if_neg (mt Fin.le_def.2 h), s, if_neg (mt Fin.le_def.2 h)]
  · unfold Poly.conj
    by_cases h : e = 0
    · subst h; rfl
    · rw [if_neg h, if_neg (show ¬ e.val = 0 from fun z => h (Fin.ext z))]
      exact congrArg (fun i => -g i) (n h)
def gramOf (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  loop (fun j => auto (fun i => f (i + 256 * j)) k) 5 + 16 * loop (fun j => auto (fun i => g (i + 256 * j)) k) 6
theorem paired_eq (f g : ℕ → ℤ) (k : Fin 256) :
    paired 1 16 (fun i => f i, fun i => g i) (fun i => f i, fun i => g i) k = gramOf f g k := by
  rw [paired, gramOf, one_mul, ← sum_loop, ← sum_loop, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact congrArg₂ (· + 16 * ·) (sum_congr rfl fun j _ => auto_eq (fun i => f (i + 256 * j)) k)
    (sum_congr rfl fun j _ => auto_eq (fun i => g (i + 256 * j)) k)
theorem sides_eq (F : ℕ → ℤ) : sides (fun k => F k) = loop (fun k => if 1 ≤ k ∧ k ≤ 127 then F k else 0) 256 := by
  rw [sides, sum_filter, ← sum_loop, ← Fin.sum_univ_eq_sum_range]
/-- The squares of coefficients `8 m` to `8 m + 7`, without coefficient 0. -/
def eight (G : ℕ → ℤ) (m : ℕ) : ℤ := loop (fun i => if 1 ≤ 8 * m + i then G (8 * m + i) ^ 2 else 0) 8
theorem sum_eights (H : ℕ → ℤ) : ∀ n, ∑ k ∈ range (8 * n), H k = ∑ m ∈ range n, ∑ i ∈ range 8, H (8 * m + i)
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum_eights H n, sum_range_succ _ n]
theorem sides_eight (G : ℕ → ℤ) : sides (fun k => G k ^ 2) = ∑ m ∈ range 16, eight G m := by
  rw [sides_eq fun k => G k ^ 2, ← sum_loop, show 256 = 8 * 16 + 128 from rfl, sum_range_add, sum_eights,
    sum_eq_zero (s := range 128) fun i _ => if_neg (by omega), add_zero]
  refine sum_congr rfl fun m hm => ?_
  rw [eight, ← sum_loop]
  refine sum_congr rfl fun i hi => if_congr (and_iff_left ?_) rfl rfl
  have := mem_range.1 hm; have := mem_range.1 hi
  omega
abbrev keyGram := gramOf (spread 7919 104729 17) (spread 6151 98317 5)
theorem eight0 : eight keyGram 0 = 129422714 := by decide +kernel
theorem eight1 : eight keyGram 1 = 125380520 := by decide +kernel
theorem eight2 : eight keyGram 2 = 141533444 := by decide +kernel
theorem eight3 : eight keyGram 3 = 44657502 := by decide +kernel
theorem eight4 : eight keyGram 4 = 149351280 := by decide +kernel
theorem eight5 : eight keyGram 5 = 84873558 := by decide +kernel
theorem eight6 : eight keyGram 6 = 159286880 := by decide +kernel
theorem eight7 : eight keyGram 7 = 81762824 := by decide +kernel
theorem eight8 : eight keyGram 8 = 309523797 := by decide +kernel
theorem eight9 : eight keyGram 9 = 81456960 := by decide +kernel
theorem eight10 : eight keyGram 10 = 108569381 := by decide +kernel
theorem eight11 : eight keyGram 11 = 227226316 := by decide +kernel
theorem eight12 : eight keyGram 12 = 203263545 := by decide +kernel
theorem eight13 : eight keyGram 13 = 90483300 := by decide +kernel
theorem eight14 : eight keyGram 14 = 155590798 := by decide +kernel
theorem eight15 : eight keyGram 15 = 148388489 := by decide +kernel
theorem key_passes : KeyTest key := by
  simp only [KeyTest, key, paired_eq]
  refine ⟨by decide +kernel, ?_⟩
  rw [sides_eight]
  simp only [sum_range_succ, sum_range_zero, eight0, eight1, eight2, eight3, eight4, eight5, eight6, eight7, eight8,
    eight9, eight10, eight11, eight12, eight13, eight14, eight15]
  norm_num
/-- The key test is no formality: the key with all coefficients 4 lies in range and fails it. -/
theorem flat_key_fails : ¬ KeyTest (fun _ => 4, fun _ => 4) := fun h => by
  have := h.1
  rw [paired_eq (fun _ => 4) fun _ => 4] at this
  exact absurd this (by decide +kernel)

def answer : Out := fun i => .ofNat 256 ((i.val * i.val + 37 * i.val + 11) % 251)
def table : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,
  1,-1,0,0,1,0,0,1,-1,0,-1,0,1,0,0,0,0,-1,0,0,1,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1,-1,0,1,0,0,0,0,
  0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,-1,-1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,0,0,-1,0,0,-1,
  0,0,1,0,0,0,0,0,0,-1,0,1,0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,-1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,-1,0,
  1,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0]
theorem ball : sampleInBall answer = fun k : Fin 256 => table.getD k.val 0 := funext (by decide +kernel)
/-- A challenge of weight 49 that passes the filter. -/
def challenge : Challenge := ⟨sampleInBall answer, ⟨_, rfl⟩, by
  rw [ball, Filter]
  simp only [auto_eq fun k => table.getD k 0]
  rw [sides_eq fun k => auto _ k ^ 2]
  decide +kernel⟩
theorem challenge_val : challenge.1 = fun k : Fin 256 => table.getD k.val 0 := by
  unfold challenge
  dsimp only
  exact ball
theorem challenge_weight : ∑ k, challenge.1 k ^ 2 = 49 := by
  rewrite [challenge_val]
  decide +kernel
/-- Under this key and challenge the shift is not zero. -/
theorem shift_value : (shift .small challenge.1 key).1 1 = 60 := by
  rewrite [challenge_val]
  decide +kernel
end Moulin.Witness
