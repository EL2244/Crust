import Model.Sign.OpenKey
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind

/-- specs/moulin-signing.md, section 2.1: tail_k = M_k + ⋯ + M_155 for k = 1, …, 155 (and tail_156 = 0). -/
def tail (M : Nat → Nat) (k : Nat) : Int := sumTo (156 - k) (fun i => (M (k + i) : Int))

/-- specs/moulin-signing.md, section 2.1, step 2 of Gauss: count the k with tail_k > ⌊x/2⌋, scanning the whole table. -/
def gcount (M : Nat → Nat) (y : Nat) : Int := sumTo 155 (fun i => iv (tail M (i + 1) > y))

/-- specs/moulin-signing.md, section 2.1, Gauss on the integer x of step 1; step 3: return the count, negated if x is odd. -/
def gauss (M : Nat → Nat) (x : Nat) : Int := if x % 2 = 1 then -gcount M (x / 2) else gcount M (x / 2)

theorem tail_step (M : Nat → Nat) {k : Nat} (hk : k ≤ 155) : tail M k = M k + tail M (k + 1) := by
  unfold tail
  rw [show 156 - k = (156 - (k + 1)) + 1 by omega, sumTo_succ']
  congr 1
  exact sumTo_congr (fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega])

theorem tail_last (M : Nat → Nat) : tail M 156 = 0 := rfl

theorem tail_anti (M : Nat → Nat) {j k : Nat} (h : j ≤ k) (hk : k ≤ 156) : tail M k ≤ tail M j := by
  induction k with
  | zero => rw [show j = 0 by omega]; exact Int.le_refl _
  | succ k ih =>
    by_cases e : j = k + 1
    · rw [e]; exact Int.le_refl _
    · have := ih (by omega) (by omega)
      have := tail_step M (k := k) (by omega)
      omega

theorem tail_nonneg (M : Nat → Nat) {k : Nat} (hk : k ≤ 156) : 0 ≤ tail M k := by
  have := tail_anti M hk (Nat.le_refl _); rwa [tail_last] at this

theorem iv_le_iv {p r : Prop} [Decidable p] [Decidable r] (h : p → r) : (iv p : Int) ≤ iv r := by
  unfold iv; split <;> split <;> simp_all

theorem gcount_ge (M : Nat → Nat) {y k : Nat} (h1 : 1 ≤ k) (hk : k ≤ 155) (h : (y : Int) < tail M k) :
    (k : Int) ≤ gcount M y := by
  have := sumTo_le (n := 155) (f := fun i => (iv (i < k) : Int)) (g := fun i => iv (tail M (i + 1) > y))
    (fun i _ => iv_le_iv (fun c => by have := tail_anti M (j := i + 1) (k := k) (by omega) (by omega); omega))
  rw [count_lt] at this
  unfold gcount; omega

theorem gcount_le (M : Nat → Nat) {y k : Nat} (hk : k ≤ 155) (h : tail M (k + 1) ≤ (y : Int)) :
    gcount M y ≤ k := by
  have := sumTo_le (n := 155) (g := fun i => (iv (i < k) : Int)) (f := fun i => iv (tail M (i + 1) > y))
    (fun i hi => iv_le_iv (fun c => by
      by_cases e : i < k
      · exact e
      · have := tail_anti M (j := k + 1) (k := i + 1) (by omega) (by omega); omega))
  rw [count_lt] at this
  unfold gcount; omega

theorem gcount_range (M : Nat → Nat) (y : Nat) : 0 ≤ gcount M y ∧ gcount M y ≤ 155 :=
  ⟨sumTo_nonneg (fun i _ => by unfold iv; split <;> omega),
    gcount_le M (k := 155) (by omega) (by rw [tail_last]; omega)⟩

theorem gauss_range (M : Nat → Nat) (x : Nat) : -155 ≤ gauss M x ∧ gauss M x ≤ 155 := by
  have := gcount_range M (x / 2)
  unfold gauss; split <;> omega

theorem gcount_eq_iff (M : Nat → Nat) (y : Nat) {k : Nat} (hk : k ≤ 155) :
    gcount M y = k ↔ tail M (k + 1) ≤ y ∧ (k = 0 ∨ (y : Int) < tail M k) := by
  have hr := gcount_range M y
  constructor
  · intro e
    constructor
    · by_cases c : k = 155
      · rw [c, tail_last]; omega
      · apply Classical.byContradiction; intro h
        have := gcount_ge M (y := y) (k := k + 1) (by omega) (by omega) (by omega)
        omega
    · by_cases c : k = 0
      · exact Or.inl c
      · right
        apply Classical.byContradiction; intro h
        have := gcount_le M (y := y) (k := k - 1) (by omega) (by rw [show k - 1 + 1 = k by omega]; omega)
        omega
  · rintro ⟨h1, h2⟩
    have := gcount_le M hk h1
    rcases h2 with c | c
    · omega
    · by_cases c0 : k = 0
      · omega
      · have := gcount_ge M (y := y) (k := k) (by omega) hk c
        omega

theorem count_interval (N : Nat) {a b : Int} (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ N) :
    sumTo N (fun y => (iv (a ≤ y ∧ (y : Int) < b) : Int)) = b - a := by
  rw [sumTo_congr (g := fun y => iv (y < b.toNat) - iv (y < a.toNat)) (fun y _ => by
    unfold iv; split <;> split <;> split <;> omega), sumTo_sub, count_lt, count_lt]
  omega

theorem gcount_count (M : Nat → Nat) (hM : tail M 1 ≤ 2 ^ 127) {k : Nat} (hk : k ≤ 155) :
    sumTo (2 ^ 127) (fun y => (iv (gcount M y = k) : Int)) = if k = 0 then 2 ^ 127 - tail M 1 else (M k : Int) := by
  have hN : ((2 ^ 127 : Nat) : Int) = 2 ^ 127 := by decide
  split <;> rename_i c
  · subst c
    rw [sumTo_congr (g := fun y => iv (tail M 1 ≤ y ∧ (y : Int) < 2 ^ 127)) (fun y hy => by
      have := gcount_eq_iff M y (k := 0) (by omega)
      simp only [iv, this, Nat.zero_add, true_or, and_true]
      split <;> split <;> omega), count_interval _ (tail_nonneg M (by omega)) hM (by omega)]
  · have t1 := tail_step M hk
    have t2 := tail_anti M (j := 1) (k := k) (by omega) (by omega)
    rw [sumTo_congr (g := fun y => iv (tail M (k + 1) ≤ y ∧ (y : Int) < tail M k)) (fun y _ => by
      simp only [iv, gcount_eq_iff M y hk, c, false_or]),
      count_interval _ (tail_nonneg M (by omega)) (by omega) (by omega)]
    omega

theorem gauss_law (M : Nat → Nat) (hM : tail M 1 ≤ 2 ^ 127) (F : Int → Int) :
    sumTo (2 ^ 128) (fun x => F (gauss M x)) =
    (2 ^ 128 - 2 * tail M 1) * F 0 + sumTo 155 (fun i => M (i + 1) * (F (i + 1 : Nat) + F (-(i + 1 : Nat)))) := by
  rw [show 2 ^ 128 = 2 ^ 127 * 2 from rfl, sumTo_mul_index]
  have h1 : ∀ y, sumTo 2 (fun j => F (gauss M (y * 2 + j))) =
      sumTo 156 (fun k => iv (gcount M y = k) * (F k + F (-k))) := by
    intro y
    have hr := gcount_range M y
    rw [sumTo_single 156 (gcount M y).toNat _ (by omega) (fun i _ hne => by
      rw [iv_false (by omega)]; omega), iv_true (by omega), show ((gcount M y).toNat : Int) = gcount M y by omega]
    simp only [sumTo, gauss]
    rw [if_neg (by omega), if_pos (by omega), show (y * 2 + 0) / 2 = y by omega, show (y * 2 + 1) / 2 = y by omega]
    omega
  simp only [h1]
  rw [sumTo_comm, sumTo_congr (g := fun k => (if k = 0 then 2 ^ 127 - tail M 1 else (M k : Int)) * (F k + F (-k)))
    (fun k hk => by rw [sumTo_mul_right, gcount_count M hM (by omega)]), sumTo_succ']
  simp only [if_true, Nat.add_one_ne_zero, if_false, Int.natCast_zero, Int.neg_zero]
  generalize sumTo 155 _ = S
  grind

theorem gauss_count (M : Nat → Nat) (hM : tail M 1 ≤ 2 ^ 127) (k : Int) (hk : -155 ≤ k ∧ k ≤ 155) :
    sumTo (2 ^ 128) (fun x => (iv (gauss M x = k) : Int)) =
    if k = 0 then 2 ^ 128 - 2 * tail M 1 else (M k.natAbs : Int) := by
  rw [gauss_law M hM (fun g => iv (g = k))]
  split <;> rename_i c
  · subst c
    rw [iv_true rfl, sumTo_eq_zero (fun i _ => by rw [iv_false (by omega), iv_false (by omega)]; omega)]
    omega
  · rw [iv_false (fun e => c e.symm), sumTo_single 155 (k.natAbs - 1) _ (by omega) (fun i _ hne => by
      rw [iv_false (by omega), iv_false (by omega)]; omega), show k.natAbs - 1 + 1 = k.natAbs by omega]
    by_cases s : 0 ≤ k
    · rw [iv_true (by omega), iv_false (by omega)]; omega
    · rw [iv_false (by omega), iv_true (by omega)]; omega

/-- specs/moulin-signing.md, section 2.1: a_1 = 1, a_2 = 6 and a_{i+1} = 7a_i − a_{i−1}. -/
def chainA : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | i + 3 => 7 * chainA (i + 2) - chainA (i + 1)

/-- The same weights, computed in one pass. -/
def chainPair : Nat → Int × Int
  | 0 => (1, 6)
  | i + 1 => ((chainPair i).2, 7 * (chainPair i).2 - (chainPair i).1)

theorem chainA_eq (i : Nat) : chainA (i + 1) = (chainPair i).1 ∧ chainA (i + 2) = (chainPair i).2 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih => exact ⟨ih.2, by rw [chainA, ih.1, ih.2]; rfl⟩

theorem chainA_pos (i : Nat) : 0 < chainA (i + 1) ∧ chainA (i + 1) < chainA (i + 2) := by
  induction i with
  | zero => decide
  | succ i ih =>
    show 0 < chainA (i + 2) ∧ chainA (i + 2) < chainA (i + 3)
    rw [chainA]; omega

/-- specs/moulin-signing.md, section 2.1: Chain(m) is Σ_{i≤m} a_i G_i for independent outputs G_i of Gauss, and Chain(m; a) adds
one more draw times a.  G i is draw number i + 1; Chain(m) is the case a = 0. -/
def chainVal (m : Nat) (a : Int) (G : Nat → Int) : Int := sumTo m (fun i => chainA (i + 1) * G i) + a * G m

def chainSum (m : Nat) (a : Int) : Int := sumTo m (fun i => (chainPair i).1) + a

theorem chain_bound (m : Nat) {a : Int} (ha : 0 ≤ a) (G : Nat → Int) (hG : ∀ i, -155 ≤ G i ∧ G i ≤ 155) :
    -(155 * chainSum m a) ≤ chainVal m a G ∧ chainVal m a G ≤ 155 * chainSum m a := by
  have h : -(155 * sumTo m (fun i => (chainPair i).1)) ≤ sumTo m (fun i => chainA (i + 1) * G i) ∧
      sumTo m (fun i => chainA (i + 1) * G i) ≤ 155 * sumTo m (fun i => (chainPair i).1) := by
    induction m with
    | zero => simp [sumTo_zero]
    | succ m ih =>
      have := mul_abs_le (x := chainA (m + 1)) (a := chainA (m + 1)) (by have := chainA_pos m; omega) (hG m)
      rw [sumTo_succ, sumTo_succ, ← (chainA_eq m).1]; omega
  have := mul_abs_le (x := a) (a := a) (by omega) (hG m)
  unfold chainVal chainSum; omega

def chainW (m : Nat) (a : Int) (i : Nat) : Int := if i < m then chainA (i + 1) else a

/-- ∑_{i ≤ m} a_i². -/
def sqSum (m : Nat) : Nat := sumTo m (fun i => (chainPair i).1.toNat ^ 2)
def bitlength (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1
/-- specs/moulin-majority.md, section 7.2: let sq be the sum of the squared weights of that dither, divided by f + 1 and rounded up. -/
def ruleSq (m0 a0 f : Nat) : Nat := (sqSum m0 + a0 ^ 2 + f) / (f + 1)
/-- specs/moulin-majority.md, section 7.2: sh = ⌈bitlength(rest)/2⌉ − 10. -/
def ruleSh (rest : Nat) : Nat := (bitlength rest + 1) / 2 - 10

/-- Bisection for the largest m' in [m, m + 2^k) with (m' u)² < rest. -/
def bisect (u rest : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => if ((m + 2 ^ k) * u) ^ 2 < rest then bisect u rest k (m + 2 ^ k) else bisect u rest k m

/-- A program for the rule. RuleOK states the text, and ruleOK0 and ruleOK1 check it for the two dithers at 1 ≤ f < 64. -/
def ruleDither (m0 a0 f : Nat) : Nat × Nat :=
  let n0 := ((List.range 21).filter (fun n => sqSum n ≤ ruleSq m0 a0 f)).foldl max 0
  let rest := ruleSq m0 a0 f - sqSum n0
  (n0, (bisect (2 ^ ruleSh rest) rest 11 0 + 1) * 2 ^ ruleSh rest)

def RuleOK (m0 a0 f : Nat) : Prop :=
  let d := ruleDither m0 a0 f
  let rest := ruleSq m0 a0 f - sqSum d.1
  d.1 ≤ 20 ∧ sqSum d.1 ≤ ruleSq m0 a0 f ∧ (∀ n, n < 21 → sqSum n ≤ ruleSq m0 a0 f → n ≤ d.1) ∧
  10 ≤ (bitlength rest + 1) / 2 ∧ rest ≤ d.2 ^ 2 ∧ (d.2 - 2 ^ ruleSh rest) ^ 2 < rest ∧
  (d.2 : Int) ≤ (chainPair d.1).1 ∧ 155 * chainSum d.1 d.2 < 2 ^ 18 * 𝐏

instance (m0 a0 f : Nat) : Decidable (RuleOK m0 a0 f) := by unfold RuleOK; infer_instance

theorem ruleOK0 : ∀ f, f < 64 → 1 ≤ f → RuleOK 20 (715 * 2 ^ 44) f := by decide +kernel
theorem ruleOK1 : ∀ f, f < 64 → 1 ≤ f → RuleOK 19 (925 * 2 ^ 41) f := by decide +kernel
end Sig
