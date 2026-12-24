import Kem.Math
import Model.Sign.Fp
import Model.Base
/-! The transforms of ML-KEM over the field of 3329 elements. -/
namespace Threshold.Moulin.Perm.Sp
open Lean.Grind Kem
open Sig (ZP PrimeMod sumTo sumTo_congr sumTo_split sumTo_add sumTo_succ sumTo_zero sumTo_sub)
open Lang (rd)
attribute [local irreducible] Sig.sumTo

abbrev F := ZP 3329
def up (n : Nat) : F := ZP.ofNat n
def cf (w : Poly) (j : Nat) : F := up (rd w j)
def root (k : Nat) : F := up (gamma k)
theorem up_iff {a b : Nat} : up a = up b ↔ a % 3329 = b % 3329 := ⟨congrArg ZP.val, fun h => ZP.ext h⟩
theorem up_mod (a : Nat) : up (a % 3329) = up a := up_iff.2 (Nat.mod_mod ..)
theorem up_add (a b : Nat) : up (a + b) = up a + up b := ZP.ext (Nat.add_mod ..)
theorem up_mul (a b : Nat) : up (a * b) = up a * up b := ZP.ext (Nat.mul_mod ..)
theorem up_pow (a n : Nat) : up (a ^ n) = up a ^ n := ZP.ext ((Nat.pow_mod ..).trans (ZP.val_pow (up a) n).symm)
theorem up_neg : up (q - 1) = -1 := by decide +kernel
theorem prime : PrimeMod 3329 :=
  ⟨by decide, (Sig.hasOrder_of_test 3329 3 (3329 - 1) (13 :: .replicate 8 2) (by decide) (List.forall_mem_cons.2
    ⟨Sig.isPrime_of_check 13 (by decide) (by decide), fun _ m => List.eq_of_mem_replicate m ▸ Sig.isPrime_two⟩) (by decide)
      (by decide +kernel) (by decide +kernel)).fermat⟩
theorem fermat {a : F} (h : a ≠ 0) : a ^ (3329 - 1) = 1 := @ZP.pow_card_sub_one _ _ prime a h
theorem cancel {a b : F} (h : a ≠ 0) (e : a * b = 0) : b = 0 := by
  have k := (Semiring.pow_succ a 3327).symm.trans (fermat h)
  generalize a ^ 3327 = c at k
  grind
theorem pow_ne {a : F} (h : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [Semiring.pow_zero]; decide +kernel
  | n + 1 => fun e => h (cancel (pow_ne h n) (by rwa [Semiring.pow_succ] at e))
theorem zeta_ne (m : Nat) : up (zeta m) ≠ 0 := by
  rw [zeta, q, up_mod, up_pow]; exact pow_ne (by decide +kernel) _
variable {j k b l : Nat}
theorem cf_poly (f : Nat → Nat) (h : j < 256) : cf (poly f) j = up (f j) := by rw [cf, rd_poly _ h, up_mod]
theorem cf_add (f g : Poly) (h : j < 256) : cf (add f g) j = cf f j + cf g j := by rw [cf, rd_add _ _ h, up_mod, up_add]; rfl
theorem cf_even (f g : Poly) (h : k < 128) :
    cf (mul f g) (2 * k) = cf f (2 * k) * cf g (2 * k) + cf f (2 * k + 1) * cf g (2 * k + 1) * root k := by
  rw [cf, mul_even _ _ h, up_mod, up_add, up_mul, up_mul, up_mul]; rfl
theorem cf_odd (f g : Poly) (h : k < 128) : cf (mul f g) (2 * k + 1) = cf f (2 * k) * cf g (2 * k + 1) + cf f (2 * k + 1) * cf g (2 * k) := by
  rw [cf, mul_odd _ _ h, up_mod, up_add, up_mul, up_mul]; rfl
theorem cf_fwd (n : Nat) (w : Poly) (h : j < 256) : cf (fwd n w) j = if j % (2 * n) < n then
    cf w j + up (zeta (128 / n + j / (2 * n))) * cf w (j + n) else cf w (j - n) - up (zeta (128 / n + j / (2 * n))) * cf w j := by
  rw [fwd, cf_poly _ h]
  split <;> simp only [get_eq, up_add, up_mul, up_neg, cf]
  grind
theorem cf_bwd (n : Nat) (w : Poly) (h : j < 256) : cf (bwd n w) j = if j % (2 * n) < n then
    cf w j + cf w (j + n) else up (zeta (256 / n - 1 - j / (2 * n))) * (cf w j - cf w (j - n)) := by
  rw [bwd, cf_poly _ h]
  split <;> simp only [get_eq, up_add, up_mul, up_neg, cf]
  grind

theorem root_pow : ∀ l, l < 7 → ∀ k, k < 128 → let m := 64 / 2 ^ l; let z := zeta (128 / (2 * m) + k / (2 * m))
    gamma k ^ m % 3329 = (if k % (2 * m) < m then z else (q - 1) * z) % 3329 := by decide +kernel
theorem root_inj : ∀ k, k < 128 → ∀ k', k' < 128 → gamma k % 3329 = gamma k' % 3329 → k = k' := by decide +kernel
theorem root_half : ∀ k, k < 128 → gamma k ^ 128 % 3329 = (q - 1) % 3329 := by decide +kernel
/-- The places of parity b in the block of m pairs that holds pair k, as a polynomial at the root k. -/
def blockAt (k b m : Nat) (w : Poly) : F := sumTo m fun i => cf w (2 * (m * (k / m) + i) + b) * root k ^ i
theorem block_fwd (hl : l < 7) (hk : k < 128) (hb : b < 2) (w : Poly) :
    blockAt k b (64 / 2 ^ l) (fwd (2 * (64 / 2 ^ l)) w) = blockAt k b (2 * (64 / 2 ^ l)) w := by
  have hx := up_iff.2 (root_pow l hl k hk)
  rw [up_pow, ← root] at hx
  have hm : 64 / 2 ^ l ∈ [64, 32, 16, 8, 4, 2, 1] := by clear hx; revert l; decide
  generalize 64 / 2 ^ l = m at *
  have ix : ∀ i, i < m → let j := 2 * (m * (k / m) + i) + b; j < 256 ∧ j / (2 * (2 * m)) = k / (2 * m) ∧
      (k % (2 * m) < m → j % (2 * (2 * m)) < 2 * m ∧ m * (k / m) = 2 * m * (k / (2 * m))) ∧
      (¬ k % (2 * m) < m → ¬ j % (2 * (2 * m)) < 2 * m ∧ m * (k / m) = 2 * m * (k / (2 * m)) + m) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro i hi; omega)
  rw [blockAt, blockAt]
  generalize 2 * m * (k / (2 * m)) = s at *
  rw [show sumTo (2 * m) = sumTo (R := F) (m + m) by rw [Nat.two_mul], sumTo_split, ← sumTo_add]
  refine sumTo_congr fun i hi => ?_
  obtain ⟨i1, i2, i3, i4⟩ := ix i hi
  rw [cf_fwd _ _ i1, i2, Semiring.pow_add, hx]
  by_cases c : k % (2 * m) < m
  · rw [if_pos (i3 c).1, if_pos c, (i3 c).2, show 2 * (s + i) + b + 2 * m = 2 * (s + (m + i)) + b by omega]; grind
  · rw [if_neg (i4 c).1, if_neg c, (i4 c).2, show 2 * (s + m + i) + b - 2 * m = 2 * (s + i) + b by omega, Nat.add_assoc, up_mul, up_neg]; grind
theorem block_to (w : Poly) (hk : k < 128) (hb : b < 2) : ∀ l, l ≤ 7 → blockAt k b (128 / 2 ^ l) (fwdTo w l) = blockAt k b 128 w
  | 0, _ => rfl
  | l + 1, hl => by
    have e : ∀ l, l < 7 → 128 / 2 ^ (l + 1) = 64 / 2 ^ l ∧ 128 / 2 ^ l = 2 * (64 / 2 ^ l) := by decide
    rw [(e l hl).1, fwdTo, (e l hl).2, block_fwd hl hk hb, ← (e l hl).2, block_to w hk hb l (by omega)]
/-- The transform evaluates the even and the odd part at the roots. -/
theorem ntt_at (w : Poly) (hk : k < 128) (hb : b < 2) : cf (ntt w) (2 * k + b) = sumTo 128 fun i => cf w (2 * i + b) * root k ^ i := by
  have h : blockAt k b 1 _ = _ := block_to w hk hb 7 (Nat.le_refl _)
  rw [blockAt, blockAt, sumTo_succ, sumTo_zero, Nat.div_one, Nat.one_mul, Nat.add_zero, Semiring.pow_zero, Nat.div_eq_of_lt hk] at h
  simp only [Nat.mul_zero, Nat.zero_add] at h
  rw [ntt_eq, ← h]; grind
theorem peval_sum (c : Nat → F) (x : F) : ∀ n, MM.peval ((List.range n).map c) x = sumTo n fun i => c i * x ^ i
  | 0 => (sumTo_zero _).symm
  | n + 1 => by
    rw [sumTo_succ, List.range_succ, List.map_append, MM.peval_append, peval_sum c x n]
    simp only [List.map_cons, List.map_nil, MM.peval_cons, MM.peval_nil, List.length_map, List.length_range]
    grind
/-- If the transform of a difference is zero on 64 pairs, its upper half fixes its lower half. -/
theorem low_eq {a a' c c' : Poly} (h : ∀ n, 128 ≤ n → n < 256 → cf a n = cf c n ∧ cf a' n = cf c' n) {S : List Nat} (hn : S.Nodup)
    (hl : 64 ≤ S.length) (hS : ∀ k ∈ S, k < 128 ∧ ∀ b < 2, cf (ntt a) (2 * k + b) = cf (ntt a') (2 * k + b) ∧
      cf (ntt c) (2 * k + b) = cf (ntt c') (2 * k + b)) (hj : j < 128) : cf a j + cf c' j = cf c j + cf a' j := by
  have z := @MM.coeff_zero_of_roots F (@ZP.instField _ _ prime) (S.map root)
    (List.pairwise_map.2 (hn.imp_of_mem fun a c d e => d (root_inj _ (hS _ a).1 _ (hS _ c).1 (up_iff.1 e))))
    ((List.range 64).map fun i => cf a (2 * i + j % 2) - cf a' (2 * i + j % 2) - (cf c (2 * i + j % 2) - cf c' (2 * i + j % 2)))
    (by simpa using hl) (fun x p => ?_) _ (List.mem_map.2 ⟨j / 2, List.mem_range.2 (by omega), rfl⟩)
  · rw [Nat.div_add_mod] at z; grind
  obtain ⟨k, m, rfl⟩ := List.mem_map.1 p
  have o : j % 2 < 2 := by omega
  have e := (hS k m).2 _ o
  simp only [ntt_at _ (hS k m).1 o, sumTo_split (R := F) 64 64] at e
  rw [sumTo_congr (n := 64) (f := fun i => cf a (2 * (64 + i) + j % 2) * _) fun i _ => by rw [(h _ (by omega) (by omega)).1],
    sumTo_congr (n := 64) (f := fun i => cf a' (2 * (64 + i) + j % 2) * _) fun i _ => by rw [(h _ (by omega) (by omega)).2]] at e
  generalize j % 2 = b at *
  refine (peval_sum ..).trans ((sumTo_congr (g := fun i => cf a (2 * i + b) * root k ^ i - cf a' (2 * i + b) * root k ^ i -
    (cf c (2 * i + b) * root k ^ i - cf c' (2 * i + b) * root k ^ i)) fun i _ => by grind).trans ?_)
  rw [sumTo_sub, sumTo_sub, sumTo_sub]; grind

/-- a - a' = c - c'. -/
def Par (a a' c c' : Poly) : Prop := ∀ n < 256, cf a n - cf a' n = cf c n - cf c' n
variable {a a' c c' : Poly}
theorem bwd_par (hl : l < 7) (h : Par (bwd (2 * 2 ^ l) a) (bwd (2 * 2 ^ l) a') (bwd (2 * 2 ^ l) c) (bwd (2 * 2 ^ l) c')) : Par a a' c c' := by
  have hm : 2 * 2 ^ l ∈ [2, 4, 8, 16, 32, 64, 128] := by clear h; revert l; decide
  generalize 2 * 2 ^ l = m at *
  intro n hn
  obtain ⟨j, j1, j2, j3, j4⟩ : ∃ j, j + m < 256 ∧ j % (2 * m) < m ∧ ¬ (j + m) % (2 * m) < m ∧ (n = j ∨ n = j + m) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine ⟨if n % (2 * m) < m then n else n - m, ?_⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> omega
  have e := h j (by omega); have f := h _ j1
  simp only [cf_bwd _ _ (show j < 256 by omega), if_pos j2] at e
  simp only [cf_bwd _ _ j1, if_neg j3, Nat.add_sub_cancel] at f
  have g := cancel (zeta_ne (256 / m - 1 - (j + m) / (2 * m)))
    (b := cf a (j + m) - cf a' (j + m) - cf c (j + m) + cf c' (j + m) - (cf a j - cf a' j - cf c j + cf c' j)) (by grind)
  have u := cancel (a := 2) (by decide +kernel) (b := cf a j - cf a' j - cf c j + cf c' j) (by grind)
  rcases j4 with rfl | rfl <;> grind
theorem bwdTo_par (l : Nat) (hl : l ≤ 7) (h : Par (bwdTo a l) (bwdTo a' l) (bwdTo c l) (bwdTo c' l)) : Par a a' c c' := by
  induction l with
  | zero => exact h
  | succ l ih => exact ih (by omega) (bwd_par hl (by simpa only [bwdTo] using h))
theorem inv_par (h : Par (nttInv a) (nttInv a') (nttInv c) (nttInv c')) : Par a a' c c' := bwdTo_par 7 (Nat.le_refl _) fun n hn => by
  have e := h n hn
  simp only [nttInv_eq, cf_poly _ hn, up_mul, get_eq] at e
  have := cancel (a := up 3303) (by decide +kernel) (b := cf (bwdTo a 7) n - cf (bwdTo a' 7) n - (cf (bwdTo c 7) n - cf (bwdTo c' 7) n))
    (by unfold cf; grind)
  grind
theorem root_neg (hk : k < 128) : root k ^ 128 = -1 := (up_pow ..).symm.trans ((up_iff.2 (root_half k hk)).trans up_neg)
/-- A product of pairs is zero only if a factor is. -/
theorem pair_zero {x y u v : F} (hk : k < 128) (h : ¬ (u = 0 ∧ v = 0)) (e : x * u + y * v * root k = 0) (f : x * v + y * u = 0) :
    x = 0 ∧ y = 0 := by
  have d : u * u - root k * (v * v) ≠ 0 := fun z => by
    have t : v ≠ 0 := fun t => h ⟨Decidable.byContradiction fun p => p (cancel p (by grind)), t⟩
    have p : u ≠ 0 := fun p =>
      absurd (cancel (a := v * v) (b := root k) (fun y => t (cancel t y)) (by grind) ▸ root_neg hk :) (by decide +kernel)
    have s : ∀ n, (u ^ 2) ^ (128 * n) = (-1) ^ n * (v ^ 2) ^ (128 * n) := fun n => by
      rw [show u ^ 2 = root k * v ^ 2 by grind, CommSemiring.mul_pow, Sig.pow_mul' (root k), root_neg hk]
    have o : ∀ {x : F}, x ≠ 0 → (x ^ 2) ^ (128 * 13) = 1 := fun h => (Sig.pow_mul' _ 2 _).symm.trans (fermat h)
    exact absurd ((o p).symm.trans ((s 13).trans (congrArg _ (o t)))) (by decide +kernel)
  exact ⟨cancel d (by grind), cancel d (by grind)⟩
end Threshold.Moulin.Perm.Sp
