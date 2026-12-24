import Aggregate.Outer.Proof.Fold.List
import Aggregate.Outer.Proof.Opening.Defs

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace OpWord

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ∑ j ∈ range (2 * K), g j = ∑ i ∈ range K, (g (2 * i) + g (2 * i + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

theorem testBit_even_zero (i : ℕ) : (2 * i).testBit 0 = false := by
  rw [Nat.testBit_zero]; simp

theorem testBit_odd_zero (i : ℕ) : (2 * i + 1).testBit 0 = true := by
  rw [Nat.testBit_zero]; simp [Nat.add_mod]

theorem testBit_even_succ (i b : ℕ) : (2 * i).testBit (b + 1) = i.testBit b := by
  rw [Nat.testBit_succ]; congr 1; omega

theorem testBit_odd_succ (i b : ℕ) : (2 * i + 1).testBit (b + 1) = i.testBit b := by
  rw [Nat.testBit_succ]; congr 1; omega

variable {E : Type} [Field E]

theorem cj_even (m : ℕ) (d : E × E) (cf : List (E × E)) (x : E) (i : ℕ) :
    cj (m + 1) (d :: cf) x (2 * i) = (1 + d.1) * cj m cf x i := by
  unfold cj
  rw [prod_range_succ', mul_comm]
  simp only [testBit_even_zero, testBit_even_succ, List.getD_cons_succ, List.getD_cons_zero]
  simp

theorem cj_odd (m : ℕ) (d : E × E) (cf : List (E × E)) (x : E) (i : ℕ) :
    cj (m + 1) (d :: cf) x (2 * i + 1) = (d.1 + d.2 * x) * cj m cf x i := by
  unfold cj
  rw [prod_range_succ', mul_comm]
  simp only [testBit_odd_zero, testBit_odd_succ, List.getD_cons_succ, List.getD_cons_zero]
  simp

theorem eqv_even (m : ℕ) (p : ℕ → E) (i : ℕ) :
    eqv (m + 1) p (2 * i) = (1 + p 0) * eqv m (fun b => p (b + 1)) i := by
  unfold eqv
  rw [prod_range_succ', mul_comm]
  simp only [testBit_even_zero, testBit_even_succ]
  simp

theorem eqv_odd (m : ℕ) (p : ℕ → E) (i : ℕ) :
    eqv (m + 1) p (2 * i + 1) = p 0 * eqv m (fun b => p (b + 1)) i := by
  unfold eqv
  rw [prod_range_succ', mul_comm]
  simp only [testBit_odd_zero, testBit_odd_succ]
  simp

end OpWord

open Aggregate.Iop.OpWord

variable {E : Type} [Field E] [CharP E 2] {nz : ℕ} {cm : ℕ → E} {f : ℕ → ℕ → E}

theorem word_fold {N k c : ℕ} (hc : c + 1 ≤ k) (cf : List (E × E)) (r β : E) :
    word cm f N k c ((r, β) :: cf) =
      foldWord (T := cols c) (pts cm N) r β (word cm f N k (c + 1) cf) := by
  funext t x
  have hm : k - c = (k - (c + 1)) + 1 := by omega
  simp only [word, foldWord, lo, hi, cur, pts, Fin.val_castAdd, Fin.val_natAdd, cols_eq]
  rw [hm, pow_succ, mul_comm (2 ^ (k - (c + 1))) 2, sum_range_two_mul, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [cj_even, cj_odd]
  have h1 : (t : ℕ) + 2 ^ c * (2 * i) = t + 2 ^ (c + 1) * i := by rw [pow_succ]; ring
  have h2 : (t : ℕ) + 2 ^ c * (2 * i + 1) = 2 ^ c + t + 2 ^ (c + 1) * i := by rw [pow_succ]; ring
  rw [h1, h2]
  ring

theorem word_start {N k c : ℕ} (hc : c = k) (cf : List (E × E)) (t : Fin (cols c)) (x : Fin N) :
    word cm f N k c cf t x = f x t := by
  subst hc
  simp [word, cur, cj]

theorem word_end {N k : ℕ} (cf : List (E × E)) (t : Fin (cols 0)) (x : Fin N) :
    word cm f N k 0 cf t x = ∑ j ∈ range (2 ^ k), cj k cf (cm x) j * f x j := by
  have ht : (t : ℕ) = 0 := by have := t.2; simp only [cols] at this; omega
  simp [word, cur, ht]

theorem cj_zero_ne {cf : List (E × E)} (h : ∀ d ∈ cf, d.1 ≠ 1) (k : ℕ) (x : E) : cj k cf x 0 ≠ 0 := by
  unfold cj
  rw [prod_ne_zero_iff]
  intro b _
  simp only [Nat.zero_testBit, Bool.false_eq_true, if_false]
  intro h0
  have hb : (cf.getD b 0).1 = 1 := by
    have := congrArg (· + 1) h0
    simp only [zero_add] at this
    rw [← this, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rcases lt_or_ge b cf.length with hl | hl
  · rw [List.getD_eq_getElem _ _ hl] at hb
    exact h _ (List.getElem_mem hl) hb
  · rw [List.getD_eq_default _ _ hl] at hb
    simp at hb

theorem row_solved_iff {k : ℕ} {c row : ℕ → E} {a : E} (h : c 0 ≠ 0) :
    row 0 = (a + ∑ j ∈ Ico 1 (2 ^ k), c j * row j) / c 0 ↔
      ∑ j ∈ range (2 ^ k), c j * row j = a := by
  have hs : ∑ j ∈ range (2 ^ k), c j * row j = c 0 * row 0 + ∑ j ∈ Ico 1 (2 ^ k), c j * row j := by
    have hp : 2 ^ k = (2 ^ k - 1) + 1 := by have := Nat.one_le_two_pow (n := k); omega
    rw [hp, sum_range_succ', sum_Ico_eq_sum_range, add_comm]
    congr 1
    refine sum_congr (by congr 1) fun j _ => ?_
    rw [add_comm 1 j]
  rw [hs, eq_div_iff h]
  constructor
  · intro e
    rw [mul_comm, e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro e
    rw [← e, mul_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem gcur_fold {n i : ℕ} (hi : i + 1 ≤ n) (G : ℕ → E) (ro : List E) (r : E) (u : ℕ) :
    gcur G (n - i) i (r :: ro) u = (1 + r) * gcur G (n - (i + 1)) (i + 1) ro u +
      r * gcur G (n - (i + 1)) (i + 1) ro (u + 2 ^ i) := by
  have hm : n - i = (n - (i + 1)) + 1 := by omega
  unfold gcur
  rw [hm, pow_succ, mul_comm (2 ^ (n - (i + 1))) 2, sum_range_two_mul, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [eqv_even, eqv_odd]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  have h1 : u + 2 ^ i * (2 * j) = u + 2 ^ (i + 1) * j := by rw [pow_succ]; ring
  have h2 : u + 2 ^ i * (2 * j + 1) = u + 2 ^ i + 2 ^ (i + 1) * j := by rw [pow_succ]; ring
  rw [h1, h2]
  ring

theorem gcur_start (G : ℕ → E) (n : ℕ) (ro : List E) : gcur G (n - n) n ro = G := by
  funext u
  simp [gcur, eqv]

theorem pts_injective {q n : ℕ} {κ : ℚ} {l : Lv} (hok : l.Ok q nz n κ)
    (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) : Function.Injective (pts cm (l.rows n)) := by
  have h27 : n + l.rate ≤ 27 := hok.2.2.1
  have hN : l.rows n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) h27
  intro x y hxy
  apply Fin.ext
  exact hcm (Set.mem_Iio.2 (lt_of_lt_of_le x.2 hN)) (Set.mem_Iio.2 (lt_of_lt_of_le y.2 hN)) hxy

theorem list_le {q n m a : ℕ} {κ : ℚ} {l : Lv} (hok : l.Ok q nz n κ)
    (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) (ha : l.A - 1 ≤ a) (w : Fin m → Fin (l.rows n) → E) :
    (listOf (pts cm (l.rows n)) (l.deg n) a w).encard ≤ l.L := by
  have hJ : 2 ^ (n + l.rate) * (2 ^ n - 1 + l.k) < (l.A - 1) ^ 2 := hok.2.2.2.2.2.1
  have hL : listBound (2 ^ (n + l.rate)) (2 ^ n - 1 + l.k) l.A ≤ l.L := hok.2.2.2.2.2.2.2.1
  calc (listOf (pts cm (l.rows n)) (l.deg n) a w).encard
      ≤ (listBound (l.rows n) (l.deg n) l.A : ℕ∞) :=
        fold_list E (l.rows n) m (l.deg n) l.A a (pts cm (l.rows n)) w (pts_injective hok hcm) hJ ha
    _ ≤ l.L := by exact_mod_cast hL

end Aggregate.Iop
