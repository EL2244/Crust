import Moulin.Proof.Renyi.HTabSpec

open Finset

namespace Moulin.Proof.Renyi.H.Hpack
open Moulin.Proof.Renyi.H.Htab

def evL (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + b * evL b l

lemma evL_eq (b : ℕ) : ∀ l : List ℕ, evL b l = ∑ i ∈ range l.length, l.getD i 0 * b ^ i
  | [] => by simp [evL]
  | a :: l => by
    rw [evL, evL_eq b l, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma evL_pairUp (k : ℕ) : ∀ l : List ℕ, evL (2 ^ k * 2 ^ k) (pairUp k l) = evL (2 ^ k) l
  | [] => by simp [pairUp, evL]
  | [a] => by simp [pairUp, evL]
  | a :: c :: rest => by
    rw [pairUp, evL, evL_pairUp k rest, evL, evL, Nat.shiftLeft_eq]; ring

lemma len_pairUp (k : ℕ) : ∀ l : List ℕ, (pairUp k l).length = (l.length + 1) / 2
  | [] => by simp [pairUp]
  | [a] => by simp [pairUp]
  | a :: c :: rest => by
    rw [pairUp, List.length_cons, len_pairUp k rest]; simp only [List.length_cons]; omega

lemma evL_packUp (w : ℕ) : ∀ (n k : ℕ) (l : List ℕ),
    evL (2 ^ (w * 2 ^ (k + n))) (packUp w k n l) = evL (2 ^ (w * 2 ^ k)) l
  | 0, k, l => by simp [packUp]
  | n + 1, k, l => by
    rw [packUp, show k + (n + 1) = (k + 1) + n by ring, evL_packUp w n (k + 1),
      ← evL_pairUp (w * 2 ^ k) l]
    congr 1
    rw [← pow_add]; congr 1; ring

lemma len_packUp (w : ℕ) : ∀ (n k : ℕ) (l : List ℕ), l.length ≤ 2 ^ n →
    (packUp w k n l).length ≤ 1
  | 0, k, l, h => by simpa [packUp] using h
  | n + 1, k, l, h => by
    rw [packUp]
    refine len_packUp w n (k + 1) _ ?_
    rw [len_pairUp]
    rw [pow_succ] at h
    omega

lemma evL_short (b : ℕ) : ∀ l : List ℕ, l.length ≤ 1 → evL b l = l.headD 0
  | [], _ => by simp [evL]
  | [a], _ => by simp [evL]
  | a :: c :: rest, h => by simp at h

theorem packR_eq (w d : ℕ) (l : List ℕ) (h : l.length ≤ 2 ^ d) :
    packR w d l = ∑ i ∈ range l.length, l.getD i 0 * 2 ^ (w * i) := by
  have e := evL_packUp w d 0 l
  rw [zero_add, pow_zero, mul_one, evL_short _ _ (len_packUp w d 0 l h)] at e
  unfold packR
  rw [e, evL_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_mul]

lemma sum_eq_range : ∀ l : List ℕ, l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, sum_eq_range l, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

lemma digit_of_lt (x : ℕ) (hx : 0 < x) (c : ℕ → ℕ) (hc : ∀ n, c n < x) (N : ℕ) :
    ∑ n ∈ range N, c n * x ^ n < x ^ N ∧
      ∀ m < N, (∑ n ∈ range N, c n * x ^ n) / x ^ m % x = c m := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨hlt, hdig⟩ := ih
    rw [Finset.sum_range_succ]
    have hxm : ∀ m, 0 < x ^ m := fun m => pow_pos hx m
    refine ⟨?_, fun m hm => ?_⟩
    · have h1 : c N * x ^ N + x ^ N ≤ x * x ^ N := by
        have := hc N; nlinarith [hxm N]
      rw [pow_succ]; nlinarith
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
      · have e : x ^ N = x ^ m * x ^ (N - m) := by rw [← pow_add]; congr 1; omega
        rw [e, show ∑ n ∈ range N, c n * x ^ n + c N * (x ^ m * x ^ (N - m)) =
            ∑ n ∈ range N, c n * x ^ n + (c N * x ^ (N - m)) * x ^ m by ring,
          Nat.add_mul_div_right _ _ (hxm m)]
        obtain ⟨k, hk⟩ : ∃ k, N - m = k + 1 := ⟨N - m - 1, by omega⟩
        rw [hk, pow_succ, show c N * (x ^ k * x) = (c N * x ^ k) * x by ring,
          Nat.add_mul_mod_self_right]
        exact hdig m hm
      · subst hm
        rw [Nat.add_mul_div_right _ _ (hxm m), Nat.div_eq_of_lt hlt, zero_add,
          Nat.mod_eq_of_lt (hc m)]

def coef (A G : List ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range A.length, ∑ j ∈ range G.length, ∑ k ∈ range A.length,
    if i + j + k = n then A.getD i 0 * G.getD j 0 * A.getD k 0 else 0

lemma prod_eq (A G : List ℕ) (x : ℕ) :
    (∑ i ∈ range A.length, A.getD i 0 * x ^ i) * (∑ j ∈ range G.length, G.getD j 0 * x ^ j) *
      (∑ k ∈ range A.length, A.getD k 0 * x ^ k) =
    ∑ n ∈ range (2 * A.length + G.length), coef A G n * x ^ n := by
  have lhs : (∑ i ∈ range A.length, A.getD i 0 * x ^ i) *
      (∑ j ∈ range G.length, G.getD j 0 * x ^ j) * (∑ k ∈ range A.length, A.getD k 0 * x ^ k) =
      ∑ i ∈ range A.length, ∑ j ∈ range G.length, ∑ k ∈ range A.length,
        A.getD i 0 * G.getD j 0 * A.getD k 0 * x ^ (i + j + k) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, pow_add]; ring
  have inner : ∀ i ∈ range A.length, ∀ j ∈ range G.length, ∀ k ∈ range A.length,
      ∑ n ∈ range (2 * A.length + G.length),
        (if i + j + k = n then A.getD i 0 * G.getD j 0 * A.getD k 0 else 0) * x ^ n
        = A.getD i 0 * G.getD j 0 * A.getD k 0 * x ^ (i + j + k) := by
    intro i hi j hj k hk
    have hn : i + j + k ∈ range (2 * A.length + G.length) := by
      simp only [Finset.mem_range] at *; omega
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos hn]
  rw [lhs]
  symm
  calc ∑ n ∈ range (2 * A.length + G.length), coef A G n * x ^ n
      = ∑ n ∈ range (2 * A.length + G.length), ∑ i ∈ range A.length, ∑ j ∈ range G.length,
          ∑ k ∈ range A.length,
          (if i + j + k = n then A.getD i 0 * G.getD j 0 * A.getD k 0 else 0) * x ^ n := by
        simp only [coef, Finset.sum_mul]
    _ = ∑ i ∈ range A.length, ∑ n ∈ range (2 * A.length + G.length), ∑ j ∈ range G.length,
          ∑ k ∈ range A.length,
          (if i + j + k = n then A.getD i 0 * G.getD j 0 * A.getD k 0 else 0) * x ^ n :=
        Finset.sum_comm
    _ = ∑ i ∈ range A.length, ∑ j ∈ range G.length, ∑ n ∈ range (2 * A.length + G.length),
          ∑ k ∈ range A.length,
          (if i + j + k = n then A.getD i 0 * G.getD j 0 * A.getD k 0 else 0) * x ^ n :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i ∈ range A.length, ∑ j ∈ range G.length, ∑ k ∈ range A.length,
          ∑ n ∈ range (2 * A.length + G.length),
          (if i + j + k = n then A.getD i 0 * G.getD j 0 * A.getD k 0 else 0) * x ^ n :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        Finset.sum_congr rfl fun k hk => inner i hi j hj k hk

lemma coef_le (A G : List ℕ) (n : ℕ) : coef A G n ≤ A.sum ^ 2 * G.sum := by
  rw [sum_eq_range A, sum_eq_range G]
  calc coef A G n ≤ ∑ i ∈ range A.length, ∑ j ∈ range G.length, ∑ k ∈ range A.length,
        A.getD i 0 * G.getD j 0 * A.getD k 0 := by
        unfold coef
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        split_ifs <;> simp
    _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

lemma coef_zero (A G : List ℕ) (n : ℕ) (hn : 2 * A.length + G.length ≤ n) : coef A G n = 0 := by
  unfold coef
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
    Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_range] at hi hj hk
  rw [if_neg (by omega)]

theorem specCentral : SpecCentral := by
  intro W D dG A G hA hG hsum
  have hx : 0 < 2 ^ W := by positivity
  have hc : ∀ n, coef A G n < 2 ^ W := fun n => lt_of_le_of_lt (coef_le A G n) hsum
  obtain ⟨hlt, hdig⟩ := digit_of_lt (2 ^ W) hx (coef A G) hc (2 * A.length + G.length)
  have e1 : ∀ l : List ℕ, ∑ i ∈ range l.length, l.getD i 0 * 2 ^ (W * i) =
      ∑ i ∈ range l.length, l.getD i 0 * (2 ^ W) ^ i := fun l =>
    Finset.sum_congr rfl fun i _ => by rw [pow_mul]
  show ((packR W 15 A * packR W dG G * packR W 15 A) >>> (W * (2 * T + D))) % 2 ^ W =
    coef A G (2 * T + D)
  rw [packR_eq W 15 A hA, packR_eq W dG G hG, e1, e1, prod_eq A G (2 ^ W),
    Nat.shiftRight_eq_div_pow, pow_mul]
  by_cases hm : 2 * T + D < 2 * A.length + G.length
  · exact hdig _ hm
  · have hle : (2 ^ W) ^ (2 * A.length + G.length) ≤ (2 ^ W) ^ (2 * T + D) :=
      Nat.pow_le_pow_right hx (not_lt.1 hm)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle), Nat.zero_mod, coef_zero A G _ (not_lt.1 hm)]

end Moulin.Proof.Renyi.H.Hpack
