import Mathlib
import Moulin.Proof.Renyi.NumTabDefs

open Finset
namespace Moulin.Proof.Renyi.Tab

def S (W : ℕ) (a : ℕ → ℕ) (off n : ℕ) : ℕ := ∑ k ∈ range n, a (off + k) * 2 ^ (W * k)
def conv (a b : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range (j + 1), a i * b (j - i)

lemma low_eq (P e : ℕ) : low P e = P % 2 ^ e := by
  unfold low
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := Nat.div_add_mod P (2 ^ e)
  rw [mul_comm] at this
  omega

lemma S_add (W : ℕ) (a : ℕ → ℕ) (off n m : ℕ) :
    S W a off (n + m) = S W a off n + S W a (off + n) m * 2 ^ (W * n) := by
  unfold S
  rw [sum_range_add, sum_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [add_assoc, mul_add, pow_add]; ring

lemma S_lt (W : ℕ) (a : ℕ → ℕ) (off n : ℕ) (h : ∀ k < n, a (off + k) < 2 ^ W) :
    S W a off n < 2 ^ (W * n) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h n (by omega)
    have : S W a off (n + 1) = S W a off n + a (off + n) * 2 ^ (W * n) := by
      unfold S; rw [sum_range_succ]
    rw [this, mul_add, mul_one, pow_add]
    have h3 : (a (off + n) + 1) * 2 ^ (W * n) ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2
    nlinarith

lemma split_low (W : ℕ) (a : ℕ → ℕ) (off n : ℕ) (R : ℕ) (h : ∀ k < n, a (off + k) < 2 ^ W) :
    low (S W a off n + R * 2 ^ (W * n)) (W * n) = S W a off n := by
  rw [low_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (S_lt W a off n h)]

lemma split_high (W : ℕ) (a : ℕ → ℕ) (off n : ℕ) (R : ℕ) (h : ∀ k < n, a (off + k) < 2 ^ W) :
    (S W a off n + R * 2 ^ (W * n)) >>> (W * n) = R := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (S_lt W a off n h), zero_add]

lemma S_one (W : ℕ) (a : ℕ → ℕ) (off : ℕ) : S W a off 1 = a off := by simp [S]

lemma S_two (W : ℕ) (a : ℕ → ℕ) (off d : ℕ) :
    S W a off (2 ^ (d + 1)) = S W a off (2 ^ d) + S W a (off + 2 ^ d) (2 ^ d) * 2 ^ (W * 2 ^ d) := by
  rw [pow_succ, mul_two, S_add]

lemma packT_eq (W : ℕ) (f : ℕ → ℕ) (d off : ℕ) : packT W f d off = S W f off (2 ^ d) := by
  induction d generalizing off with
  | zero => simp [packT, S_one]
  | succ d ih => rw [packT, ih, ih, Nat.shiftLeft_eq, S_two]

lemma mapD_eq (W : ℕ) (g : ℕ → ℕ → ℕ) (a : ℕ → ℕ) (d off : ℕ)
    (h : ∀ k < 2 ^ d, a (off + k) < 2 ^ W) :
    mapD W g d off (S W a off (2 ^ d)) = S W (fun i => g i (a i)) off (2 ^ d) := by
  induction d generalizing off with
  | zero => simp [mapD, S_one]
  | succ d ih =>
    have h1 : ∀ k < 2 ^ d, a (off + k) < 2 ^ W := fun k hk => h k (by rw [pow_succ]; omega)
    have h2 : ∀ k < 2 ^ d, a (off + 2 ^ d + k) < 2 ^ W := fun k hk => by
      rw [add_assoc]; exact h _ (by rw [pow_succ]; omega)
    rw [mapD, S_two, split_low W a off _ _ h1, split_high W a off _ _ h1, ih _ h1, ih _ h2,
      Nat.shiftLeft_eq, S_two]

lemma chk_sound (W : ℕ) (p : ℕ → ℕ → ℕ → Bool) (a b : ℕ → ℕ) (d off : ℕ)
    (ha : ∀ k < 2 ^ d, a (off + k) < 2 ^ W) (hb : ∀ k < 2 ^ d, b (off + k) < 2 ^ W)
    (h : chk W p d off (S W a off (2 ^ d)) (S W b off (2 ^ d)) = true) :
    ∀ k < 2 ^ d, p (off + k) (a (off + k)) (b (off + k)) = true := by
  induction d generalizing off with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    simpa [chk, S_one] using h
  | succ d ih =>
    have a1 : ∀ k < 2 ^ d, a (off + k) < 2 ^ W := fun k hk => ha k (by rw [pow_succ]; omega)
    have a2 : ∀ k < 2 ^ d, a (off + 2 ^ d + k) < 2 ^ W := fun k hk => by
      rw [add_assoc]; exact ha _ (by rw [pow_succ]; omega)
    have b1 : ∀ k < 2 ^ d, b (off + k) < 2 ^ W := fun k hk => hb k (by rw [pow_succ]; omega)
    have b2 : ∀ k < 2 ^ d, b (off + 2 ^ d + k) < 2 ^ W := fun k hk => by
      rw [add_assoc]; exact hb _ (by rw [pow_succ]; omega)
    rw [chk, S_two, S_two, split_low W a off _ _ a1, split_high W a off _ _ a1,
      split_low W b off _ _ b1, split_high W b off _ _ b1, Bool.and_eq_true] at h
    intro k hk
    by_cases hk' : k < 2 ^ d
    · exact ih off a1 b1 h.1 k hk'
    · have := ih _ a2 b2 h.2 (k - 2 ^ d) (by rw [pow_succ] at hk; omega)
      rwa [show off + 2 ^ d + (k - 2 ^ d) = off + k by omega] at this

lemma S_mul (W : ℕ) (a b : ℕ → ℕ) (n : ℕ) :
    ∃ R, S W a 0 n * S W b 0 n = S W (conv a b) 0 n + R * 2 ^ (W * n) := by
  have e1 : S W (conv a b) 0 n =
      ∑ m ∈ range n, ∑ k ∈ range (n - m), a m * 2 ^ (W * m) * (b k * 2 ^ (W * k)) := by
    rw [← sum_range_diag_flip n fun m k => a m * 2 ^ (W * m) * (b k * 2 ^ (W * k))]
    unfold S conv
    refine sum_congr rfl fun j _ => ?_
    rw [zero_add, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := by have := mem_range.1 hi; omega
    have : 2 ^ (W * j) = 2 ^ (W * i) * 2 ^ (W * (j - i)) := by
      rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hi']
    rw [this]; ring
  refine ⟨∑ m ∈ range n, ∑ k ∈ range m, a m * b (n - m + k) * 2 ^ (W * k), ?_⟩
  rw [e1, sum_mul, ← sum_add_distrib]
  unfold S
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := (mem_range.1 hm).le
  have hn : range n = range (n - m + m) := by rw [Nat.sub_add_cancel hm']
  rw [hn, sum_range_add, mul_add, mul_sum, mul_sum, sum_mul]
  simp only [zero_add]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have : 2 ^ (W * m) * 2 ^ (W * (n - m + k)) = 2 ^ (W * k) * 2 ^ (W * n) := by
    rw [← pow_add, ← pow_add, ← mul_add, ← mul_add]; congr 2; omega
  calc a m * 2 ^ (W * m) * (b (n - m + k) * 2 ^ (W * (n - m + k)))
      = a m * b (n - m + k) * (2 ^ (W * m) * 2 ^ (W * (n - m + k))) := by ring
    _ = _ := by rw [this]; ring

lemma conv_lt {W d hb : ℕ} (hW : 2 * hb + d ≤ W) {a b : ℕ → ℕ} (ha : ∀ k < 2 ^ d, a k < 2 ^ hb)
    (hb' : ∀ k < 2 ^ d, b k < 2 ^ hb) : ∀ k < 2 ^ d, conv a b k < 2 ^ W := by
  intro k hk
  have h1 : conv a b k < ∑ _i ∈ range (k + 1), 2 ^ hb * 2 ^ hb := by
    refine sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun i hi => ?_
    have := mem_range.1 hi
    exact Nat.mul_lt_mul'' (ha i (by omega)) (hb' _ (by omega))
  rw [sum_const, card_range, smul_eq_mul] at h1
  calc conv a b k < (k + 1) * (2 ^ hb * 2 ^ hb) := h1
    _ ≤ 2 ^ d * (2 ^ hb * 2 ^ hb) := Nat.mul_le_mul_right _ hk
    _ = 2 ^ (2 * hb + d) := by rw [← pow_add, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW

def bconv (u v : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range (j + 1), u i * v (j - i) * (2 * j).choose (2 * i)

lemma F2_eq (i : ℕ) : F2 i = (2 * i).factorial := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have : F2 (i + 1) = F2 i * ((2 * i + 1) * (2 * i + 2)) := rfl
    rw [this, ih, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring

lemma D2_eq (l : ℕ) : D2 l = (2 * l - 1).doubleFactorial := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have : D2 (l + 1) = D2 l * (2 * l + 1) := rfl
    rw [this, ih, show 2 * (l + 1) - 1 = 2 * l + 1 by omega, Nat.doubleFactorial_add_one,
      mul_comm]

lemma q_mul {J i : ℕ} (h : i ≤ J) : F2 J / F2 i * F2 i = F2 J := by
  rw [F2_eq, F2_eq]; exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))

lemma F2_pos (i : ℕ) : 0 < F2 i := by rw [F2_eq]; exact Nat.factorial_pos _

lemma q_pos {J i : ℕ} (h : i ≤ J) : 0 < F2 J / F2 i := by
  have := q_mul h; have := F2_pos J
  rcases Nat.eq_zero_or_pos (F2 J / F2 i) with h0 | h0
  · simp_all
  · exact h0

lemma conv_nrmz (J : ℕ) (u v : ℕ → ℕ) (j : ℕ) :
    (if j ≤ J then conv (nrmz J u) (nrmz J v) j / F2 J else 0) = nrmz J (bconv u v) j := by
  unfold nrmz
  split_ifs with hj
  · have : conv (fun i => if i ≤ J then u i * (F2 J / F2 i) else 0)
        (fun i => if i ≤ J then v i * (F2 J / F2 i) else 0) j
        = bconv u v j * (F2 J / F2 j) * F2 J := by
      unfold conv bconv
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ j := by have := mem_range.1 hi; omega
      simp only [if_pos (show i ≤ J by omega), if_pos (show j - i ≤ J by omega)]
      have key : F2 J / F2 i * (F2 J / F2 (j - i)) = (2 * j).choose (2 * i) * (F2 J / F2 j) * F2 J := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (F2_pos i) (F2_pos (j - i)))
        have c1 : (2 * j).choose (2 * i) * F2 i * F2 (j - i) = F2 j := by
          rw [F2_eq, F2_eq, F2_eq, show 2 * (j - i) = 2 * j - 2 * i by omega]
          exact Nat.choose_mul_factorial_mul_factorial (by omega)
        have q1 := q_mul (show i ≤ J by omega)
        have q2 := q_mul (show j - i ≤ J by omega)
        have q3 := q_mul hj
        calc F2 J / F2 i * (F2 J / F2 (j - i)) * (F2 i * F2 (j - i))
            = (F2 J / F2 i * F2 i) * (F2 J / F2 (j - i) * F2 (j - i)) := by ring
          _ = (F2 J / F2 j * F2 j) * F2 J := by rw [q1, q2, q3]
          _ = (F2 J / F2 j * ((2 * j).choose (2 * i) * F2 i * F2 (j - i))) * F2 J := by rw [c1]
          _ = _ := by ring
      calc u i * (F2 J / F2 i) * (v (j - i) * (F2 J / F2 (j - i)))
          = u i * v (j - i) * (F2 J / F2 i * (F2 J / F2 (j - i))) := by ring
        _ = _ := by rw [key]; ring
    rw [this, Nat.mul_div_cancel _ (F2_pos J)]
  · rfl

def Bd (d e : ℕ) (a : ℕ → ℕ) : Prop := ∀ k < 2 ^ d, a k < 2 ^ e

lemma mulP_eq {W d hb J : ℕ} (hW : 2 * hb + d ≤ W) {u v : ℕ → ℕ} (hu : Bd d hb (nrmz J u))
    (hv : Bd d hb (nrmz J v)) :
    mulP W d J (S W (nrmz J u) 0 (2 ^ d)) (S W (nrmz J v) 0 (2 ^ d))
      = S W (nrmz J (bconv u v)) 0 (2 ^ d) ∧ Bd d W (nrmz J (bconv u v)) := by
  have hc := conv_lt hW hu hv
  have hc' : ∀ k < 2 ^ d, conv (nrmz J u) (nrmz J v) (0 + k) < 2 ^ W := by simpa using hc
  obtain ⟨R, hR⟩ := S_mul W (nrmz J u) (nrmz J v) (2 ^ d)
  constructor
  · unfold mulP
    rw [hR, split_low W _ 0 _ _ hc', mapD_eq W _ _ d 0 hc']
    congr 1
    funext j
    exact conv_nrmz J u v j
  · intro k hk
    rw [← conv_nrmz]
    split_ifs
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hc k hk)
    · positivity

lemma lt_of_ble {x e : ℕ} (h : Nat.ble (x >>> e) 0 = true) : x < 2 ^ e := by
  rw [Nat.ble_eq, Nat.shiftRight_eq_div_pow, Nat.le_zero, Nat.div_eq_zero_iff] at h
  rcases h with h | h
  · exact absurd h (by positivity)
  · exact h

lemma smallF_sound {d hb : ℕ} {f : ℕ → ℕ} (h : smallF d hb f = true) : Bd d hb f := by
  intro k hk
  unfold smallF at h
  rw [List.all_eq_true] at h
  exact lt_of_ble (h k (List.mem_range.2 hk))

lemma chk_sound0 {W d : ℕ} {p : ℕ → ℕ → ℕ → Bool} {a b : ℕ → ℕ} (ha : Bd d W a) (hb : Bd d W b)
    (h : chk W p d 0 (S W a 0 (2 ^ d)) (S W b 0 (2 ^ d)) = true) :
    ∀ k < 2 ^ d, p k (a k) (b k) = true := by
  have := chk_sound W p a b d 0 (fun k hk => by rw [zero_add]; exact ha k hk) (fun k hk => by rw [zero_add]; exact hb k hk) h
  simpa using this

lemma small_sound {W d hb : ℕ} {a b : ℕ → ℕ} (ha : Bd d W a) (hb' : Bd d W b)
    (h : small W d hb (S W a 0 (2 ^ d)) (S W b 0 (2 ^ d)) = true) : Bd d hb a ∧ Bd d hb b := by
  have := chk_sound0 ha hb' h
  constructor <;> intro k hk <;> have := this k hk <;> rw [Bool.and_eq_true] at this
  · exact lt_of_ble this.1
  · exact lt_of_ble this.2

end Moulin.Proof.Renyi.Tab
