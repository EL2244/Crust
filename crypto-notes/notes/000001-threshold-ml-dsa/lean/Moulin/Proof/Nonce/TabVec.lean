import Moulin.Proof.Nonce.TabDefs
import Moulin.Proof.Renyi.NumTabKron
open Moulin.Proof.Renyi

open Finset

namespace Moulin.Proof.Nonce.Htab

def vsum (W n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ range n, a i * 2 ^ (W * i)

def Fits (W n : ℕ) (a : ℕ → ℕ) : Prop := ∀ i < n, a i < 2 ^ W

lemma vsum_succ (W n : ℕ) (a : ℕ → ℕ) : vsum W (n + 1) a = vsum W n a + a n * 2 ^ (W * n) := by
  unfold vsum; rw [sum_range_succ]

lemma vsum_lt {W n : ℕ} {a : ℕ → ℕ} (h : Fits W n a) : vsum W n a < 2 ^ (W * n) := by
  induction n with
  | zero => simp [vsum]
  | succ n ih =>
    rw [vsum_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    calc vsum W n a + a n * 2 ^ (W * n) < 2 ^ (W * n) + a n * 2 ^ (W * n) := by omega
      _ = (a n + 1) * 2 ^ (W * n) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (W * (n + 1)) := by rw [← pow_add]; ring_nf

lemma vsum_congr {W n : ℕ} {a b : ℕ → ℕ} (h : ∀ i < n, a i = b i) : vsum W n a = vsum W n b :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

lemma vsum_add (W n : ℕ) (a b : ℕ → ℕ) : vsum W n a + vsum W n b = vsum W n (fun i => a i + b i) := by
  unfold vsum; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

lemma vsum_mul (W n : ℕ) (a : ℕ → ℕ) (c : ℕ) : vsum W n a * c = vsum W n (fun i => a i * c) := by
  unfold vsum; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring

lemma vsum_sub {W n : ℕ} {a b : ℕ → ℕ} (h : ∀ i < n, b i ≤ a i) :
    vsum W n a - vsum W n b = vsum W n (fun i => a i - b i) := by
  have e : vsum W n a = vsum W n (fun i => a i - b i) + vsum W n b := by
    rw [vsum_add]; exact vsum_congr fun i hi => by have := h i hi; omega
  omega

lemma vsum_pow_mul (W n P : ℕ) (a : ℕ → ℕ) : 2 ^ P * vsum W n a = vsum W n (fun i => 2 ^ P * a i) := by
  rw [mul_comm, vsum_mul]; exact vsum_congr fun i _ => by ring

lemma vsum_shiftRight {W n P : ℕ} {a : ℕ → ℕ} (h : ∀ i < n, 2 ^ P ∣ a i) :
    vsum W n a >>> P = vsum W n (fun i => a i / 2 ^ P) := by
  have e : vsum W n a = 2 ^ P * vsum W n (fun i => a i / 2 ^ P) := by
    rw [vsum_pow_mul]; exact vsum_congr fun i hi => (Nat.mul_div_cancel' (h i hi)).symm
  rw [Nat.shiftRight_eq_div_pow, e, Nat.mul_div_cancel_left _ (by positivity)]

lemma vsum_append (W n m : ℕ) (a b : ℕ → ℕ) :
    vsum W n a + vsum W m b * 2 ^ (W * n) = vsum W (n + m) (fun i => if i < n then a i else b (i - n)) := by
  unfold vsum
  rw [sum_range_add, sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by dsimp only; rw [if_pos (mem_range.1 hi)]
  · refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [if_neg (by omega), show n + i - n = i by omega, mul_assoc, ← pow_add]
    congr 2; ring

lemma vsum_pad {W n n' : ℕ} (a : ℕ → ℕ) (h : n ≤ n') :
    vsum W n a = vsum W n' (fun i => if i < n then a i else 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← vsum_append W n k a (fun _ => 0)]
  have : vsum W k (fun _ => 0) = 0 := by simp [vsum]
  rw [this]; simp

theorem testBit_vsum {W n : ℕ} {a : ℕ → ℕ} (hW : 0 < W) (h : Fits W n a) (i : ℕ) :
    (vsum W n a).testBit i = (decide (i / W < n) && (a (i / W)).testBit (i % W)) := by
  induction n with
  | zero => simp [vsum]
  | succ n ih =>
    have h' : Fits W n a := fun j hj => h j (by omega)
    rw [vsum_succ, add_comm, mul_comm (a n), Nat.testBit_two_pow_mul_add _ (vsum_lt h')]
    by_cases hi : i < W * n
    · rw [if_pos hi, ih h']
      have hq : i / W < n := (Nat.div_lt_iff_lt_mul hW).2 (by rw [mul_comm]; exact hi)
      simp [hq, show i / W < n + 1 by omega]
    · rw [if_neg hi]
      replace hi := not_lt.1 hi
      by_cases hi2 : i < W * (n + 1)
      · have hq : i / W = n := by
          apply Nat.div_eq_of_lt_le
          · rw [mul_comm]; exact hi
          · rw [mul_comm]; linarith [hi2, show W * (n + 1) = W * n + W by ring]
        have hr : i % W = i - W * n := by
          have := Nat.div_add_mod i W; rw [hq] at this; omega
        simp [hq, hr]
      · replace hi2 := not_lt.1 hi2
        have hq : ¬ i / W < n + 1 := by
          rw [not_lt, Nat.le_div_iff_mul_le hW]; rw [mul_comm]; exact hi2
        have hb : (a n).testBit (i - W * n) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (h n (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by rw [show W * (n + 1) = W * n + W by ring] at hi2; omega)))
        rw [hb]; simp [hq]

lemma fits_and {W n : ℕ} (a b : ℕ → ℕ) (hb : Fits W n b) : Fits W n (fun i => a i &&& b i) :=
  fun i hi => Nat.and_lt_two_pow _ (hb i hi)

theorem vsum_and {W n : ℕ} {a b : ℕ → ℕ} (hW : 0 < W) (ha : Fits W n a) (hb : Fits W n b) :
    vsum W n a &&& vsum W n b = vsum W n (fun i => a i &&& b i) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_vsum hW ha, testBit_vsum hW hb, testBit_vsum hW (fits_and a b hb),
    Nat.testBit_and]
  cases decide (i / W < n) <;> simp

theorem vsum_and_pad {W n n' : ℕ} {a b : ℕ → ℕ} (hW : 0 < W) (hn : n ≤ n') (ha : Fits W n a)
    (hb : Fits W n' b) : vsum W n a &&& vsum W n' b = vsum W n (fun i => a i &&& b i) := by
  rw [vsum_pad a hn, vsum_and hW (fun i hi => by split_ifs with h; exact ha i h; positivity) hb,
    vsum_pad _ hn]
  exact vsum_congr fun i hi => by split_ifs <;> simp

lemma vsum_and_pad' {W n n' : ℕ} {a b : ℕ → ℕ} (hW : 0 < W) (hn : n ≤ n') (ha : Fits W n' a)
    (hb : Fits W n b) : vsum W n' a &&& vsum W n b = vsum W n (fun i => a i &&& b i) := by
  rw [Nat.land_comm, vsum_and_pad hW hn hb ha]
  exact vsum_congr fun i _ => Nat.land_comm _ _

theorem vsum_digit {W n : ℕ} {a : ℕ → ℕ} (hW : 0 < W) (h : Fits W n a) (m : ℕ) :
    (vsum W n a >>> (W * m)) % 2 ^ W = if m < n then a m else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_vsum hW h]
  by_cases hi : i < W
  · have hq : (W * m + i) / W = m := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hi, zero_add]
    have hr : (W * m + i) % W = i := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    rw [hq, hr]
    split_ifs with hm <;> simp [hi, hm]
  · have : decide (i < W) = false := by simp [hi]
    rw [this, Bool.false_and]
    split_ifs with hm
    · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (h m hm) (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
    · simp

lemma low_vsum {W n m : ℕ} {a : ℕ → ℕ} (h : Fits W n a) (hm : m ≤ n) :
    Tab.low (vsum W n a) (W * m) = vsum W m a := by
  rw [Tab.low_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e : vsum W (m + k) a = vsum W m a + vsum W k (fun i => a (m + i)) * 2 ^ (W * m) := by
    rw [vsum_append]; exact vsum_congr fun i hi => by split_ifs with h'; rfl; congr 1; omega
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (vsum_lt fun i hi => h i (by omega))]

lemma vsum_mod (W n : ℕ) (a : ℕ → ℕ) : vsum W n a % (2 ^ W - 1) = (∑ i ∈ range n, a i) % (2 ^ W - 1) := by
  have h1 : 2 ^ W ≡ 1 [MOD 2 ^ W - 1] := by
    have : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    exact (Nat.modEq_iff_dvd' this).2 dvd_rfl |>.symm
  unfold vsum
  refine Nat.ModEq.sum fun i _ => ?_
  have h2 : 2 ^ (W * i) ≡ 1 [MOD 2 ^ W - 1] := by
    rw [pow_mul]; simpa using h1.pow i
  simpa using (Nat.ModEq.refl (a i)).mul h2

lemma rep_eq (w x : ℕ) (k : ℕ) : rep w x k = vsum w (2 ^ k) (fun _ => x) := by
  induction k with
  | zero => simp [rep, vsum]
  | succ k ih =>
    rw [rep, ih, Nat.shiftLeft_eq, vsum_append, pow_succ, mul_two]
    exact vsum_congr fun i _ => by split_ifs <;> rfl

lemma vsum_full (W n : ℕ) : vsum W n (fun _ => 2 ^ W - 1) = 2 ^ (W * n) - 1 := by
  induction n with
  | zero => simp [vsum]
  | succ n ih =>
    rw [vsum_succ, ih]
    have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have e : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by rw [← pow_add]; ring_nf
    rw [e]
    zify [h1, h2, Nat.one_le_two_pow (n := W * (n + 1)), Nat.mul_le_mul h2 h1]
    ring

lemma vsum_nest (W L N : ℕ) (f : ℕ → ℕ) :
    vsum (W * L) N (fun _ => vsum W L f) = vsum W (L * N) (fun i => f (i % L)) := by
  induction N with
  | zero => simp [vsum]
  | succ N ih =>
    rw [vsum_succ, ih, show L * (N + 1) = L * N + L by ring, show W * L * N = W * (L * N) by ring,
      vsum_append]
    refine vsum_congr fun i hi => ?_
    split_ifs with h
    · rfl
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [Nat.add_comm (L * N) r, Nat.add_mul_mod_self_left, show r + L * N - L * N = r by omega]
      by_cases hr : r < L
      · rw [Nat.mod_eq_of_lt hr]
      · exfalso; omega

theorem msk_eq {W K j : ℕ} (hj : j < K) :
    msk W K j = vsum W (2 ^ K) (fun i => if i / 2 ^ j % 2 = 1 then 2 ^ W - 1 else 0) := by
  have hblk : ((1 <<< (W * 2 ^ j)) - 1) <<< (W * 2 ^ j) =
      vsum W (2 ^ (j + 1)) (fun i => if i < 2 ^ j then 0 else 2 ^ W - 1) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, ← vsum_full]
    have e := vsum_append W (2 ^ j) (2 ^ j) (fun _ => 0) (fun _ => 2 ^ W - 1)
    rw [show vsum W (2 ^ j) (fun _ => 0) = 0 by simp [vsum], zero_add] at e
    rw [e, pow_succ, mul_two]
  unfold msk
  rw [hblk, rep_eq, vsum_nest, show 2 ^ (j + 1) * 2 ^ (K - j - 1) = 2 ^ K by
    rw [← pow_add]; congr 1; omega]
  refine vsum_congr fun i _ => ?_
  have e := Nat.mod_pow_succ (x := i) (b := 2) (k := j)
  have h1 : i % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have h2 : i / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hb : i / 2 ^ j % 2 = 1
  · rw [if_pos hb, if_neg (by rw [e, hb]; omega)]
  · have hb0 : i / 2 ^ j % 2 = 0 := by omega
    rw [if_neg hb, if_pos (by rw [e, hb0]; omega)]

end Moulin.Proof.Nonce.Htab
