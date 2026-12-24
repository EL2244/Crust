import Mathlib
import Graupel.Proof.Rejection.NumTabDefs

open Finset
namespace Mldsa.LawG.Tab

def S (W : ℕ) (a : ℕ → ℕ) (off n : ℕ) : ℕ := ∑ k ∈ range n, a (off + k) * 2 ^ (W * k)
def conv (a b : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range (j + 1), a i * b (j - i)

lemma low_eq (P e : ℕ) : low P e = P % 2 ^ e := by rw [low, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

@[simp] lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := rfl

lemma mG_eq (z : ℕ) {G : List (List (ℕ × ℕ))} {rows : List (ℕ × ℕ)} (h : rows.Perm (spread G)) : mG z G = mT z rows := by
  funext i
  rw [mG, mT, (h.map _).sum_eq]
  congr 2
  clear h
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [List.foldr_cons, ih, spread, spread, List.foldr_cons, List.map_append, List.sum_append, List.map_map, mul_add_one,
      Nat.add_right_comm, Nat.add_sub_cancel, add_comm, ← List.sum_map_mul_right]
    refine congrArg _ (congrArg _ (List.map_congr_left fun r _ => ?_))
    show _ = r.1 * (2 * r.2) ^ (2 * i)
    rw [mul_pow, pow_mul 2]; ring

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

lemma F1_eq (i : ℕ) : F1 i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have : F1 (i + 1) = F1 i * (i + 1) := rfl
    rw [this, ih, Nat.factorial_succ]; ring

lemma D2_eq (l : ℕ) : D2 l = (2 * l - 1).doubleFactorial := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have : D2 (l + 1) = D2 l * (2 * l + 1) := rfl
    rw [this, ih, show 2 * (l + 1) - 1 = 2 * l + 1 by omega, Nat.doubleFactorial_add_one,
      mul_comm]

lemma F2_pos (i : ℕ) : 0 < F2 i := by rw [F2_eq]; exact Nat.factorial_pos _

lemma F2_dvd {i j : ℕ} (h : i ≤ j) (hj : j < 1024) : F2 i * 4 ^ (j - i) ∣ F2 j * 2048 := by
  obtain ⟨R, hR⟩ : F2 i ∣ F2 j := by rw [F2_eq, F2_eq]; exact Nat.factorial_dvd_factorial (by omega)
  have R0 : R ≠ 0 := fun e => by have := F2_pos j; rw [hR, e] at this; omega
  have vi := sub_one_mul_padicValNat_factorial (p := 2) (2 * i)
  have vj := sub_one_mul_padicValNat_factorial (p := 2) (2 * j)
  rw [← F2_eq] at vi vj
  rw [hR, padicValNat.mul (F2_pos i).ne' R0] at vj
  have s1 : (Nat.digits 2 (2 * j)).sum ≤ (Nat.digits 2 (2 * j)).length • 1 :=
    List.sum_le_card_nsmul _ _ fun x hx => Nat.le_of_lt_succ (Nat.digits_lt_base one_lt_two hx)
  have s2 : (Nat.digits 2 (2 * j)).length ≤ 11 := (Nat.digits_length_le_iff one_lt_two _).2 (by omega)
  rw [smul_eq_mul] at s1
  rw [hR, mul_assoc]
  refine Nat.mul_dvd_mul_left _ ?_
  rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, padicValNat_dvd_iff_le (by omega), padicValNat.mul R0 (by decide),
    show 2048 = 2 ^ 11 from rfl, padicValNat.prime_pow]
  omega

lemma H_mul {i : ℕ} (h : i < 1024) : H i * 4 ^ i = F2 i * 2048 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨m, hm⟩ := F2_dvd (Nat.zero_le _) h
    have e : H i * ((2 * i + 1) * (2 * i + 2)) * 4 ^ i = F2 (i + 1) * 2048 := by
      rw [mul_right_comm, ih (by omega), mul_right_comm]; rfl
    have d : H i * ((2 * i + 1) * (2 * i + 2)) = 4 * m :=
      Nat.eq_of_mul_eq_mul_right (pow_pos four_pos i) (by rw [e, hm, show F2 0 = 1 from rfl, Nat.sub_zero]; ring)
    show H i * ((2 * i + 1) * (2 * i + 2)) / 4 * _ = _
    rw [← e, d, Nat.mul_div_cancel_left _ four_pos]; ring

lemma H_pos {i : ℕ} (h : i < 1024) : 0 < H i := Nat.pos_of_mul_pos_right (H_mul h ▸ Nat.mul_pos (F2_pos i) (by decide))

lemma q_mul {J i : ℕ} (hJ : J < 1024) (h : i ≤ J) : nq J i * H i = H J * 2048 := by
  obtain ⟨m, hm⟩ := F2_dvd h hJ
  refine Nat.div_mul_cancel ⟨m, Nat.eq_of_mul_eq_mul_right (pow_pos four_pos J) ?_⟩
  have e : 4 ^ J = 4 ^ i * 4 ^ (J - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  calc H J * 2048 * 4 ^ J = H J * 4 ^ J * 2048 := by ring
    _ = F2 i * 2048 * 4 ^ (J - i) * m := by rw [H_mul hJ, hm]; ring
    _ = _ := by rw [← H_mul (h.trans_lt hJ), e]; ring

lemma q_pos {J i : ℕ} (hJ : J < 1024) (h : i ≤ J) : 0 < nq J i :=
  Nat.pos_of_mul_pos_right (q_mul hJ h ▸ Nat.mul_pos (H_pos hJ) (by decide))

lemma conv_nrmz {J : ℕ} (hJ : J < 1024) (u v : ℕ → ℕ) (j : ℕ) :
    (if j ≤ J then conv (nrmz J u) (nrmz J v) j / H J else 0) = nrmz J (bconv u v) j := by
  unfold nrmz
  split_ifs with hj
  · have : conv (fun i => if i ≤ J then u i * nq J i else 0) (fun i => if i ≤ J then v i * nq J i else 0) j
        = bconv u v j * nq J j * H J := by
      unfold conv bconv
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ j := by have := mem_range.1 hi; omega
      simp only [if_pos (show i ≤ J by omega), if_pos (show j - i ≤ J by omega)]
      have key : nq J i * nq J (j - i) = (2 * j).choose (2 * i) * nq J j * H J := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (H_pos (i := i) (by omega)) (H_pos (i := j - i) (by omega)))
        have c1 : (2 * j).choose (2 * i) * F2 i * F2 (j - i) = F2 j := by
          rw [F2_eq, F2_eq, F2_eq, show 2 * (j - i) = 2 * j - 2 * i by omega]
          exact Nat.choose_mul_factorial_mul_factorial (by omega)
        have c2 : (2 * j).choose (2 * i) * (H i * H (j - i)) = H j * 2048 := by
          refine Nat.eq_of_mul_eq_mul_right (pow_pos four_pos j) ?_
          have e : 4 ^ j = 4 ^ i * 4 ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
          calc _ = (2 * j).choose (2 * i) * (H i * 4 ^ i) * (H (j - i) * 4 ^ (j - i)) := by rw [e]; ring
            _ = (2 * j).choose (2 * i) * F2 i * F2 (j - i) * 2048 * 2048 := by rw [H_mul (by omega), H_mul (by omega)]; ring
            _ = _ := by rw [c1, ← H_mul (hj.trans_lt hJ)]; ring
        have q1 := q_mul hJ (show i ≤ J by omega)
        have q2 := q_mul hJ (show j - i ≤ J by omega)
        have q3 := q_mul hJ hj
        calc nq J i * nq J (j - i) * (H i * H (j - i))
            = (nq J i * H i) * (nq J (j - i) * H (j - i)) := by ring
          _ = (nq J j * H j) * (H J * 2048) := by rw [q1, q2, q3]
          _ = nq J j * H J * (H j * 2048) := by ring
          _ = _ := by rw [← c2]; ring
      calc u i * nq J i * (v (j - i) * nq J (j - i))
          = u i * v (j - i) * (nq J i * nq J (j - i)) := by ring
        _ = _ := by rw [key]; ring
    rw [this, Nat.mul_div_cancel _ (H_pos hJ)]
  · rfl

def Bd (d e : ℕ) (a : ℕ → ℕ) : Prop := ∀ k < 2 ^ d, a k < 2 ^ e

lemma mulP_eq {W d hb J : ℕ} (hJ : J < 1024) (hW : 2 * hb + d ≤ W) {u v : ℕ → ℕ} (hu : Bd d hb (nrmz J u))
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
    exact conv_nrmz hJ u v j
  · intro k hk
    rw [← conv_nrmz hJ]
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

end Mldsa.LawG.Tab
