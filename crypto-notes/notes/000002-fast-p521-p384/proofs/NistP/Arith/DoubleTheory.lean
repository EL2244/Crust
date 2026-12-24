import NistP.Arith.Double
import Mathlib.Tactic
/-! # Exact and rounded results of operations on doubles -/
namespace NistP.Arith
open Isa

/-- `w` is finite and has the value `X * 2^(k - 1074)`. -/
def IsF (k : Nat) (w : W) (X : Int) : Prop := F64.expo w ≠ 2047 ∧ F64.val w = X * 2 ^ k

theorem IsF.f2i {k w X} (h : IsF k w X) (hx : X.natAbs < 2 ^ 62) : f2i k w = BitVec.ofInt 64 X := by
  have p : (2 : Int) ^ k ≠ 0 := by positivity
  have e : F64.val w / 2 ^ k = X := by rw [h.2, Int.mul_ediv_cancel _ p]
  unfold Arith.f2i
  rw [ite_eq_left ⟨h.1, by rw [h.2, Int.mul_emod_left], by rw [e]; exact hx⟩, e]

theorem ofInt_toNat (X : Int) : ((BitVec.ofInt 64 X).toNat : Int) = X % 18446744073709551616 := by
  rw [BitVec.toNat_ofInt]
  have : (0 : Int) ≤ X % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by norm_num)
  rw [Int.toNat_of_nonneg this]; norm_num

theorem isF_of_f2i {k w X} (h : f2i k w = BitVec.ofInt 64 X) (hx : X.natAbs < 2 ^ 62) : IsF k w X := by
  have h' := congrArg (fun v : W => (v.toNat : Int)) h
  simp only [ofInt_toNat] at h'
  unfold Arith.f2i at h'
  split at h'
  · rename_i c
    rw [ofInt_toNat] at h'
    obtain ⟨c1, c2, c3⟩ := c
    have e : F64.val w / 2 ^ k = X := by
      generalize F64.val w / 2 ^ k = Y at *
      omega
    refine ⟨c1, ?_⟩
    rw [← e, Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero c2)]
  · have : ((0x8000000000000000 : W).toNat : Int) = 9223372036854775808 := by decide
    rw [this] at h'
    omega

/-! ## Rounding of integers -/

theorem rne_err (n s : Nat) : 2 * n ≤ 2 * (2 ^ s * F64.rne n s) + 2 ^ s ∧ 2 * (2 ^ s * F64.rne n s) ≤ 2 * n + 2 ^ s := by
  have h := Nat.div_add_mod n (2 ^ s)
  have r := Nat.mod_lt n (Nat.two_pow_pos s)
  unfold F64.rne
  simp only [Nat.shiftRight_eq_div_pow]
  split
  · rw [Nat.mul_add, Nat.mul_one]; omega
  · omega

theorem rneI_err (x : Int) (j : Nat) : 2 * (x - 2 ^ j * rneI x j) ≤ 2 ^ j ∧ -(2 ^ j) ≤ 2 * (x - 2 ^ j * rneI x j) := by
  obtain ⟨a, b⟩ := rne_err x.natAbs j
  have a' : 2 * (x.natAbs : Int) ≤ 2 * (2 ^ j * (F64.rne x.natAbs j : Int)) + 2 ^ j := by exact_mod_cast a
  have b' : 2 * (2 ^ j * (F64.rne x.natAbs j : Int)) ≤ 2 * (x.natAbs : Int) + 2 ^ j := by exact_mod_cast b
  unfold rneI
  split
  · rw [mul_neg]; generalize 2 ^ j * (F64.rne x.natAbs j : Int) = t at *; omega
  · generalize 2 ^ j * (F64.rne x.natAbs j : Int) = t at *; omega

theorem rneI_exact (y : Int) (s : Nat) : rneI (y * 2 ^ s) s = y := by
  obtain ⟨a, b⟩ := rneI_err (y * 2 ^ s) s
  generalize rneI (y * 2 ^ s) s = r at *
  have p : (0 : Int) < 2 ^ s := by positivity
  have h1 : 2 * (y - r) ≤ 1 := by
    apply le_of_mul_le_mul_left _ p; linarith
  have h2 : -1 ≤ 2 * (y - r) := by
    apply le_of_mul_le_mul_left _ p; linarith
  omega

theorem rne_le {n s c : Nat} (h : n < c * 2 ^ s) : F64.rne n s ≤ c := by
  have : n / 2 ^ s < c := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).2 h
  unfold F64.rne
  simp only [Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem le_rne {n s c : Nat} (h : c * 2 ^ s ≤ n) : c ≤ F64.rne n s := by
  have : c ≤ n / 2 ^ s := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).2 h
  unfold F64.rne
  simp only [Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem rne_scale (n j k : Nat) : F64.rne (n * 2 ^ k) (j + k) = F64.rne n j := by
  have p := Nat.two_pow_pos k
  unfold F64.rne
  simp only [Nat.shiftRight_eq_div_pow, pow_add]
  rw [Nat.mul_div_mul_right _ _ p, Nat.mul_mod_mul_right]
  have e1 : (2 ^ j * 2 ^ k < 2 * (n % 2 ^ j * 2 ^ k)) ↔ (2 ^ j < 2 * (n % 2 ^ j)) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right p
  have e2 : (2 * (n % 2 ^ j * 2 ^ k) = 2 ^ j * 2 ^ k) ↔ (2 * (n % 2 ^ j) = 2 ^ j) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_left_inj p.ne'
  simp only [e1, e2]

/-! ## Fields of a double -/

theorem neg_iff (w : W) : F64.neg w = true ↔ 2 ^ 63 ≤ w.toNat := by
  have := w.isLt
  unfold F64.neg
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  omega

theorem expo_eq (w : W) : F64.expo w = w.toNat / 2 ^ 52 % 2048 := by
  simp only [F64.expo, Nat.shiftRight_eq_div_pow]

theorem signed_toNat (s : Bool) {b : Nat} (h : b < 2 ^ 63) :
    (F64.signed s b).toNat = if s then 2 ^ 63 + b else b := by
  unfold F64.signed
  rw [BitVec.toNat_ofNat]
  split <;> omega

/-- The size of a double whose low 63 bits are `e * 2^52 + q`. -/
theorem mag_bits {w : W} {e q : Nat} (hw : w.toNat % 2 ^ 63 = e * 2 ^ 52 + q) (h1 : e = 0 ∨ 2 ^ 52 ≤ q)
    (h2 : q ≤ 2 ^ 53) (he : e ≤ 2044) : F64.expo w ≠ 2047 ∧ F64.mag w = q * 2 ^ e := by
  have x := expo_eq w
  have f : F64.frac w = w.toNat % 2 ^ 52 := rfl
  refine ⟨by omega, ?_⟩
  unfold F64.mag
  rw [Nat.shiftLeft_eq]
  by_cases a : q < 2 ^ 52
  · have : e = 0 := by omega
    subst this
    rw [ite_eq_left (by omega)]; omega
  · by_cases b : q = 2 ^ 53
    · rw [ite_eq_right (by omega), show F64.expo w - 1 = e + 1 by omega, show F64.frac w = 0 by omega, b]; ring
    · rw [ite_eq_right (by omega), show F64.expo w - 1 = e by omega, show 2 ^ 52 + F64.frac w = q by omega]

theorem signed_val (s : Bool) {d q : Nat} (h1 : d = 0 ∨ 2 ^ 52 ≤ q) (h2 : q ≤ 2 ^ 53) (he : d ≤ 2044) :
    F64.expo (F64.signed s (d * 2 ^ 52 + q)) ≠ 2047 ∧
      F64.val (F64.signed s (d * 2 ^ 52 + q)) = (if s then -(q : Int) else q) * 2 ^ d := by
  have tn := signed_toNat s (b := d * 2 ^ 52 + q) (by omega)
  generalize F64.signed s (d * 2 ^ 52 + q) = w at *
  have ng := neg_iff w
  cases s
  · have tn' : w.toNat = d * 2 ^ 52 + q := tn
    have m := @mag_bits w d q (by omega) h1 h2 he
    refine ⟨m.1, ?_⟩
    unfold F64.val
    rw [ite_eq_right (by rw [ng]; omega), m.2]; simp
  · have tn' : w.toNat = 2 ^ 63 + (d * 2 ^ 52 + q) := tn
    have m := @mag_bits w d q (by omega) h1 h2 he
    refine ⟨m.1, ?_⟩
    unfold F64.val
    rw [ite_eq_left (by rw [ng]; omega), m.2]; simp

theorem round_ne (z : Bool) {v : Int} (t : Nat) (h : v ≠ 0) {s : Nat} (hs : max (v.natAbs.log2 + 1 - 53) t = s) :
    F64.round z v t = F64.signed (decide (v < 0)) (min ((s - t) * 2 ^ 52 + F64.rne v.natAbs s) (2047 * 2 ^ 52)) := by
  subst hs
  unfold F64.round
  rw [ite_eq_right h]

theorem min_bits {d q : Nat} (h2 : q ≤ 2 ^ 53) (he : d ≤ 2044) : min (d * 2 ^ 52 + q) (2047 * 2 ^ 52) = d * 2 ^ 52 + q :=
  Nat.min_eq_left (by omega)

theorem round_spec (z : Bool) (v : Int) {t B : Nat} (h : v.natAbs < 2 ^ (53 + B)) (ht : t ≤ B) (hB : B ≤ t + 2044) :
    ∃ s, t ≤ s ∧ s ≤ B ∧ v.natAbs < 2 ^ (53 + s) ∧ F64.expo (F64.round z v t) ≠ 2047 ∧
      F64.val (F64.round z v t) = rneI v s * 2 ^ (s - t) := by
  by_cases h0 : v = 0
  · subst h0
    have m := signed_val z (d := 0) (q := 0) (.inl rfl) (Nat.zero_le _) (Nat.zero_le _)
    rw [Nat.zero_mul] at m
    have e : F64.round z 0 t = F64.signed z (0 + 0) := by unfold F64.round; rw [ite_eq_left rfl]
    have : rneI 0 t = 0 := by simpa using rneI_exact 0 t
    refine ⟨t, le_refl _, ht, Nat.two_pow_pos _, e ▸ m.1, ?_⟩
    rw [e, m.2, this]; simp
  · have n0 : v.natAbs ≠ 0 := by omega
    have l1 : v.natAbs.log2 < 53 + B := (Nat.log2_lt n0).2 h
    have l2 : v.natAbs < 2 ^ (v.natAbs.log2 + 1) := Nat.lt_log2_self
    have l3 : 2 ^ v.natAbs.log2 ≤ v.natAbs := Nat.log2_self_le n0
    obtain ⟨s, hs⟩ : ∃ s, max (v.natAbs.log2 + 1 - 53) t = s := ⟨_, rfl⟩
    have e0 := round_ne z t h0 hs
    have c : t ≤ s ∧ s ≤ B ∧ v.natAbs.log2 + 1 ≤ 53 + s ∧ (s - t = 0 ∨ 52 + s = v.natAbs.log2) ∧ s - t ≤ 2044 := by
      clear e0 l2 l3 h
      generalize v.natAbs.log2 = L at *
      omega
    obtain ⟨c1, c2, c3, c4, c5⟩ := c
    have up : v.natAbs < 2 ^ (53 + s) := lt_of_lt_of_le l2 (Nat.pow_le_pow_right (by norm_num) c3)
    have q2 : F64.rne v.natAbs s ≤ 2 ^ 53 := rne_le (by rw [← pow_add]; exact up)
    have q1 : s - t = 0 ∨ 2 ^ 52 ≤ F64.rne v.natAbs s :=
      c4.imp_right fun c => le_rne (by rw [← pow_add, c]; exact l3)
    rw [min_bits q2 c5] at e0
    have m := signed_val (decide (v < 0)) q1 q2 c5
    rw [← e0] at m
    refine ⟨s, c1, c2, up, m.1, ?_⟩
    rw [m.2]
    unfold rneI
    simp only [decide_eq_true_eq]

theorem round_exact (z : Bool) {X : Int} {k t : Nat} (hx : X.natAbs < 2 ^ 53) (hk : k ≤ 2044) :
    IsF k (F64.round z (X * 2 ^ (k + t)) t) X := by
  have hv : (X * 2 ^ (k + t)).natAbs < 2 ^ (53 + (k + t)) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, pow_add 2 53]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 hx
  obtain ⟨s, s1, s2, -, f, e⟩ := round_spec z _ hv (by omega : t ≤ k + t) (by omega)
  refine ⟨f, ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le s2
  rw [e, hd, show X * 2 ^ (s + d) = X * 2 ^ d * 2 ^ s by ring, rneI_exact, mul_assoc, ← pow_add,
    show d + (s - t) = k by omega]

theorem notNaN {a : W} (h : F64.expo a ≠ 2047) : F64.isNaN a = false := by simp [F64.isNaN, h]
theorem notInf {a : W} (h : F64.expo a ≠ 2047) : F64.isInf a = false := by simp [F64.isInf, h]

/-- The exact value of a fused operation, in units of 2^-2148. -/
def fmaVal (np nc : Bool) (a b c : W) : Int :=
  (if np then -(F64.val a * F64.val b) else F64.val a * F64.val b) + (if nc then -(F64.val c) else F64.val c) * 2 ^ 1074

theorem fma_finite {np nc a b c} (ha : F64.expo a ≠ 2047) (hb : F64.expo b ≠ 2047) (hc : F64.expo c ≠ 2047) :
    ∃ z, F64.fma np nc a b c = F64.round z (fmaVal np nc a b c) 1074 := by
  refine ⟨((F64.neg a ^^ F64.neg b) ^^ np) && (F64.neg c ^^ nc), ?_⟩
  unfold F64.fma fmaVal
  simp only [notNaN ha, notNaN hb, notNaN hc, notInf ha, notInf hb, notInf hc, Bool.false_eq_true, ite_false,
    Bool.or_self]

/-- A result of at most 53 bits is exact. -/
theorem fma_exact {np nc a b c} (ha : F64.expo a ≠ 2047) (hb : F64.expo b ≠ 2047) (hc : F64.expo c ≠ 2047)
    {k : Nat} {X : Int} (hv : fmaVal np nc a b c = X * 2 ^ (k + 1074)) (hx : X.natAbs < 2 ^ 53) (hk : k ≤ 2040) :
    IsF k (F64.fma np nc a b c) X := by
  obtain ⟨z, e⟩ := fma_finite (np := np) (nc := nc) ha hb hc
  rw [e, hv]
  exact round_exact z hx (by omega)

theorem fma_exact_le {np nc a b c} (ha : F64.expo a ≠ 2047) (hb : F64.expo b ≠ 2047) (hc : F64.expo c ≠ 2047)
    {k : Nat} {X : Int} (hv : fmaVal np nc a b c = X * 2 ^ (k + 1074)) (hx : X.natAbs ≤ 2 ^ 53) (hk : k ≤ 2040) :
    IsF k (F64.fma np nc a b c) X := by
  rcases hx.lt_or_eq with hx | hx
  · exact fma_exact ha hb hc hv hx hk
  · obtain ⟨z, e⟩ := fma_finite (np := np) (nc := nc) ha hb hc
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y * 2 := ⟨X / 2, by omega⟩
    have := round_exact z (X := Y) (k := k + 1) (t := 1074) (by omega) (by omega)
    rw [e, hv, show Y * 2 * 2 ^ (k + 1074) = Y * 2 ^ (k + 1 + 1074) by rw [Nat.add_right_comm, pow_succ _ (k + 1074)]; ring]
    exact ⟨this.1, by rw [this.2, pow_succ]; ring⟩

theorem round_grid (z : Bool) (v : Int) {k u t : Nat} (h1 : 2 ^ (52 + k + t) ≤ v.natAbs)
    (h2 : v.natAbs < 2 ^ (53 + u + k + t)) (hk : k + u ≤ 2040) :
    ∃ R : Int, IsF k (F64.round z v t) R ∧
      2 * (v - R * 2 ^ (k + t)) ≤ 2 ^ (u + k + t) ∧ -(2 ^ (u + k + t)) ≤ 2 * (v - R * 2 ^ (k + t)) := by
  obtain ⟨s, s1, s2, s3, f, e⟩ := round_spec z v (t := t) (B := u + k + t) (by rw [← add_assoc, ← add_assoc]; exact h2)
    (by omega) (by omega)
  have s4 : 52 + k + t < 53 + s := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h1 s3)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k + t ≤ s by omega)
  have e2 : rneI v s * 2 ^ d * 2 ^ (k + t) = 2 ^ s * rneI v s := by
    rw [mul_assoc, ← pow_add, show d + (k + t) = s by omega, mul_comm]
  have le : (2 : Int) ^ s ≤ 2 ^ (u + k + t) := pow_le_pow_right₀ (by norm_num) s2
  obtain ⟨a, b⟩ := rneI_err v s
  refine ⟨rneI v s * 2 ^ d, ⟨f, ?_⟩, ?_, ?_⟩
  · rw [e, mul_assoc, ← pow_add, show d + k = s - t by omega]
  · rw [e2]; linarith
  · rw [e2]; linarith

/-- A result between 2^52 and 2^(53+u) steps of the grid `k` is rounded to that grid, with an error of at most 2^u half steps. -/
theorem fma_round {np nc a b c} (ha : F64.expo a ≠ 2047) (hb : F64.expo b ≠ 2047) (hc : F64.expo c ≠ 2047)
    {k u : Nat} (h1 : 2 ^ (52 + k + 1074) ≤ (fmaVal np nc a b c).natAbs)
    (h2 : (fmaVal np nc a b c).natAbs < 2 ^ (53 + u + k + 1074)) (hk : k + u ≤ 2040) :
    ∃ R : Int, IsF k (F64.fma np nc a b c) R ∧
      2 * (fmaVal np nc a b c - R * 2 ^ (k + 1074)) ≤ 2 ^ (u + k + 1074) ∧
      -(2 ^ (u + k + 1074)) ≤ 2 * (fmaVal np nc a b c - R * 2 ^ (k + 1074)) := by
  obtain ⟨z, e⟩ := fma_finite (np := np) (nc := nc) ha hb hc
  rw [e]
  exact round_grid z _ h1 h2 hk

/-- Within one binade the result is the nearest multiple of the grid, the even one of two. -/
theorem fma_nearest {np nc a b c} (ha : F64.expo a ≠ 2047) (hb : F64.expo b ≠ 2047) (hc : F64.expo c ≠ 2047)
    {k j m : Nat} {S : Int} (e : fmaVal np nc a b c = S * 2 ^ m) (ej : k + 1074 = j + m)
    (h1 : 2 ^ (52 + j) ≤ S.natAbs) (h2 : S.natAbs < 2 ^ (53 + j)) (hk : k ≤ 2040) : IsF k (F64.fma np nc a b c) (rneI S j) := by
  obtain ⟨z, e0⟩ := fma_finite (np := np) (nc := nc) ha hb hc
  have ab : (S * 2 ^ m).natAbs = S.natAbs * 2 ^ m := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  obtain ⟨s, -, s2, s3, f, v⟩ := round_spec z (S * 2 ^ m) (t := 1074) (B := j + m)
    (by rw [ab, ← add_assoc, pow_add 2 (53 + j)]; exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)) (by omega) (by omega)
  have s4 : 52 + j + m < 53 + s := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt
    (by rw [ab, pow_add 2 (52 + j)]; exact Nat.mul_le_mul_right _ h1) s3)
  obtain rfl : s = j + m := by omega
  rw [e0, e]
  refine ⟨f, v.trans ?_⟩
  rw [show j + m - 1074 = k by omega]
  have p : (0 : Int) < 2 ^ m := by positivity
  unfold rneI
  rw [ab, rne_scale]
  simp only [mul_neg_iff, p, p.not_gt, and_true, and_false, false_or]

theorem rne_tie (n j : Nat) (h : 2 * n = 2 * (2 ^ j * F64.rne n j) + 2 ^ j ∨ 2 * (2 ^ j * F64.rne n j) = 2 * n + 2 ^ j) :
    F64.rne n j % 2 = 0 := by
  have d := Nat.div_add_mod n (2 ^ j)
  have r := Nat.mod_lt n (Nat.two_pow_pos j)
  unfold F64.rne at *
  simp only [Nat.shiftRight_eq_div_pow] at *
  split at h <;> rename_i g <;> simp only [g, ↓reduceIte] <;> (try rw [Nat.mul_add, Nat.mul_one] at h) <;> omega

theorem rneI_tie (x : Int) (j : Nat) (h : 2 * (x - 2 ^ j * rneI x j) = 2 ^ j ∨ 2 * (x - 2 ^ j * rneI x j) = -2 ^ j) :
    rneI x j % 2 = 0 := by
  have t := rne_tie x.natAbs j (by
    zify
    unfold rneI at h
    rw [← Int.natCast_natAbs]
    split at h
    · rw [mul_neg] at h; generalize 2 ^ j * (F64.rne x.natAbs j : Int) = u at *; omega
    · generalize 2 ^ j * (F64.rne x.natAbs j : Int) = u at *; omega)
  unfold rneI
  split <;> omega

/-- Rounding to nearest-even by two divisions. -/
theorem rneI_eq {x H P : Int} {j : Nat} (h1 : 0 ≤ x + 2 ^ j - 4 * 2 ^ j * H) (h2 : x + 2 ^ j - 4 * 2 ^ j * H < 4 * 2 ^ j)
    (h3 : 0 ≤ x + 3 * 2 ^ j - 1 - 4 * 2 ^ j * (H + P)) (h4 : x + 3 * 2 ^ j - 1 - 4 * 2 ^ j * (H + P) < 4 * 2 ^ j) :
    rneI x (j + 1) = 2 * H + P := by
  obtain ⟨a, b⟩ := rneI_err x (j + 1)
  have t := rneI_tie x (j + 1)
  rw [pow_succ] at a b t
  have p : (0 : Int) < 2 ^ j := by positivity
  generalize rneI x (j + 1) = R at *
  generalize (2 : Int) ^ j = T at *
  have P0 : 0 ≤ P := by nlinarith
  have P1 : P ≤ 1 := by nlinarith
  have l1 : 2 * H - 1 ≤ R := by nlinarith
  have l2 : R ≤ 2 * H + 2 := by nlinarith
  obtain ⟨d, rfl⟩ : ∃ d, R = 2 * H + d := ⟨R - 2 * H, by ring⟩
  rw [show T * 2 * (2 * H + d) = 4 * (T * H) + 2 * (T * d) by ring] at a b t
  rw [show 4 * T * (H + P) = 4 * (T * H) + 4 * (T * P) by ring] at h3 h4
  rw [mul_assoc] at h1 h2
  generalize T * H = u at *
  have hd : d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have hP : P = 0 ∨ P = 1 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hP with rfl | rfl <;> omega

theorem IsF.mag {k w X} (h : IsF k w X) :
    F64.mag w = X.natAbs * 2 ^ k ∧ (F64.neg w = true → X ≤ 0) ∧ (¬ F64.neg w = true → 0 ≤ X) := by
  have p : (0 : Int) < 2 ^ k := by positivity
  have e := h.2
  have a := congrArg Int.natAbs e
  rw [Int.natAbs_mul, Int.natAbs_pow] at a
  unfold F64.val at e a
  refine ⟨?_, fun c => ?_, fun c => ?_⟩
  · split at a <;> simpa using a
  · rw [ite_eq_left c] at e
    by_contra n
    have := mul_pos (not_le.1 n) p
    omega
  · rw [ite_eq_right c] at e
    by_contra n
    have := mul_neg_of_neg_of_pos (not_le.1 n) p
    omega

/-- The rest after taking off the nearest multiple of 2^-m. -/
theorem reduce_exact {m k j : Nat} {a : W} {X : Int} (ha : IsF k a X) (hj : k + j + m = 1074) (hj' : j ≤ 53) :
    IsF k (F64.reduce m a) (X - 2 ^ j * rneI X j) := by
  obtain ⟨m1, m2, m3⟩ := ha.mag
  obtain ⟨a1, a2⟩ := rneI_err X j
  have le : (2 : Int) ^ j ≤ 2 ^ 53 := pow_le_pow_right₀ (by norm_num) hj'
  have hy : (X - 2 ^ j * rneI X j).natAbs < 2 ^ 53 := by
    generalize X - 2 ^ j * rneI X j = Y at *
    generalize (2 : Int) ^ j = P at *
    omega
  have r := round_exact false (t := 0) hy (show k ≤ 2044 by omega)
  unfold F64.reduce
  simp only [notNaN ha.1, notInf ha.1, Bool.false_eq_true, ite_false]
  rw [m1, show 1074 - m = j + k by omega, rne_scale]
  convert r using 2
  unfold rneI
  by_cases c : F64.neg a = true
  · have := m2 c
    rw [ite_eq_left c]
    by_cases c0 : X < 0
    · rw [ite_eq_left c0]; push_cast; rw [abs_of_neg c0]; ring
    · have z : X = 0 := by omega
      subst z
      have : F64.rne 0 j = 0 := by simp [F64.rne]
      simp [this]
  · have := m3 c
    rw [ite_eq_right c, ite_eq_right (by omega)]; push_cast; rw [abs_of_nonneg this]; ring

theorem norm_unique {a b i j : Nat} (a1 : 2 ^ 52 ≤ a) (a2 : a < 2 ^ 53) (b1 : 2 ^ 52 ≤ b) (b2 : b < 2 ^ 53)
    (h : a * 2 ^ i = b * 2 ^ j) : i = j ∧ a = b := by
  have key : ∀ {a b i j : Nat}, a < 2 ^ 53 → 2 ^ 52 ≤ b → a * 2 ^ i = b * 2 ^ j → ¬ i < j := by
    intro a b i j a2 b1 h lt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    rw [show b * 2 ^ (i + d + 1) = b * 2 * 2 ^ d * 2 ^ i by ring, Nat.mul_left_inj (Nat.two_pow_pos i).ne'] at h
    have := Nat.le_mul_of_pos_right (b * 2) (Nat.two_pow_pos d)
    omega
  have := key a2 b1 h
  have := key b2 a1 h.symm
  have e : i = j := by omega
  subst e
  exact ⟨rfl, (Nat.mul_left_inj (Nat.two_pow_pos i).ne').1 h⟩

theorem bits_of_mag {w : W} {k q : Nat} (h : F64.mag w = q * 2 ^ k) (h1 : 2 ^ 52 ≤ q) (h2 : q ≤ 2 ^ 53) :
    w.toNat % 2 ^ 63 = k * 2 ^ 52 + q := by
  have x := expo_eq w
  have f : F64.frac w = w.toNat % 2 ^ 52 := rfl
  unfold F64.mag at h
  rw [Nat.shiftLeft_eq] at h
  split at h
  · have := Nat.le_mul_of_pos_right q (Nat.two_pow_pos k)
    omega
  · by_cases b : q = 2 ^ 53
    · rw [b, show 2 ^ 53 * 2 ^ k = 2 ^ 52 * 2 ^ (k + 1) by ring] at h
      have := norm_unique (by omega) (by omega) (le_refl _) (by norm_num) h
      omega
    · have := norm_unique (by omega) (by omega) h1 (by omega) h
      omega

/-- In a known binade the bits of a double are a constant plus the integer. -/
theorem bits_pos {k : Nat} {w : W} {X : Int} (hk : k ≤ 2040) (h1 : 2 ^ 52 ≤ X) (h2 : X ≤ 2 ^ 53) :
    IsF k w X ↔ (w.toNat : Int) = k * 2 ^ 52 + X := by
  have ng := neg_iff w
  have lt := w.isLt
  constructor
  · intro h
    obtain ⟨m1, m2, -⟩ := h.mag
    have := bits_of_mag m1 (by omega) (by omega)
    have : ¬ 2 ^ 63 ≤ w.toNat := fun c => by have := m2 (ng.2 c); omega
    omega
  · intro h
    have m := @mag_bits w k X.natAbs (by omega) (by omega) (by omega) (by omega)
    refine ⟨m.1, ?_⟩
    unfold F64.val
    rw [ite_eq_right (by rw [ng]; omega), m.2]; push_cast; rw [abs_of_nonneg (by omega)]

theorem bits_neg {k : Nat} {w : W} {X : Int} (hk : k ≤ 2040) (h1 : -(2 ^ 53) ≤ X) (h2 : X ≤ -(2 ^ 52)) :
    IsF k w X ↔ (w.toNat : Int) = 2 ^ 63 + k * 2 ^ 52 - X := by
  have ng := neg_iff w
  have lt := w.isLt
  constructor
  · intro h
    obtain ⟨m1, -, m3⟩ := h.mag
    have := bits_of_mag m1 (by omega) (by omega)
    have : F64.neg w = true := by
      by_contra c; have := m3 c; omega
    have := ng.1 this
    omega
  · intro h
    have m := @mag_bits w k X.natAbs (by omega) (by omega) (by omega) (by omega)
    refine ⟨m.1, ?_⟩
    unfold F64.val
    rw [ite_eq_left (ng.2 (by omega)), m.2]; push_cast; rw [abs_of_neg (by omega)]; ring

/-- Adding 2^63 turns the sign. -/
theorem IsF.flip {k w X} (h : IsF k w X) : IsF k (w + 0x8000000000000000) (-X) := by
  have lt := w.isLt
  have t : (w + 0x8000000000000000).toNat = (w.toNat + 2 ^ 63) % 2 ^ 64 := by
    have c : (0x8000000000000000 : W).toNat = 9223372036854775808 := by decide
    rw [BitVec.toNat_add, c]; norm_num
  generalize w + 0x8000000000000000 = u at *
  have e : F64.expo u = F64.expo w := by rw [expo_eq, expo_eq, t]; omega
  have f : F64.frac u = F64.frac w := by unfold F64.frac; rw [t]; omega
  have m : F64.mag u = F64.mag w := by unfold F64.mag; rw [e, f]
  have n1 := neg_iff w
  have n2 := neg_iff u
  refine ⟨by rw [e]; exact h.1, ?_⟩
  rw [neg_mul, ← h.2]
  unfold F64.val
  rw [m]
  by_cases c : F64.neg w = true
  · have := n1.1 c
    rw [ite_eq_left c, ite_eq_right (by rw [n2, t]; omega), neg_neg]
  · rw [ite_eq_right c, ite_eq_left (by rw [n2, t]; rw [n1] at c; omega)]

theorem IsF.regrid {k k' w X Y} (h : IsF k w X) (e : X * 2 ^ k = Y * 2 ^ k') : IsF k' w Y := ⟨h.1, h.2.trans e⟩

/-- On a grid from 52 on the double is zero or normal. -/
theorem IsF.normal {k w X} (h : IsF k w X) (hk : 52 ≤ k) : F64.expo w ≠ 2047 ∧ (F64.expo w = 0 → F64.frac w = 0) := by
  refine ⟨h.1, fun e => ?_⟩
  have m := h.mag.1
  unfold F64.mag at m
  rw [ite_eq_left e] at m
  have f : F64.frac w < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have p : 2 ^ 52 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  by_contra n
  have : X.natAbs ≠ 0 := fun z => n (by rw [m, z, Nat.zero_mul])
  have := Nat.le_mul_of_pos_left (2 ^ k) (Nat.pos_of_ne_zero this)
  omega

theorem round_wide (z : Bool) {S : Int} {k u t : Nat} (h : S.natAbs < 2 ^ (53 + u)) (hk : k + u ≤ 2040) :
    ∃ R : Int, IsF k (F64.round z (S * 2 ^ (k + t)) t) R ∧ 2 * (S - R) ≤ 2 ^ u ∧ -(2 ^ u) ≤ 2 * (S - R) ∧ (R = 0 → S = 0) := by
  by_cases h0 : S.natAbs < 2 ^ 53
  · have p : (0 : Int) < 2 ^ u := by positivity
    exact ⟨S, round_exact z h0 (by omega), by omega, by omega, id⟩
  · have l1 : 53 ≤ S.natAbs.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have l2 : S.natAbs.log2 < 53 + u := (Nat.log2_lt (by omega)).2 h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 52 ≤ S.natAbs.log2 by omega)
    have a1 : 2 ^ (52 + d) ≤ S.natAbs := hd ▸ Nat.log2_self_le (by omega)
    have a2 : S.natAbs < 2 ^ (53 + d) := by rw [show 53 + d = S.natAbs.log2 + 1 by omega]; exact Nat.lt_log2_self
    have ab : (S * 2 ^ (k + t)).natAbs = S.natAbs * 2 ^ (k + t) := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    obtain ⟨R, r1, r2, r3⟩ := round_grid z (S * 2 ^ (k + t)) (k := k + d) (u := 0) (t := t)
      (by rw [ab, show 52 + (k + d) + t = 52 + d + (k + t) by omega, pow_add 2 (52 + d)]; exact Nat.mul_le_mul_right _ a1)
      (by rw [ab, show 53 + 0 + (k + d) + t = 53 + d + (k + t) by omega, pow_add 2 (53 + d)]
          exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 a2) (by omega)
    rw [show 0 + (k + d) + t = d + (k + t) by omega, show k + d + t = d + (k + t) by omega, pow_add 2 d] at r2 r3
    have p : (0 : Int) < 2 ^ (k + t) := by positivity
    have b2 : 2 * (S - R * 2 ^ d) ≤ 2 ^ d := le_of_mul_le_mul_right (by linarith) p
    have b3 : -(2 ^ d) ≤ 2 * (S - R * 2 ^ d) := le_of_mul_le_mul_right (by linarith) p
    have le : (2 : Int) ^ d ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨R * 2 ^ d, r1.regrid (by rw [pow_add]; ring), by linarith, by linarith, fun e => ?_⟩
    rw [e] at b2 b3
    have a3 : ((2 ^ (52 + d) : Nat) : Int) = 2 ^ 52 * 2 ^ d := by rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; rfl
    have q : (0 : Int) < 2 ^ d := by positivity
    generalize (2 : Int) ^ d = D at *
    generalize 2 ^ (52 + d) = E at *
    omega

/-- A result below 2^(53+u) steps of a grid on which it is a whole number stays on that grid. -/
theorem fma_wide {np nc a b c} (ha : F64.expo a ≠ 2047) (hb : F64.expo b ≠ 2047) (hc : F64.expo c ≠ 2047)
    {k u : Nat} {S : Int} (hv : fmaVal np nc a b c = S * 2 ^ (k + 1074)) (h : S.natAbs < 2 ^ (53 + u)) (hk : k + u ≤ 2040) :
    ∃ R : Int, IsF k (F64.fma np nc a b c) R ∧ 2 * (S - R) ≤ 2 ^ u ∧ -(2 ^ u) ≤ 2 * (S - R) ∧ (R = 0 → S = 0) := by
  obtain ⟨z, e⟩ := fma_finite (np := np) (nc := nc) ha hb hc
  rw [e, hv]
  exact round_wide z h hk

theorem IsF.plain {k w X} (h : IsF k w X) (hk : 52 ≤ k) : F64.plain w = true := by
  obtain ⟨a, b⟩ := h.normal hk
  unfold F64.plain
  by_cases e : F64.expo w = 0
  · simp [e, b e]
  · simp [a, e]

theorem fmaOk_of {np nc a b c} {ka kb kc : Nat} {A B C : Int} (ha : IsF ka a A) (hb : IsF kb b B) (hc : IsF kc c C)
    (h1 : 52 ≤ ka) (h2 : 52 ≤ kb) (h3 : 52 ≤ kc) {k u : Nat} {S : Int} (hv : fmaVal np nc a b c = S * 2 ^ (k + 1074))
    (h : S.natAbs < 2 ^ (53 + u)) (hk : k + u ≤ 2040) (h4 : 52 ≤ k) : F64.fmaOk np nc a b c = true := by
  obtain ⟨R, r1, -, -, r2⟩ := fma_wide ha.1 hb.1 hc.1 hv h hk
  unfold F64.fmaOk
  rw [ha.plain h1, hb.plain h2, hc.plain h3, r1.plain h4]
  by_cases e : F64.expo (F64.fma np nc a b c) = 0
  · have m := r1.mag.1
    unfold F64.mag at m
    rw [ite_eq_left e, (r1.normal h4).2 e] at m
    have : R = 0 := by
      rcases Nat.mul_eq_zero.1 m.symm with z | z
      · omega
      · exact absurd z (Nat.two_pow_pos _).ne'
    rw [r2 this, zero_mul] at hv
    unfold fmaVal at hv
    rw [hv]; simp only [Bool.and_self, BEq.rfl, Bool.or_true]
  · simp only [Bool.and_self, Bool.true_and, Bool.or_eq_true, bne_iff_ne]; exact .inl e

theorem reduceOk_of {m k j : Nat} {a : W} {X : Int} (ha : IsF k a X) (hj : k + j + m = 1074) (hj' : j ≤ 53) (hk : 52 ≤ k) :
    F64.reduceOk m a = true := by
  unfold F64.reduceOk
  rw [ha.plain hk, (reduce_exact ha hj hj').plain hk]; rfl

end NistP.Arith
