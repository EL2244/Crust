import NistP.Scalar.CombPattern
import NistP.Scalar.CombTermThm
import NistP.Scalar.CombThm

/-!
# Combs with separate doublings: which additions can be exceptional, and for which scalars

Any number of tables, any teeth and spacing, any order and bracketing.  For a signed comb each addition
is exceptional for the scalars that have one of a few sign patterns at the bit positions of its operands.
-/
namespace NistP
open Sched

/-! ## One sum over a set of bit positions -/

theorem mem_patterns {n a S F y : ℕ} {b : ℤ} (hn : 0 < n) (ha : 0 < a) :
    y ∈ patterns n a S F b ↔ ∃ P, P &&& S = P ∧ (n : ℤ) ∣ a * P - b ∧ y = P ^^^ F := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hd0 : (((b % n).toNat : ℕ) : ℤ) = b % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hdn := Int.emod_lt_of_pos b hn'
  have h1 : (n : ℤ) ∣ b - b % n := Int.dvd_self_sub_emod
  simp only [patterns, List.mem_filterMap, List.mem_map, List.mem_range, Option.ite_none_right_eq_some,
    Option.some.injEq]
  generalize (b % n).toNat = d at *
  rw [← hd0] at h1 hdn
  constructor
  · rintro ⟨_, ⟨i, -, rfl⟩, ⟨h2, h3⟩, rfl⟩
    refine ⟨_, h3, ?_, rfl⟩
    have : ((a * ((d + i * n) / a) : ℕ) : ℤ) = (d + i * n : ℕ) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)]
    push_cast at this ⊢
    rw [this, show (d : ℤ) + i * n - b = i * n - (b - d) by ring]
    exact dvd_sub (Dvd.intro_left _ rfl) h1
  · rintro ⟨P, h2, h3, rfl⟩
    obtain ⟨q, hq⟩ : (n : ℤ) ∣ (a * P : ℕ) - d := by
      have := dvd_add h3 h1
      push_cast
      rwa [show (a : ℤ) * P - b + (b - d) = a * P - d by ring] at this
    have hq0 : 0 ≤ q := by
      by_contra hq0
      have : (n : ℤ) * q ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn'.le
      omega
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
    have hi : d + i * n = a * P := by
      have : ((d + i * n : ℕ) : ℤ) = d + n * i := by push_cast; ring
      omega
    have hP : a * P ≤ a * S := Nat.mul_le_mul_left a (h2 ▸ Nat.and_le_right)
    refine ⟨_, ⟨i, ?_, hi⟩, by simp [h2, ha], by simp [ha]⟩
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hn]; omega

theorem dvd_iff_mem_patterns {n a S F : ℕ} (b : ℤ) (hn : 0 < n) (ha : 0 < a) (hF : F &&& S = F) (x : ℕ) :
    (n : ℤ) ∣ a * ((x ^^^ F) &&& S : ℕ) - b ↔ x &&& S ∈ patterns n a S F b := by
  rw [mem_patterns hn ha, Nat.and_xor_distrib_right, hF]
  constructor
  · refine fun h => ⟨_, ?_, h, by simp⟩
    rw [Nat.and_xor_distrib_right, hF, Nat.and_assoc, Nat.and_self]
  · rintro ⟨P, -, h, e⟩
    rwa [e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- STATUS: The sum over the bit positions `S`, with the signs of `x` but reversed at the places `F` among them,
is a multiple of `n` exactly if the signs of `x` at `S` are one of the listed patterns. -/
theorem dvd_sval_iff {n S F : ℕ} (hn : 0 < n) (hF : F &&& S = F) (x : ℕ) :
    (n : ℤ) ∣ sval (x ^^^ F) S ↔ x &&& S ∈ signPatterns n S F :=
  dvd_iff_mem_patterns S hn two_pos hF x

theorem sval_sub {A B : ℕ} (h : A &&& B = 0) (x : ℕ) : sval x A - sval x B = sval (x ^^^ B) (A + B) := by
  rw [sval_add h, sval_xor_self, sub_eq_add_neg, sval, sval, sval, Nat.and_xor_distrib_right,
    Nat.and_comm B, h, Nat.xor_zero]

theorem right_and_add {A B : ℕ} (h : A &&& B = 0) : B &&& (A + B) = B := by
  rw [and_add _ _ _ h, Nat.and_comm, h, Nat.and_self, zero_add]

/-- STATUS: The criterion for one addition with free signs.  For disjoint sets of bit positions `A` and `B` with
union `S`, the two sums are equal modulo `n` for some signs, and likewise opposite for some signs, exactly
if `(m n + S) / 2` is a number whose ones lie inside `S`, for some `m` with `|m| n ≤ S`. -/
theorem exists_signs_iff {n A B : ℕ} (h : A &&& B = 0) :
    ((∃ x, (n : ℤ) ∣ sval x A - sval x B) ↔ ∃ x, (n : ℤ) ∣ sval x A + sval x B) ∧
    ((∃ x, (n : ℤ) ∣ sval x A + sval x B) ↔ ∃ (m : ℤ) (P : ℕ), |m| * n ≤ (A + B : ℕ) ∧
      2 * P = m * n + (A + B : ℕ) ∧ P &&& (A + B) = P) := by
  simp only [sval_sub h, ← sval_add h]
  refine ⟨⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨x ^^^ B, by simpa using hx⟩⟩, ?_, ?_⟩
  · rintro ⟨x, m, hm⟩
    refine ⟨m, x &&& (A + B), ?_, by rw [mul_comm m, ← hm, sval]; ring,
      by rw [Nat.and_assoc, Nat.and_self]⟩
    have := abs_sval_le x (A + B)
    rwa [hm, abs_mul, Nat.abs_cast, mul_comm] at this
  · rintro ⟨m, P, -, h1, h2⟩
    exact ⟨P, m, by rw [sval, h2, h1]; ring⟩

/-- STATUS: Size and valuation together.  For odd `n`, a sum over a non-empty set `S` of bit positions from `j` on
is not a multiple of `n` if `S < 2 ^ j n`. -/
theorem nzMod_sval_of_lt {n S j : ℕ} (hn : n % 2 = 1) (x : ℕ) (h0 : S ≠ 0) (hj : 2 ^ j ∣ S)
    (h : S < 2 ^ j * n) : NzMod n (sval x S) := by
  obtain ⟨M, rfl⟩ := hj
  rw [sval_pow_mul]
  exact (nzMod_sval _ (by rintro rfl; simp at h0) (Nat.lt_of_mul_lt_mul_left h)).two_pow_mul hn j

theorem signBits_lt {L K : ℕ} (hK : K < 2 ^ L) : signBits L K < 2 ^ L := by
  rw [signBits, Nat.shiftRight_eq_div_pow]; omega

/-- STATUS: Among the odd `K < 2 ^ L` whose signs at the bit positions `S` are `P`, the least is `leastScalar`,
and there is none if that is `none`. -/
theorem leastScalar_spec {L S P : ℕ} (hL : 1 ≤ L) (hS : S < 2 ^ L) (hP : P &&& S = P) :
    (∀ K, leastScalar L S P = some K → K % 2 = 1 ∧ K < 2 ^ L ∧ signBits L K &&& S = P) ∧
    ∀ K, K % 2 = 1 → K < 2 ^ L → signBits L K &&& S = P →
      ∃ K₀, leastScalar L S P = some K₀ ∧ K₀ ≤ K := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hp : 0 < 2 ^ L := by positivity
  simp only [leastScalar, Nat.add_sub_cancel, Bool.and_eq_true, Bool.not_eq_true',
    Option.ite_none_left_eq_some, Option.some.injEq, not_and, Bool.not_eq_false]
  have sub := and_eq_left_iff.1 hP
  constructor
  · rintro K ⟨h, rfl⟩
    have := Nat.mod_lt P hp
    have hK : 2 * (P % 2 ^ L) + 1 < 2 ^ (L + 1) := by rw [pow_succ]; omega
    refine ⟨by omega, hK, ?_⟩
    rw [signBits_eq_or (by omega) hK, Nat.shiftRight_eq_div_pow,
      show (2 * (P % 2 ^ L) + 1) / 2 ^ 1 = P % 2 ^ L by omega, Nat.add_sub_cancel]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    have hi' := sub i
    rcases lt_trichotomy i L with hi | rfl | hi
    · simp only [hi, hi.ne', decide_true, decide_false, Bool.true_and, Bool.or_false]
      revert hi'; cases P.testBit i <;> simp
    · revert hi' h; cases P.testBit i <;> cases S.testBit i <;> simp
    · have hS' : S.testBit i = false :=
        Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right two_pos hi))
      revert hi'; cases P.testBit i <;> simp [hS']
  · rintro K h1 h2 rfl
    rw [signBits_eq_or (by omega) h2, Nat.add_sub_cancel]
    refine ⟨_, ⟨fun h => by simp [Nat.testBit_and, Nat.testBit_or, h], rfl⟩, ?_⟩
    have h3 : K >>> 1 < 2 ^ L := by rw [Nat.shiftRight_eq_div_pow, pow_succ] at *; omega
    have : ((K >>> 1 ||| 2 ^ L) &&& S) % 2 ^ L ≤ K >>> 1 := by
      rw [Nat.and_mod_two_pow, Nat.or_mod_two_pow, Nat.mod_self, Nat.or_zero, Nat.mod_eq_of_lt h3]
      exact Nat.and_le_left
    rw [Nat.shiftRight_eq_div_pow] at *
    omega

/-! ## The last addition, for any number of bit positions -/

/-- STATUS: The last addition for any number `t` of bit positions.  For odd `K < 2 ^ t` and `c` the sum over a set
`M` of places without the top one, `K - c` and `c` are equal modulo `n` exactly if `K` is an odd multiple
of `n` below `2 ^ t` with the bits one above the places of `M` inverted.  (They are opposite if `n` divides
their sum `K`; whether they are finite is a question apart.) -/
theorem last_addition_any {n t K M : ℕ} (hK : K % 2 = 1) (hlt : K < 2 ^ t) (hM : 2 * M < 2 ^ t) :
    (n : ℤ) ∣ (K - sval (signBits t K) M) - sval (signBits t K) M ↔
      ∃ m, m % 2 = 1 ∧ m * n < 2 ^ t ∧ K = m * n ^^^ 2 * M := by
  rw [sub_sub, ← two_mul, sub_two_sval hK hlt hM, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨m, hm⟩
    have h1 := xor_two_mul_odd hK M
    have h2 := Nat.xor_lt_two_pow hlt hM
    rw [hm] at h1 h2
    exact ⟨m, Nat.odd_iff.1 (Nat.odd_mul.1 (Nat.odd_iff.2 h1)).2, by rwa [mul_comm],
      by rw [mul_comm m, ← hm]; simp⟩
  · rintro ⟨m, -, -, rfl⟩
    simp

/-- STATUS: Whatever the number of bit positions, at most one `K < n` is an odd multiple of `n` with the bits of
a given mask inverted. -/
theorem last_addition_unique {n m m' X : ℕ} (hm : m % 2 = 1) (hm' : m' % 2 = 1)
    (h : m * n ^^^ X < n) (h' : m' * n ^^^ X < n) : m = m' := by
  have h0 : n ≠ 0 := by rintro rfl; simp at h
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self one_lt_two n
  generalize Nat.log 2 n = b at h1 h2
  have e : ∀ {y}, y ^^^ X < n → y / 2 ^ (b + 1) = X / 2 ^ (b + 1) := fun {y} hy => by
    have : (y ^^^ X) / 2 ^ (b + 1) = 0 := Nat.div_eq_of_lt (by omega)
    rwa [Nat.xor_div_two_pow, Nat.xor_eq_zero_iff] at this
  have e1 := (e h).trans (e h').symm
  have a1 := Nat.div_add_mod (m * n) (2 ^ (b + 1))
  have a2 := Nat.div_add_mod (m' * n) (2 ^ (b + 1))
  have b1 := Nat.mod_lt (m * n) (show 2 ^ (b + 1) > 0 by positivity)
  have b2 := Nat.mod_lt (m' * n) (show 2 ^ (b + 1) > 0 by positivity)
  rw [e1] at a1
  rw [pow_succ 2 b] at *
  by_contra hne
  rcases (show m + 2 ≤ m' ∨ m' + 2 ≤ m by omega) with h3 | h3 <;>
  · have := Nat.mul_le_mul_right n h3
    rw [add_mul] at this
    omega

/-- STATUS: If the last operand's mask `M` is at most `n`, then for any number of bit positions an odd `K < n`
makes the operands of the last addition equal exactly if it is `n` with the bits one above `M` inverted. -/
theorem last_addition_of_le {n t K M : ℕ} (hK : K % 2 = 1) (hn : K < n) (hlt : K < 2 ^ t)
    (hM : 2 * M < 2 ^ t) (hle : M ≤ n) :
    (n : ℤ) ∣ (K - sval (signBits t K) M) - sval (signBits t K) M ↔ K = n ^^^ 2 * M := by
  have h1 := sub_two_sval hK hlt hM
  have h2 := abs_le.1 (abs_sval_le (signBits t K) M)
  rw [sub_sub, ← two_mul, h1, natCast_dvd_iff_of_odd (xor_two_mul_odd hK M) (by omega)]
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

/-- STATUS: Inverting the bits of a non-zero mask makes a number smaller exactly if the number has a one
at the highest place of the mask. -/
theorem xor_lt_iff_testBit_log {n X : ℕ} (hX : X ≠ 0) : n ^^^ X < n ↔ n.testBit (Nat.log 2 X) = true := by
  have h1 : X.testBit (Nat.log 2 X) = true := by
    rw [← Nat.log2_eq_log_two]; exact Nat.testBit_log2 hX
  have h2 : ∀ j, Nat.log 2 X < j → X.testBit j = false := fun j hj => Nat.testBit_lt_two_pow
    ((Nat.lt_pow_succ_log_self one_lt_two X).trans_le (Nat.pow_le_pow_right two_pos hj))
  cases h : n.testBit (Nat.log 2 X)
  · simp only [Bool.false_eq_true, iff_false, not_lt]
    exact (Nat.lt_of_testBit (Nat.log 2 X) h (by simp [h, h1]) fun j hj => by simp [h2 j hj]).le
  · simp only [iff_true]
    exact Nat.lt_of_testBit (Nat.log 2 X) (by simp [h, h1]) h fun j hj => by simp [h2 j hj]

/-! ## Additions before the last -/

theorem carry_succ (a b v : ℕ) : (carries a b).testBit (v + 1) =
    (a.testBit v && b.testBit v || (carries a b).testBit v && (a.testBit v || b.testBit v)) := by
  have hp : 0 < 2 ^ v := by positivity
  have h1 := Nat.mod_lt a hp
  have h2 := Nat.mod_lt b hp
  rw [testBit_carries, testBit_carries, Nat.mod_pow_succ, Nat.mod_pow_succ, pow_succ]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rw [Bool.eq_iff_iff]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ v) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ v) with hb | hb <;> simp [ha, hb] <;> omega

/-- `Q` has no one directly above a one of `Z` exactly if, at the ones of `Z`, neighbouring bits of `Q + Z`
differ where the next place is not in `Z` and agree where it is. -/
theorem and_two_mul_eq_zero_iff (Q Z : ℕ) :
    Q &&& 2 * Z = 0 ↔ ((Q + Z) ^^^ (Q + Z) >>> 1 ^^^ Z >>> 1) &&& Z = Z := by
  have sum : ∀ v, (Q + Z).testBit v = (Q.testBit v ^^ (Z.testBit v ^^ (carries Q Z).testBit v)) :=
    fun v => by
      simp only [carries, Nat.testBit_xor]
      cases (Q + Z).testBit v <;> cases Q.testBit v <;> cases Z.testBit v <;> rfl
  have c0 : (carries Q Z).testBit 0 = false := by rw [testBit_carries]; simp [Nat.mod_one]
  have l : Q &&& 2 * Z = 0 ↔ ∀ v, Z.testBit v = true → Q.testBit (v + 1) = false := by
    rw [and_eq_zero_iff]
    refine ⟨fun h v hv => ?_, fun h v h1 h2 => ?_⟩
    · by_contra hq
      exact h (v + 1) (by simpa using hq) (by simpa [Nat.testBit_succ] using hv)
    · rcases v with _ | v
      · simp at h2
      · simp [h v (by simpa [Nat.testBit_succ] using h2)] at h1
  rw [l, Nat.and_comm, and_eq_left_iff]
  simp only [Nat.testBit_xor, Nat.testBit_shiftRight, add_comm 1, sum, carry_succ]
  constructor <;> intro h
  · have inv : ∀ v, (carries Q Z).testBit v = true → Q.testBit v = false := fun v => by
      induction v with
      | zero => simp [c0]
      | succ v ih =>
        have := h v
        rw [carry_succ]
        revert this ih
        cases Q.testBit v <;> cases Z.testBit v <;> cases (carries Q Z).testBit v <;> simp
    intro v hv
    have := inv v
    rw [hv, h v hv]
    revert this
    cases Q.testBit v <;> cases Z.testBit (v + 1) <;> cases (carries Q Z).testBit v <;> simp
  · have inv : ∀ v, ((carries Q Z).testBit v = true → Q.testBit v = false) := fun v => by
      induction v with
      | zero => simp [c0]
      | succ v ih =>
        have := h v
        rw [carry_succ]
        revert this ih
        cases Q.testBit v <;> cases Z.testBit v <;> cases (carries Q Z).testBit v <;>
          cases Q.testBit (v + 1) <;> cases Z.testBit (v + 1) <;> simp
    intro v hv
    have := inv v
    have h2 := h v hv
    rw [hv] at h2
    revert this h2
    cases Q.testBit v <;> cases Z.testBit (v + 1) <;> cases (carries Q Z).testBit v <;>
      cases Q.testBit (v + 1) <;> simp

/-- The test on the bits of `y = n + 2 ^ L` for the missing places `Z`: place 0 is not missing, and at each
missing place `z` the bits `z` and `z + 1` of `y` differ, unless `z + 1` is missing too, where they agree. -/
def Skippable (y Z : ℕ) : Prop := Z % 2 = 0 ∧ (y ^^^ y >>> 1 ^^^ Z >>> 1) &&& Z = Z

instance (y Z : ℕ) : Decidable (Skippable y Z) := by unfold Skippable; infer_instance

/-- STATUS: An addition before the last, without spare places.  Let `n` be odd, `n < 2 ^ L < 2 n`, and let
the operands be sums over disjoint sets of places `A ≠ 0` and `B` that leave out the places `Z` among the
`L`.  They are equal or opposite modulo `n` for some signs exactly if `Z` passes the test on the bits of
`n + 2 ^ L`; and then they are opposite for the scalar `n - Z`, which is odd and positive. -/
theorem earlier_addition {n L A B Z : ℕ} (hn : n % 2 = 1) (h1 : n < 2 ^ L) (h2 : 2 ^ L < 2 * n)
    (hAB : A &&& B = 0) (hZ : (A + B) &&& Z = 0) (hL : A + B + Z + 1 = 2 ^ L) (hA : A ≠ 0) :
    ((∃ x, (n : ℤ) ∣ sval x A - sval x B ∨ (n : ℤ) ∣ sval x A + sval x B) ↔ Skippable (n + 2 ^ L) Z) ∧
    (Skippable (n + 2 ^ L) Z → Z < n ∧ (n - Z) % 2 = 1 ∧
      sval (signBits L (n - Z)) A + sval (signBits L (n - Z)) B = n) := by
  have h2L : 2 ^ L % 2 = 0 := by
    rcases L with _ | L
    · omega
    · rw [pow_succ]; omega
  have hS0 : A + B ≠ 0 := by omega
  simp only [sval_sub hAB, ← sval_add hAB]
  generalize A + B = S at *
  have full : ∀ P, P < 2 ^ L → P = (P &&& S) + (P &&& Z) := fun P hP => by
    rw [← and_add _ _ _ hZ, show S + Z = 2 ^ L - 1 by omega, Nat.and_two_pow_sub_one_of_lt_two_pow hP]
  have key : ∀ P, n + S = 2 * P → (P &&& Z = 0 ↔ Skippable (n + 2 ^ L) Z) := fun P hP => by
    rw [Skippable, show n + 2 ^ L = 2 * P + 1 + Z by omega, ← and_two_mul_eq_zero_iff]
    have : (2 * P + 1) &&& 2 * Z = 2 * (P &&& Z) := by
      have := and_pow_mul (2 * P + 1) Z 1
      rwa [pow_one, Nat.shiftRight_eq_div_pow, show (2 * P + 1) / 2 ^ 1 = P by omega] at this
    rw [this]; omega
  have wit : Skippable (n + 2 ^ L) Z → Z < n ∧ (n - Z) % 2 = 1 ∧ sval (signBits L (n - Z)) S = n := by
    intro hs
    have := hs.1
    obtain ⟨P, hP⟩ : ∃ P, n + S = 2 * P := ⟨(n + S) / 2, by omega⟩
    have h3 := full P (by omega)
    rw [(key P hP).2 hs] at h3
    have h4 : P &&& S ≤ S := Nat.and_le_right
    refine ⟨by omega, by omega, ?_⟩
    rw [show signBits L (n - Z) = P by rw [signBits, Nat.shiftRight_eq_div_pow]; omega, sval]
    omega
  refine ⟨⟨fun ⟨x, hx⟩ => ?_, fun hs => ⟨_, .inr (wit hs).2.2.symm.dvd⟩⟩, wit⟩
  obtain ⟨x, m, hm⟩ : ∃ x, (n : ℤ) ∣ sval x S := hx.elim (⟨_, ·⟩) (⟨_, ·⟩)
  have h3 := abs_le.1 (abs_sval_le x S)
  have h4 := sval_ne_zero x hS0
  have h5 : m = 1 ∨ m = -1 := by
    have : m ≠ 0 := by rintro rfl; simp [hm] at h4
    have : m < 2 := by by_contra; nlinarith [h3.2, show (0 : ℤ) ≤ n by positivity, show (S : ℤ) < 2 * n by omega]
    have : -2 < m := by by_contra; nlinarith [h3.1, show (0 : ℤ) ≤ n by positivity, show (S : ℤ) < 2 * n by omega]
    omega
  obtain ⟨y, hy⟩ : ∃ y, sval y S = n := by
    rcases h5 with rfl | rfl
    · exact ⟨x, by omega⟩
    · exact ⟨x ^^^ S, by rw [sval_xor_self]; omega⟩
  exact (key (y &&& S) (by rw [sval] at hy; omega)).1 (by rw [Nat.and_assoc, hZ, Nat.and_zero])

namespace Comb
variable {n L : ℕ} {c : Comb}

theorem offset_eq_zero (h : c.plain = true) : c.offset = 0 := by
  induction c with
  | entry => simp_all [plain, offset]
  | dbl a ih => exact ih h
  | add a b iha ihb => simp_all [plain, offset]
  | _ => cases h

theorem forall_rels_plain (hp : c.plain = true) (Q : Rel → Prop) : (∀ r ∈ c.rels, Q r) ↔
    (∀ M ∈ c.entries, Q ⟨M, 0, 0, 0⟩) ∧ ∀ p ∈ c.adds, Q ⟨p.1, -1, p.2, 0⟩ ∧ Q ⟨p.1, 1, p.2, 0⟩ := by
  induction c with
  | entry => simp_all [plain, rels, entries, adds]
  | dbl a ih => exact ih hp
  | add a b iha ihb =>
    simp only [plain, Bool.and_eq_true] at hp
    simp only [rels, entries, adds, List.forall_mem_append, iha hp.1, ihb hp.2, List.forall_mem_cons,
      rel, offset_eq_zero hp.1, offset_eq_zero hp.2, mul_zero, add_zero, List.not_mem_nil,
      false_imp_iff, implies_true]
    tauto
  | _ => cases hp

theorem adds_apart (h : c.wf = true) (hp : c.plain = true) :
    (∀ M ∈ c.entries, M ≤ c.places) ∧ ∀ p ∈ c.adds, p.1 &&& p.2 = 0 ∧ p.1 + p.2 ≤ c.places := by
  obtain ⟨h1, h2⟩ := (forall_rels_plain hp _).1 (rels_apart h)
  exact ⟨fun M hM => (h1 M hM).2, fun p hp => ⟨(h2 p hp).1.1.1, (h2 p hp).1.2⟩⟩

/-- STATUS: A signed comb of any shape with separate doublings, for odd `n`: no entry is at infinity and
no addition is exceptional exactly if the signs `x` agree with none of the listed patterns on its set of
places. -/
theorem ok_iff_traps (hn : n % 2 = 1) (h : c.wf = true) (hp : c.plain = true) (x : ℕ) :
    c.Ok n true x ↔ ∀ p ∈ c.traps n, x &&& p.1 ≠ p.2 := by
  have h0 : 0 < n := by omega
  rw [ok_iff hn h, forall_rels_plain hp, traps, List.forall_mem_append]
  simp only [List.mem_flatMap, List.mem_map, forall_exists_index, and_imp, Rel.val, placeSum, if_true,
    NzMod, zero_mul, add_zero, one_mul, neg_mul, ← sub_eq_add_neg]
  refine and_congr ⟨fun h _ M hM P hP e => ?_, fun h M hM hd => ?_⟩
    ⟨fun hq _ p hp' P hP e => ?_, fun hq p hp' => ?_⟩
  · subst e
    exact fun e => h M hM (by simpa using (dvd_sval_iff h0 (Nat.zero_and M) x).2 (e ▸ hP))
  · exact h _ M hM _ ((dvd_sval_iff h0 (Nat.zero_and M) x).1 (by simpa using hd)) rfl rfl
  · subst e
    have hd := ((adds_apart h hp).2 p hp').1
    intro e
    have := hq p hp'
    rw [sval_sub hd, ← sval_add hd] at this
    rcases List.mem_append.1 hP with hP | hP
    · exact this.1 ((dvd_sval_iff h0 (right_and_add hd) x).2 (e ▸ hP))
    · exact this.2 (by simpa using (dvd_sval_iff h0 (Nat.zero_and _) x).2 (e ▸ hP))
  · have hd := ((adds_apart h hp).2 p hp').1
    rw [sval_sub hd, ← sval_add hd]
    exact ⟨fun hv => hq _ p hp' _
        (List.mem_append_left _ ((dvd_sval_iff h0 (right_and_add hd) x).1 hv)) rfl rfl,
      fun hv => hq _ p hp' _ (List.mem_append_right _
        ((dvd_sval_iff h0 (Nat.zero_and _) x).1 (by simpa using hv))) rfl rfl⟩

theorem traps_part (hn : 0 < n) (h : c.wf = true) (hp : c.plain = true) :
    ∀ p ∈ c.traps n, p.1 ≤ c.places ∧ p.2 &&& p.1 = p.2 := by
  have part : ∀ {S F y}, F &&& S = F → y ∈ signPatterns n S F → y &&& S = y := fun hF hy => by
    obtain ⟨P, h1, -, rfl⟩ := (mem_patterns hn two_pos).1 hy
    rw [Nat.and_xor_distrib_right, h1, hF]
  simp only [traps, List.mem_append, List.mem_flatMap, List.mem_map]
  rintro _ (⟨M, hM, P, hP, rfl⟩ | ⟨p, hp', P, hP, rfl⟩)
  · exact ⟨(adds_apart h hp).1 M hM, part (Nat.zero_and _) hP⟩
  · obtain ⟨hd, hle⟩ := (adds_apart h hp).2 p hp'
    exact ⟨hle, hP.elim (part (right_and_add hd)) (part (Nat.zero_and _))⟩

/-- STATUS: A signed comb of any shape with separate doublings on `L` places, for odd `n ≤ 2 ^ L`: the
listed witnesses are odd scalars below `n` that meet an exception, and every odd scalar below `n` that
meets one is at least as large as some witness.  So the comb is free of exceptions exactly if the list is
empty. -/
theorem witnesses_spec (hn : n % 2 = 1) (hL : 1 ≤ L) (hnL : n ≤ 2 ^ L) (h : c.wf = true)
    (hp : c.plain = true) (hc : c.places < 2 ^ L) :
    (∀ K ∈ c.witnesses n L, K % 2 = 1 ∧ K < n ∧ ¬ c.Ok n true (signBits L K)) ∧
    (∀ K, K % 2 = 1 → K < n → ¬ c.Ok n true (signBits L K) → ∃ K₀ ∈ c.witnesses n L, K₀ ≤ K) ∧
    (c.witnesses n L = [] ↔ ∀ K, K % 2 = 1 → K < n → c.Ok n true (signBits L K)) := by
  have tp := traps_part (n := n) (by omega) h hp
  have h1 : ∀ K ∈ c.witnesses n L, K % 2 = 1 ∧ K < n ∧ ¬ c.Ok n true (signBits L K) := by
    simp only [witnesses, List.mem_filter, List.mem_filterMap, decide_eq_true_eq, ok_iff_traps hn h hp]
    rintro K ⟨⟨p, hp', e⟩, hK⟩
    obtain ⟨a1, -, a3⟩ := (leastScalar_spec hL ((tp p hp').1.trans_lt hc) (tp p hp').2).1 K e
    exact ⟨a1, hK, fun hq => hq p hp' a3⟩
  have h2 : ∀ K, K % 2 = 1 → K < n → ¬ c.Ok n true (signBits L K) →
      ∃ K₀ ∈ c.witnesses n L, K₀ ≤ K := by
    simp only [witnesses, List.mem_filter, List.mem_filterMap, decide_eq_true_eq, ok_iff_traps hn h hp]
    intro K a1 a2 a3
    push Not at a3
    obtain ⟨p, hp', e⟩ := a3
    obtain ⟨K₀, a4, a5⟩ :=
      (leastScalar_spec hL ((tp p hp').1.trans_lt hc) (tp p hp').2).2 K a1 (by omega) e
    exact ⟨K₀, ⟨⟨p, hp', a4⟩, by omega⟩, a5⟩
  refine ⟨h1, h2, fun e K a1 a2 => by_contra fun a3 => ?_, fun hq => ?_⟩
  · simpa [e] using h2 K a1 a2 a3
  · exact List.eq_nil_iff_forall_not_mem.2 fun K hK => (h1 K hK).2.2 (hq K (h1 K hK).1 (h1 K hK).2.1)

/-- STATUS: If, moreover, every pattern that an odd scalar below `n` meets is on all places, the witnesses
are exactly the odd scalars below `n` that meet an exception. -/
theorem ok_iff_of_onlyFull (hn : n % 2 = 1) (hL : 1 ≤ L) (hnL : n ≤ 2 ^ L) (h : c.wf = true)
    (hp : c.plain = true) (hc : c.places < 2 ^ L) (hf : c.onlyFull n L = true) {K : ℕ} (hK : K % 2 = 1)
    (hlt : K < n) : c.Ok n true (signBits L K) ↔ K ∉ c.witnesses n L := by
  refine ⟨fun ho hm => ((witnesses_spec hn hL hnL h hp hc).1 K hm).2.2 ho, fun hm => ?_⟩
  rw [ok_iff_traps hn h hp]
  intro p hp' e
  obtain ⟨t1, t2⟩ := traps_part (n := n) (by omega) h hp p hp'
  obtain ⟨s1, s2⟩ := leastScalar_spec hL (t1.trans_lt hc) t2
  obtain ⟨K₀, a1, a2⟩ := s2 K hK (by omega) e
  have := List.all_eq_true.1 hf p hp'
  simp only [a1, Option.all_some, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨b1, b2, b3⟩ := s1 K₀ a1
  have full : p.1 = 2 ^ L - 1 := by omega
  rw [full, Nat.and_two_pow_sub_one_of_lt_two_pow (signBits_lt (by omega))] at e b3
  obtain rfl : K₀ = K := by
    have := b3.trans e.symm
    simp only [signBits, Nat.shiftRight_eq_div_pow] at this
    omega
  exact hm (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨p, hp', a1⟩, by simpa using hlt⟩)

/-- STATUS: For a recoding whose signs `x` are all numbers below a bound `B ≤ 2 ^ L`, such as
`x = (k + 2 ^ L - 1) / 2` modulo `n` with `B = n`.  Every listed pattern, read as signs, meets an exception;
and if the patterns below `B` are all on all places, they are the only `x < B` that do. -/
theorem ok_below_iff (hn : n % 2 = 1) (h : c.wf = true) (hp : c.plain = true) :
    (∀ p ∈ c.traps n, ¬ c.Ok n true p.2) ∧
    ∀ B ≤ 2 ^ L, (∀ p ∈ c.traps n, p.2 < B → p.1 + 1 = 2 ^ L) →
      ∀ x < B, (c.Ok n true x ↔ x ∉ (c.traps n).map (·.2)) := by
  have h1 : ∀ p ∈ c.traps n, ¬ c.Ok n true p.2 := fun p hp' ho =>
    (ok_iff_traps hn h hp _).1 ho p hp' (traps_part (by omega) h hp p hp').2
  refine ⟨h1, fun B hB hf x hx => ⟨fun ho hm => ?_, fun hm => (ok_iff_traps hn h hp _).2 fun p hp' e => ?_⟩⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hm
    exact h1 p hp' ho
  · have : x &&& p.1 ≤ x := Nat.and_le_left
    rw [show p.1 = 2 ^ L - 1 by have := hf p hp' (by omega); omega,
      Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)] at e
    exact hm (List.mem_map.2 ⟨p, hp', e.symm⟩)

end Comb
end NistP
