import NistP.Arith.Check
import NistP.Arith.PolySound
/-! # Word operations in terms of the integers the words stand for -/
namespace NistP.Arith
open Isa

/-- The word is congruent to the integer modulo 2^64. -/
def Rep (w : W) (x : Int) : Prop := pow2 64 ∣ (w.toNat : Int) - x

variable {a b c w : W} {x y z : Int}

theorem pow2_64 : pow2 64 = 18446744073709551616 := by decide

theorem rep_iff : Rep w x ↔ ((w.toNat : Int) - x) % 18446744073709551616 = 0 := by
  unfold Rep; rw [pow2_64]; exact Int.dvd_iff_emod_eq_zero

theorem W.lt (w : W) : w.toNat < 18446744073709551616 := w.isLt

theorem Rep.self (w : W) : Rep w w.toNat := by simp [Rep]
theorem Rep.congr (h : Rep w x) (d : pow2 64 ∣ x - y) : Rep w y := by
  have := dvd_add h d
  unfold Rep; rwa [sub_add_sub_cancel] at this
theorem Rep.toNat (h : Rep w x) : w.toNat = (x % pow2 64).toNat := by
  rw [rep_iff] at h; rw [pow2_64]; have := W.lt w; omega
theorem Rep.eq_ofInt (h : Rep w x) : w = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq; rw [h.toNat, BitVec.toNat_ofInt, pow2_64]; rfl
theorem Rep.ofNat (n : Nat) : Rep (BitVec.ofNat 64 n) n := by
  rw [rep_iff, BitVec.toNat_ofNat]; omega
theorem Rep.ofInt (n : Int) : Rep (BitVec.ofInt 64 n) n := by
  rw [rep_iff, BitVec.toNat_ofInt]; omega
theorem Rep.dec (lo : Int) (w : W) : Rep w (dec lo w) := by
  rw [rep_iff]; unfold Arith.dec; omega
theorem dec_range (lo : Int) (w : W) : lo ≤ dec lo w ∧ dec lo w ≤ lo + (pow2 64 - 1) := by
  rw [pow2_64]; unfold Arith.dec; omega
theorem dec_zero (w : W) : dec 0 w = w.toNat := by
  unfold Arith.dec; have := W.lt w; omega
theorem Rep.dec_eq {lo : Int} (h : Rep w x) (h1 : lo ≤ x) (h2 : x ≤ lo + (pow2 64 - 1)) : x = Arith.dec lo w := by
  rw [rep_iff] at h; rw [pow2_64] at h2; unfold Arith.dec; omega

theorem pow2_dvd {j k : Nat} (h : j ≤ k) : pow2 j ∣ pow2 k := by
  rw [pow2_eq, pow2_eq]; exact pow_dvd_pow 2 h

theorem pow2_add (j k : Nat) : pow2 (j + k) = pow2 j * pow2 k := by
  simp only [pow2_eq]; exact pow_add 2 j k

theorem natMod_cast (n k : Nat) : ((n % 2 ^ k : Nat) : Int) = (n : Int) % pow2 k := by
  rw [pow2_eq]; push_cast; rfl

theorem eq_of_dvd_of_range {d u v : Int} (h : d ∣ u - v) (h1 : u - v < d) (h2 : v - u < d) : u = v := by
  obtain ⟨q, hq⟩ := h
  have hd : 0 < d := by omega
  have : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : d * q ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd.le
      omega
    · have : d * 1 ≤ d * q := mul_le_mul_of_nonneg_left (by omega) hd.le
      omega
  subst this; omega

theorem dvd_sub_emod (n d : Int) : d ∣ n - n % d := by
  have := Int.emod_add_mul_ediv n d
  exact ⟨n / d, by omega⟩

theorem Rep.low {k : Nat} (h : Rep w x) (hk : k ≤ 64) (d : pow2 k ∣ y - x) :
    pow2 k ∣ y - (w.toNat : Int) % pow2 k := by
  have h1 : pow2 k ∣ (w.toNat : Int) - x := (pow2_dvd hk).trans h
  have h2 := dvd_add (dvd_sub d h1) (dvd_sub_emod (w.toNat : Int) (pow2 k))
  convert h2 using 1; ring

theorem Rep.viewU {k : Nat} (h : Rep w x) (hk : k ≤ 64) (d : pow2 k ∣ y - x) (h1 : 0 ≤ y) (h2 : y ≤ pow2 k - 1) :
    y = (w.toNat % 2 ^ k : Nat) := by
  rw [natMod_cast]
  have hp := pow2_pos k
  have := Int.emod_nonneg (w.toNat : Int) hp.ne'
  have := Int.emod_lt_of_pos (w.toNat : Int) hp
  exact eq_of_dvd_of_range (h.low hk d) (by omega) (by omega)

theorem sval_eq (w : W) (k : Nat) : W.sval w k =
    if 2 * ((w.toNat : Int) % pow2 k) < pow2 k then (w.toNat : Int) % pow2 k else (w.toNat : Int) % pow2 k - pow2 k := by
  unfold W.sval
  simp only
  rw [← natMod_cast]
  have : pow2 k = ((2 ^ k : Nat) : Int) := rfl
  rw [this]
  split <;> split <;> first | rfl | omega

theorem Rep.viewS {k : Nat} (h : Rep w x) (hk : k ≤ 64) (d : pow2 k ∣ y - x) (h1 : -(pow2 k) ≤ 2 * y) (h2 : 2 * y < pow2 k) :
    y = W.sval w k := by
  have hp := pow2_pos k
  have := Int.emod_nonneg (w.toNat : Int) hp.ne'
  have := Int.emod_lt_of_pos (w.toNat : Int) hp
  have hl := h.low hk d
  rw [sval_eq]
  split
  · exact eq_of_dvd_of_range hl (by omega) (by omega)
  · refine eq_of_dvd_of_range (d := pow2 k) ?_ (by omega) (by omega)
    have := dvd_add hl (dvd_refl (pow2 k))
    convert this using 1; ring
theorem Rep.zero_iff (h : Rep w x) : w = 0 ↔ x % pow2 64 = 0 := by
  rw [rep_iff] at h; rw [pow2_64]; have := W.lt w
  constructor
  · rintro rfl; simp at h; omega
  · intro h0; apply BitVec.eq_of_toNat_eq; simp; omega
theorem Rep.ne_zero (h : Rep w x) (r : (1 ≤ x ∧ x ≤ pow2 64 - 1) ∨ (1 - pow2 64 ≤ x ∧ x ≤ -1)) : w ≠ 0 := by
  intro h0; rw [h.zero_iff] at h0; rw [pow2_64] at *; omega

theorem rep_add (h : Rep a x) (k : Rep b y) : Rep (a + b) (x + y) := by
  rw [rep_iff] at *; rw [BitVec.toNat_add]; omega
theorem rep_sub (h : Rep a x) (k : Rep b y) : Rep (a - b) (x - y) := by
  rw [rep_iff] at *; rw [BitVec.toNat_sub]; have := W.lt b; omega
theorem rep_mul (h : Rep a x) (k : Rep b y) : Rep (a * b) (x * y) := by
  have h1 : pow2 64 ∣ ((a.toNat * b.toNat : Nat) : Int) - x * y := by
    have := dvd_add (Dvd.dvd.mul_right h (b.toNat : Int)) (Dvd.dvd.mul_left k x)
    convert this using 1; push_cast; ring
  have : a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]
  rw [this]; exact (Rep.ofNat _).congr h1
theorem rep_and_one : Rep (c &&& 1) ((c.toNat % 2 ^ 1 : Nat) : Int) := by
  have : (c &&& 1).toNat = c.toNat % 2 ^ 1 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  rw [← this]; exact Rep.self _

theorem Rep.add (h : Rep a x) (k : Rep b y) : Rep (Op.eval .add a b c) (x + y) := rep_add h k
theorem Rep.sub (h : Rep a x) (k : Rep b y) : Rep (Op.eval .sub a b c) (x - y) := rep_sub h k
theorem Rep.mul (h : Rep a x) (k : Rep b y) : Rep (Op.eval .mul a b c) (x * y) := rep_mul h k
theorem Rep.adc (h : Rep a x) (k : Rep b y) : Rep (Op.eval .adc a b c) (x + y + (c.toNat % 2 ^ 1 : Nat)) :=
  rep_add (rep_add h k) rep_and_one
theorem Rep.sbb (h : Rep a x) (k : Rep b y) : Rep (Op.eval .sbb a b c) (x - y - (c.toNat % 2 ^ 1 : Nat)) :=
  rep_sub (rep_sub h k) rep_and_one
theorem Rep.shl (h : Rep a x) (k : b.toNat < 64) : Rep (Op.eval .shl a b c) (pow2 b.toNat * x) := by
  have : Op.eval .shl a b c = BitVec.ofNat 64 (a.toNat * 2 ^ b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [Op.eval, k, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [this]; refine (Rep.ofNat _).congr ?_
  have := Dvd.dvd.mul_left h (pow2 b.toNat)
  convert this using 1; rw [pow2_eq]; push_cast; ring

/-- `X = L + 2^k H` with `L` in `[0, 2^k)`. -/
def IsSplit (X : Int) (k : Nat) (H : Int) : Prop := ∃ L, 0 ≤ L ∧ L ≤ pow2 k - 1 ∧ X = L + pow2 k * H

theorem IsSplit.div {X H : Int} {k : Nat} (h : IsSplit X k H) : X / pow2 k = H := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  rw [Int.add_mul_ediv_left _ _ (pow2_pos k).ne', Int.ediv_eq_zero_of_lt h1 (by omega)]; simp

theorem shr_cast (n k : Nat) : ((n >>> k : Nat) : Int) = (n : Int) / pow2 k := by
  rw [Nat.shiftRight_eq_div_pow, pow2_eq]; push_cast; rfl

theorem sval_64 (a : W) : W.sval a 64 = a.toInt := by
  have := W.lt a
  rw [sval_eq, pow2_64, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> omega

theorem rep_ofBool (p : Bool) : Rep (W.ofBool p) (if p then 1 else 0) := by
  cases p <;> simp [W.ofBool, Rep]

theorem rep_umulh {H : Int} (h : IsSplit ((a.toNat % 2 ^ 64 : Nat) * (b.toNat % 2 ^ 64 : Nat)) 64 H) :
    Rep (Op.eval .umulh a b c) H := by
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  rw [← h.div, ← Nat.cast_mul, ← shr_cast]; exact Rep.ofNat _
theorem rep_smulh {H : Int} (h : IsSplit (W.sval a 64 * W.sval b 64) 64 H) : Rep (Op.eval .smulh a b c) H := by
  rw [← h.div, sval_64, sval_64, pow2_eq]; exact Rep.ofInt _
theorem rep_mul52hi {H : Int} (h : IsSplit ((a.toNat % 2 ^ 52 : Nat) * (b.toNat % 2 ^ 52 : Nat)) 52 H) :
    Rep (Op.eval .mul52hi a b c) H := by
  rw [← h.div, ← Nat.cast_mul, ← shr_cast]; exact Rep.ofNat _
theorem rep_mul52lo {L : Int} (h1 : 0 ≤ L) (h2 : L ≤ pow2 52 - 1)
    (d : pow2 52 ∣ ((a.toNat % 2 ^ 52 : Nat) : Int) * (b.toNat % 2 ^ 52 : Nat) - L) : Rep (Op.eval .mul52lo a b c) L := by
  rw [← Nat.cast_mul] at d
  generalize hn : a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) = n at d
  have : L = ((n % 2 ^ 52 : Nat) : Int) := by
    have e : pow2 52 = 4503599627370496 := by decide
    rw [e] at d h2; omega
  rw [this, ← hn]; exact Rep.ofNat _
theorem rep_mul32u : Rep (Op.eval .mul32u a b c) (((a.toNat % 2 ^ 32 : Nat) : Int) * (b.toNat % 2 ^ 32 : Nat)) := by
  rw [← Nat.cast_mul]; exact Rep.ofNat _
theorem rep_mul32s : Rep (Op.eval .mul32s a b c) (W.sval a 32 * W.sval b 32) := Rep.ofInt _

theorem split_cases {X H : Int} {k : Nat} (h : IsSplit X k H) (h1 : -pow2 k ≤ X) (h2 : X < 2 * pow2 k) :
    (H = -1 ∧ X < 0) ∨ (H = 0 ∧ 0 ≤ X ∧ X < pow2 k) ∨ (H = 1 ∧ pow2 k ≤ X) := by
  obtain ⟨L, l1, l2, e⟩ := h
  have hp := pow2_pos k
  have a1 : -2 < H := by
    by_contra hn
    have : pow2 k * H ≤ pow2 k * (-2) := mul_le_mul_of_nonneg_left (by omega) hp.le
    omega
  have a2 : H < 2 := by
    by_contra hn
    have : pow2 k * 2 ≤ pow2 k * H := mul_le_mul_of_nonneg_left (by omega) hp.le
    omega
  have : H = -1 ∨ H = 0 ∨ H = 1 := by omega
  rcases this with rfl | rfl | rfl <;> omega

theorem rep_ofBool' {p : Prop} [Decidable p] {H : Int} (h1 : p → H = 1) (h0 : ¬p → H = 0) : Rep (W.ofBool (decide p)) H := by
  by_cases h : p
  · rw [h1 h]; simp [h, W.ofBool, Rep]
  · rw [h0 h]; simp [h, W.ofBool, Rep]

theorem rep_carry {k : Nat} {H : Int}
    (h : IsSplit (((a.toNat % 2 ^ k : Nat) : Int) + (b.toNat % 2 ^ k : Nat) + (c.toNat % 2 ^ 1 : Nat)) k H) :
    Rep (Op.eval (.carry k) a b c) H := by
  have e : pow2 k = ((2 ^ k : Nat) : Int) := rfl
  have p : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha := Nat.mod_lt a.toNat p
  have hb := Nat.mod_lt b.toNat p
  have := split_cases h (by omega) (by omega)
  apply rep_ofBool' <;> omega
theorem rep_borrow {k : Nat} {H : Int}
    (h : IsSplit (((a.toNat % 2 ^ k : Nat) : Int) - (b.toNat % 2 ^ k : Nat) - (c.toNat % 2 ^ 1 : Nat)) k (-H)) :
    Rep (Op.eval (.borrow k) a b c) H := by
  have e : pow2 k = ((2 ^ k : Nat) : Int) := rfl
  have p : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha := Nat.mod_lt a.toNat p
  have hb := Nat.mod_lt b.toNat p
  have := split_cases h (by omega) (by omega)
  apply rep_ofBool' <;> omega
theorem rep_ltu {H : Int} (h : IsSplit (((a.toNat % 2 ^ 64 : Nat) : Int) - (b.toNat % 2 ^ 64 : Nat)) 64 (-H)) :
    Rep (Op.eval .ltu a b c) H := by
  have e := pow2_64
  have ha := W.lt a
  have hb := W.lt b
  have := split_cases h (by omega) (by omega)
  apply rep_ofBool' <;> omega
theorem rep_lts {H : Int} (h : IsSplit (W.sval a 64 - W.sval b 64) 64 (-H)) : Rep (Op.eval .lts a b c) H := by
  have e := pow2_64
  rw [sval_64, sval_64] at h
  have a1 := BitVec.toInt_lt (x := a)
  have a2 := BitVec.le_toInt a
  have b1 := BitVec.toInt_lt (x := b)
  have b2 := BitVec.le_toInt b
  have := split_cases h (by omega) (by omega)
  apply rep_ofBool' <;> omega
theorem rep_toInt (w : W) : Rep w w.toInt := by
  have := Rep.ofInt w.toInt
  rwa [BitVec.ofInt_toInt] at this
theorem rep_sar {H : Int} (h : IsSplit (W.sval a 64) (min b.toNat 63) H) : Rep (Op.eval .sar a b c) H := by
  rw [← h.div, sval_64]
  have := rep_toInt (a.sshiftRight (min b.toNat 63))
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at this
  exact this
theorem rep_sext {k : Nat} : Rep (Op.eval (.sext k) a b c) (W.sval a k) := Rep.ofInt _

/-- A slice of a word from a decomposition of an integer it stands for. -/
theorem slice_dvd {lo len : Nat} {L M : Int} (h : Rep w x) (hl : lo + len ≤ 64) (h1 : 0 ≤ L) (h2 : L ≤ pow2 lo - 1)
    (d : pow2 (lo + len) ∣ x - L - pow2 lo * M) :
    pow2 len ∣ (((w.toNat >>> lo) % 2 ^ len : Nat) : Int) - M := by
  have h3 : pow2 (lo + len) ∣ (w.toNat : Int) - x := (pow2_dvd hl).trans h
  obtain ⟨q, hq⟩ := dvd_add h3 d
  rw [pow2_add] at hq
  have hs : IsSplit (w.toNat : Int) lo (M + pow2 len * q) := ⟨L, h1, h2, by linarith⟩
  rw [natMod_cast, shr_cast, hs.div]
  have := dvd_sub_emod (M + pow2 len * q) (pow2 len)
  have h5 := dvd_sub (Dvd.intro q rfl : pow2 len ∣ pow2 len * q) this
  convert h5 using 1; ring
theorem slice_eq {lo len : Nat} {M : Int} (d : pow2 len ∣ (((w.toNat >>> lo) % 2 ^ len : Nat) : Int) - M)
    (h1 : 0 ≤ M) (h2 : M ≤ pow2 len - 1) : M = ((w.toNat >>> lo) % 2 ^ len : Nat) := by
  have e : pow2 len = ((2 ^ len : Nat) : Int) := rfl
  have := Nat.mod_lt (w.toNat >>> lo) (Nat.two_pow_pos len)
  exact (eq_of_dvd_of_range d (by omega) (by omega)).symm
theorem ext_eq_cat (σ : Nat → W) (s : Atom) (lo len : Nat) :
    Op.eval (.ext lo len) (s.eval σ) b c = catEval σ [⟨s, lo, len⟩] := by
  simp [Op.eval, W.ext, catEval, catNat]
theorem shr_eq_cat (σ : Nat → W) (s : Atom) (h : b.toNat < 64) :
    Op.eval .shr (s.eval σ) b c = catEval σ [⟨s, b.toNat, 64 - b.toNat⟩] := by
  generalize hw : s.eval σ = v
  have hlt : v.toNat >>> b.toNat < 2 ^ (64 - b.toNat) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' h.le]; exact v.isLt
  have hle : v.toNat >>> b.toNat ≤ v.toNat := Nat.shiftRight_le _ _
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [Op.eval, h, ↓reduceIte, catEval, catNat, hw, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem disj_aux {k : Nat} (hk : k ≤ 64) (h : ((a.toNat % 2 ^ 64 : Nat) : Int) ≤ pow2 k - 1) (hb : Rep b y) (d : pow2 k ∣ y) :
    a.toNat < 2 ^ k ∧ ∃ q, b.toNat = 2 ^ k * q := by
  have e : pow2 k = ((2 ^ k : Nat) : Int) := rfl
  rw [Nat.mod_eq_of_lt a.isLt] at h
  refine ⟨by omega, ?_⟩
  have h1 : pow2 k ∣ (b.toNat : Int) - y := (pow2_dvd hk).trans hb
  have h2 := dvd_add h1 d
  rw [sub_add_cancel, e] at h2
  exact Int.natCast_dvd_natCast.mp h2

theorem rep_or_disj {k : Nat} (hk : k ≤ 64) (h : ((a.toNat % 2 ^ 64 : Nat) : Int) ≤ pow2 k - 1) (hb : Rep b y) (d : pow2 k ∣ y) :
    Rep (a ||| b) ((a.toNat % 2 ^ 64 : Nat) + y) := by
  obtain ⟨h1, q, hq⟩ := disj_aux hk h hb d
  have : (a ||| b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_or, hq, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h1, Nat.add_comm]
  unfold Rep at *
  rw [this, Nat.mod_eq_of_lt a.isLt]
  convert hb using 1; push_cast; ring
theorem rep_xor_disj {k : Nat} (hk : k ≤ 64) (h : ((a.toNat % 2 ^ 64 : Nat) : Int) ≤ pow2 k - 1) (hb : Rep b y) (d : pow2 k ∣ y) :
    Rep (a ^^^ b) ((a.toNat % 2 ^ 64 : Nat) + y) := by
  obtain ⟨h1, q, hq⟩ := disj_aux hk h hb d
  have : a ^^^ b = a ||| b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_xor, hq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_or]
    by_cases hi : i < k
    · have : (2 ^ k * q).testBit i = false := by simp [Nat.testBit_two_pow_mul]; omega
      simp [this]
    · have : a.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  rw [this]; exact rep_or_disj hk h hb d
theorem ofBool_le (p : Bool) : (W.ofBool p).toNat ≤ 1 := by cases p <;> simp [W.ofBool]
theorem bool_le {o : Op} (h : isBoolOp o = true) : (o.eval a b c).toNat ≤ 1 := by
  cases o <;> simp only [isBoolOp, Bool.false_eq_true] at h <;> exact ofBool_le _
theorem and_le_left : (a &&& b).toNat ≤ a.toNat % 2 ^ 64 := by
  rw [Nat.mod_eq_of_lt a.isLt, BitVec.toNat_and]; exact Nat.and_le_left
theorem and_le_right : (a &&& b).toNat ≤ b.toNat % 2 ^ 64 := by
  rw [Nat.mod_eq_of_lt b.isLt, BitVec.toNat_and]; exact Nat.and_le_right

/-- The fact is true and its value is congruent to the word. -/
def Fact.Is (ρ : Nat → Int) (f : Fact) (w : W) : Prop := f.r.Has (f.p.eval ρ) ∧ Rep w (f.p.eval ρ)

theorem constFact_is {ρ : Nat → Int} (h : Rep w x) : (St.constFact x).Is ρ w := by
  unfold Fact.Is St.constFact
  simp only [Poly.eval_const]
  exact ⟨Rng.has_pt _, h⟩

theorem rep_not (h : Rep w x) : Rep (~~~w) (-1 - x) := by
  rw [rep_iff] at *; rw [BitVec.toNat_not]; have := W.lt w; omega

theorem notFact_is {ρ : Nat → Int} {f : Fact} (h : f.Is ρ w) : (notFact f).Is ρ (~~~w) := by
  unfold Fact.Is notFact
  simp only [Poly.eval_sub, Poly.eval_const]
  exact ⟨Rng.has_sub (Rng.has_pt _) h.1, rep_not h.2⟩

theorem tern_bit (i : Nat) (j : Nat) (hj : j < 64) :
    (Op.eval (.tern i) a b c)[j] = ternB i a[j] b[j] c[j] := by
  have t : ∀ (k : Nat) (m : W), (ternBit i k m)[j] = (i.testBit k && m[j]) := by
    intro k m; unfold ternBit; split <;> simp_all
  simp only [Op.eval, BitVec.getElem_or, t, BitVec.getElem_and, BitVec.getElem_not, ternB]
  cases a[j] <;> cases b[j] <;> cases c[j] <;> simp

theorem mem_bitsOf {ρ : Nat → Int} {f : Fact} (h : f.Is ρ w) (j : Nat) (hj : j < 64) : w[j] ∈ bitsOf f := by
  unfold bitsOf
  have all : w[j] ∈ [false, true] := by cases w[j] <;> simp
  split
  · rename_i v hv
    have hr : Rep w v := by have := h.2; rwa [Poly.eval_isConst hv] at this
    split
    · rename_i h0
      have : w = 0 := hr.zero_iff.mpr h0
      subst this; simp
    · split
      · rename_i h1
        have : w = BitVec.allOnes 64 := by
          apply BitVec.eq_of_toNat_eq; rw [hr.toNat, h1, pow2_64]; rfl
        subst this; simp only [BitVec.getElem_allOnes, List.mem_singleton]
      · exact all
  · exact all

theorem ternIs_bit {ρ : Nat → Int} {f g h : Fact} (hf : f.Is ρ a) (hg : g.Is ρ b) (hh : h.Is ρ c) {i : Nat}
    {t : Bool → Bool → Bool → Bool} (H : ternIs i f g h t = true) (j : Nat) (hj : j < 64) :
    (Op.eval (.tern i) a b c)[j] = t a[j] b[j] c[j] := by
  rw [tern_bit i j hj]
  simp only [ternIs, List.all_eq_true, beq_iff_eq] at H
  exact H _ (mem_bitsOf hf j hj) _ (mem_bitsOf hg j hj) _ (mem_bitsOf hh j hj)

def binOp (kind : Nat) (a b : W) : W := if kind = 0 then a ^^^ b else if kind = 1 then a &&& b else a ||| b

theorem lowConst_sound {ρ : Nat → Int} {f g r : Fact} {kind : Nat} (hf : f.Is ρ a) (hg : g.Is ρ b)
    (H : lowConst kind f g = some r) : r.Is ρ (binOp kind a b) := by
  simp only [lowConst, Option.bind_eq_some_iff] at H
  obtain ⟨v, hv, H⟩ := H
  have hr : Rep b v := by have := hg.2; rwa [Poly.eval_isConst hv] at this
  rw [← hr.toNat] at H
  have lb := W.lt b
  have canon : ∀ {k : Int}, f.r.within 0 k = true → k < pow2 64 → f.p.eval ρ = a.toNat ∧ (a.toNat : Int) ≤ k := by
    intro k h hk
    have r := Rng.within_has h hf.1
    have := hf.2.toNat
    rw [Int.emod_eq_of_lt r.1 (by omega)] at this
    omega
  split at H
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨e, le⟩ := canon hc.2 (by rw [pow2_64]; omega)
    generalize (b.toNat + 1).log2 = n at hc
    have hb : b.toNat = 2 ^ n - 1 := by omega
    have lt : a.toNat < 2 ^ n := by omega
    have hand : a.toNat &&& b.toNat = a.toNat := by rw [hb, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt]
    cases H
    split
    · rename_i k0
      refine ⟨by simpa using Rng.has_sub (Rng.has_pt _) hf.1, ?_⟩
      have hx : a.toNat ^^^ b.toNat = b.toNat - a.toNat := by
        rw [hb]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.sub_sub, Nat.add_comm, Nat.testBit_two_pow_sub_succ lt]
        by_cases hi : i < n
        · simp [hi]
        · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (i := n) (j := i) (by omega) (by omega)))]
      simp only [binOp, k0, ↓reduceIte, Poly.eval_sub, Poly.eval_const, e, Rep, BitVec.toNat_xor, hx]
      rw [Int.ofNat_sub (by omega)]; simp
    · rename_i k0
      have k1 : kind = 1 := by omega
      have : binOp kind a b = a := by
        apply BitVec.eq_of_toNat_eq; simp only [binOp, k1]; exact hand
      rw [this]; exact hf
  · split at H
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases H
      generalize tzAux 64 b.toNat = t at hc
      have p : pow2 t ≤ pow2 64 := Int.le_of_dvd (pow2_pos _) (pow2_dvd hc.1.1.2)
      obtain ⟨e, le⟩ := canon hc.2 (by omega)
      have m : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt a.isLt
      have d : pow2 t ∣ (b.toNat : Int) := Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero hc.1.2)
      refine ⟨by simpa using Rng.has_add hf.1 (Rng.has_pt _), ?_⟩
      simp only [Poly.eval_add, Poly.eval_const, e]
      have o := rep_or_disj (a := a) hc.1.1.2 (by rw [m]; exact le) (Rep.self b) d
      have x := rep_xor_disj (a := a) hc.1.1.2 (by rw [m]; exact le) (Rep.self b) d
      rw [m] at o x
      unfold binOp
      split
      · exact x
      · rw [ite_eq_right hc.1.1.1]; exact o
    · cases H

theorem binConst_sound {ρ : Nat → Int} {f g r : Fact} {kind : Nat} (hf : f.Is ρ a) (hg : g.Is ρ b)
    (H : binConst kind f g = some r) : r.Is ρ (binOp kind a b) := by
  unfold binConst at H
  cases h1 : lowConst kind f g with
  | some t => rw [h1] at H; cases H; exact lowConst_sound hf hg h1
  | none =>
    rw [h1] at H
    have := lowConst_sound hg hf H
    simpa only [binOp, BitVec.xor_comm b, BitVec.and_comm b, BitVec.or_comm b] using this

theorem ternPair_sound {ρ : Nat → Int} {f g h r : Fact} (hf : f.Is ρ a) (hg : g.Is ρ b) (hh : h.Is ρ c) {i : Nat}
    (H : ternPair i f g h = some r) : r.Is ρ (Op.eval (.tern i) a b c) := by
  have key : ∀ {t : Bool → Bool → Bool → Bool} (v : W), ternIs i f g h t = true →
      (∀ j (hj : j < 64), v[j] = t a[j] b[j] c[j]) → Op.eval (.tern i) a b c = v := by
    intro t v ht hv
    ext j hj
    rw [ternIs_bit hf hg hh ht j hj, hv j hj]
  unfold ternPair at H
  split_ifs at H with h0 h1 h2 h3 h4 h5 h6 h7 h8
  · rw [key (a ^^^ b) h0 (by simp)]; simpa [binOp] using binConst_sound hf hg H
  · rw [key (a ^^^ c) h1 (by simp)]; simpa [binOp] using binConst_sound hf hh H
  · rw [key (b ^^^ c) h2 (by simp)]; simpa [binOp] using binConst_sound hg hh H
  · rw [key (a &&& b) h3 (by simp)]; simpa [binOp] using binConst_sound hf hg H
  · rw [key (a &&& c) h4 (by simp)]; simpa [binOp] using binConst_sound hf hh H
  · rw [key (b &&& c) h5 (by simp)]; simpa [binOp] using binConst_sound hg hh H
  · rw [key (a ||| b) h6 (by simp)]; simpa [binOp] using binConst_sound hf hg H
  · rw [key (a ||| c) h7 (by simp)]; simpa [binOp] using binConst_sound hf hh H
  · rw [key (b ||| c) h8 (by simp)]; simpa [binOp] using binConst_sound hg hh H

theorem ternBase_sound {ρ : Nat → Int} {f g h r : Fact} (hf : f.Is ρ a) (hg : g.Is ρ b) (hh : h.Is ρ c) {i : Nat}
    (H : ternBase i f g h = some r) : r.Is ρ (Op.eval (.tern i) a b c) := by
  have key : ∀ {t : Bool → Bool → Bool → Bool} (v : W), ternIs i f g h t = true →
      (∀ j (hj : j < 64), v[j] = t a[j] b[j] c[j]) → Op.eval (.tern i) a b c = v := by
    intro t v ht hv
    ext j hj
    rw [ternIs_bit hf hg hh ht j hj, hv j hj]
  unfold ternBase at H
  split_ifs at H with h1 h2 h3 h4 h5 h6 h7 h8
  rotate_right
  · exact ternPair_sound hf hg hh H
  all_goals cases H
  · rw [key 0 h1 (by simp)]; exact constFact_is (by simp [Rep])
  · rw [key (BitVec.allOnes 64) h2 (fun j hj => BitVec.getElem_allOnes j hj)]
    exact constFact_is (by rw [rep_iff]; decide)
  · rw [key a h3 (fun _ _ => rfl)]; exact hf
  · rw [key b h4 (fun _ _ => rfl)]; exact hg
  · rw [key c h5 (fun _ _ => rfl)]; exact hh
  · rw [key (~~~a) h6 (by simp)]; exact notFact_is hf
  · rw [key (~~~b) h7 (by simp)]; exact notFact_is hg
  · rw [key (~~~c) h8 (by simp)]; exact notFact_is hh

theorem and_eq_tern : a &&& b = Op.eval (.tern 0xC0) a b 0 := by
  ext j hj; rw [tern_bit _ j hj, BitVec.getElem_and]; cases a[j] <;> cases b[j] <;> simp [ternB] <;> decide
theorem or_eq_tern : a ||| b = Op.eval (.tern 0xFC) a b 0 := by
  ext j hj; rw [tern_bit _ j hj, BitVec.getElem_or]; cases a[j] <;> cases b[j] <;> simp [ternB] <;> decide
theorem xor_eq_tern : a ^^^ b = Op.eval (.tern 0x3C) a b 0 := by
  ext j hj; rw [tern_bit _ j hj, BitVec.getElem_xor]; cases a[j] <;> cases b[j] <;> simp [ternB] <;> decide

/-- The part of `opBase` for operands that are not all constant. -/
def opBase' (o : Op) (a b c : Fact) : Option Fact :=
  match o with
  | .and => ternBase 0xC0 a b (St.constFact 0)
  | .or => ternBase 0xFC a b (St.constFact 0)
  | .xor => ternBase 0x3C a b (St.constFact 0)
  | .tern i => ternBase i a b c
  | .mux => a.p.isConst.map fun v => if v % pow2 64 = 0 then c else b
  | .shl => b.p.isConst.bind fun v =>
      if 0 ≤ v && v < 64 then some ⟨a.p.scale (pow2 v.toNat), a.r.scale (pow2 v.toNat)⟩ else none
  | _ => none

theorem opBase'_sound {ρ : Nat → Int} {o : Op} {f g h r : Fact} (hf : f.Is ρ a) (hg : g.Is ρ b) (hh : h.Is ρ c)
    (H : opBase' o f g h = some r) : r.Is ρ (o.eval a b c) := by
  have z : (St.constFact 0).Is ρ (0 : W) := constFact_is (by simp [Rep])
  unfold opBase' at H
  split at H
  · show r.Is ρ (a &&& b)
    rw [and_eq_tern]; exact ternBase_sound hf hg z H
  · show r.Is ρ (a ||| b)
    rw [or_eq_tern]; exact ternBase_sound hf hg z H
  · show r.Is ρ (a ^^^ b)
    rw [xor_eq_tern]; exact ternBase_sound hf hg z H
  · exact ternBase_sound hf hg hh H
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp H
    have hr : Rep a v := by have := hf.2; rwa [Poly.eval_isConst hv] at this
    show Fact.Is ρ _ (if a = 0 then c else b)
    by_cases h0 : a = 0
    · simp only [h0, hr.zero_iff.mp h0, ↓reduceIte]; exact hh
    · have h1 : ¬ v % pow2 64 = 0 := fun e => h0 (hr.zero_iff.mpr e)
      simp only [h0, h1, ↓reduceIte]; exact hg
  · obtain ⟨v, hv, H⟩ := Option.bind_eq_some_iff.mp H
    have hr : Rep b v := by have := hg.2; rwa [Poly.eval_isConst hv] at this
    split at H
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      cases H
      have e : b.toNat = v.toNat := by rw [hr.toNat, pow2_64]; omega
      refine ⟨?_, ?_⟩
      · simp only [Poly.eval_scale]; exact Rng.has_scale _ hf.1
      · simp only [Poly.eval_scale]; rw [← e]; exact Rep.shl hf.2 (by omega)
    · cases H
  · cases H

theorem opBase_sound {ρ : Nat → Int} {o : Op} {f g h r : Fact} (hf : f.Is ρ a) (hg : g.Is ρ b) (hh : h.Is ρ c)
    (H : opBase o f g h = some r) : r.Is ρ (o.eval a b c) := by
  unfold opBase at H
  split at H
  · rename_i x y z hx hy hz
    cases H
    have e1 : a = BitVec.ofInt 64 x := by have := hf.2; rw [Poly.eval_isConst hx] at this; exact this.eq_ofInt
    have e2 : b = BitVec.ofInt 64 y := by have := hg.2; rw [Poly.eval_isConst hy] at this; exact this.eq_ofInt
    have e3 : c = BitVec.ofInt 64 z := by have := hh.2; rw [Poly.eval_isConst hz] at this; exact this.eq_ofInt
    rw [← e1, ← e2, ← e3]
    exact constFact_is (Rep.self _)
  · exact opBase'_sound hf hg hh H

theorem hullFor_some {k : Nat → Option Rng} : ∀ (n t : Nat) {r : Rng}, hullFor k n t = some r →
    ∀ u, t ≤ u → u < t + n → ∃ r', k u = some r' ∧ ∀ v, r'.Has v → r.Has v
  | 0, t, r, _, u, h1, h2 => by omega
  | n + 1, t, r, H, u, h1, h2 => by
    unfold hullFor at H
    split at H
    · rename_i p q hp hq
      cases H
      by_cases e : u = t
      · subst e; exact ⟨p, hp, fun v hv => Rng.has_join_left hv⟩
      · obtain ⟨r', h3, h4⟩ := hullFor_some n (t + 1) hq u (by omega) (by omega)
        exact ⟨r', h3, fun v hv => Rng.has_join_right (h4 v hv)⟩
    · cases H

theorem enum_aux {ρ : Nat → Int} {t : Trie Rng} (ht : AtomsOk ρ t) {k : Nat → List (Nat × Int) → Option Rng} :
    ∀ (atoms : List Nat) (idx : Nat) (asg : List (Nat × Int)), AsgOk ρ asg → ∀ {r : Rng},
    enum t k atoms idx asg = some r →
      ∃ idx asg r', AsgOk ρ asg ∧ k idx asg = some r' ∧ ∀ v, r'.Has v → r.Has v
  | [], idx, asg, ha, r, H => ⟨idx, asg, r, ha, H, fun _ h => h⟩
  | a :: l, idx, asg, ha, r, H => by
    unfold enum at H
    obtain ⟨g, hg, H⟩ := Option.bind_eq_some_iff.mp H
    have hr := ht a g hg
    unfold Rng.Has at hr
    simp only at H
    split at H
    · obtain ⟨r', h1, h2⟩ := hullFor_some _ 0 H (ρ a - g.lo).toNat (by omega) (by omega)
      have ha' : AsgOk ρ ((a, g.lo + ((ρ a - g.lo).toNat : Int)) :: asg) := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · show ρ a = _; omega
        · exact ha e he
      obtain ⟨i, s, r'', h3, h4, h5⟩ := enum_aux ht l _ _ ha' h1
      exact ⟨i, s, r'', h3, h4, fun v hv => h2 v (h5 v hv)⟩
    · cases H

theorem enum_sound {ρ : Nat → Int} {t : Trie Rng} (ht : AtomsOk ρ t) {k : Nat → List (Nat × Int) → Option Rng} {v : Int}
    (hk : ∀ idx asg r, AsgOk ρ asg → k idx asg = some r → r.Has v)
    (atoms : List Nat) (idx : Nat) (asg : List (Nat × Int)) (ha : AsgOk ρ asg) {r : Rng}
    (H : enum t k atoms idx asg = some r) : r.Has v := by
  obtain ⟨i, s, r', h1, h2, h3⟩ := enum_aux ht atoms idx asg ha H
  exact h3 v (hk i s r' h1 h2)

/-- The same, keeping a case that occurs. -/
theorem enum_case {ρ : Nat → Int} {t : Trie Rng} (ht : AtomsOk ρ t) {k : Nat → List (Nat × Int) → Option Rng}
    (atoms : List Nat) (idx : Nat) (asg : List (Nat × Int)) (ha : AsgOk ρ asg) {r : Rng}
    (H : enum t k atoms idx asg = some r) : ∃ idx asg r, AsgOk ρ asg ∧ k idx asg = some r := by
  obtain ⟨i, s, r', h1, h2, _⟩ := enum_aux ht atoms idx asg ha H
  exact ⟨i, s, r', h1, h2⟩

theorem exprPoly_sound {ρ : Nat → Int} (h0 : ρ 0 = 1) {m : Int} {get : Nat → Option Poly} {env : List Int}
    (hg : ∀ i p, get i = some p → m ∣ env.getD i 0 - p.eval ρ) {e : Expr} {p : Poly}
    (H : exprPoly m get e = some p) : m ∣ e.eval env - p.eval ρ := by
  induction e generalizing p with
  | var i => exact hg i p H
  | const c => cases H; simp [Expr.eval]
  | add a b iha ihb =>
    obtain ⟨p1, h1, H⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨p2, h2, rfl⟩ := Option.map_eq_some_iff.mp H
    have := dvd_add (iha h1) (ihb h2)
    convert this using 1; simp only [Expr.eval, Poly.eval_add]; ring
  | sub a b iha ihb =>
    obtain ⟨p1, h1, H⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨p2, h2, rfl⟩ := Option.map_eq_some_iff.mp H
    have := dvd_sub (iha h1) (ihb h2)
    convert this using 1; simp only [Expr.eval, Poly.eval_sub]; ring
  | neg a iha =>
    obtain ⟨p1, h1, rfl⟩ := Option.map_eq_some_iff.mp H
    have := (iha h1).neg_right
    convert this using 1; simp only [Expr.eval, Poly.eval_scale]; ring
  | smul c a iha =>
    obtain ⟨p1, h1, rfl⟩ := Option.map_eq_some_iff.mp H
    have := dvd_sub ((iha h1).mul_left c) (Poly.eval_reduce (ρ := ρ) m (p1.scale c))
    convert this using 1; simp only [Expr.eval, Poly.eval_scale, Int.cast_id]; ring
  | mul a b iha ihb =>
    obtain ⟨p1, h1, H⟩ := Option.bind_eq_some_iff.mp H
    obtain ⟨p2, h2, rfl⟩ := Option.map_eq_some_iff.mp H
    have := dvd_sub (dvd_add ((iha h1).mul_right (b.eval env)) ((ihb h2).mul_left (p1.eval ρ)))
      (Poly.eval_reduce (ρ := ρ) m (p1.mul p2))
    convert this using 1; simp only [Expr.eval, Poly.eval_mul h0]; ring
  | sq a iha =>
    obtain ⟨p1, h1, rfl⟩ := Option.map_eq_some_iff.mp H
    have := dvd_sub (dvd_add ((iha h1).mul_right (a.eval env)) ((iha h1).mul_left (p1.eval ρ)))
      (Poly.eval_reduce (ρ := ρ) m (p1.mul p1))
    convert this using 1; simp only [Expr.eval, Poly.eval_mul h0]; ring

theorem linesPoly_sound {ρ : Nat → Int} (h0 : ρ 0 = 1) {m : Int} (ls : List Expr) {env : List Int} {ps qs : List Poly}
    (hl : env.length = ps.length) (hg : ∀ i p, ps[i]? = some p → m ∣ env.getD i 0 - p.eval ρ)
    (H : linesPoly m ls ps = some qs) :
    ∀ i q, qs[i]? = some q → m ∣ (Slp.runLines env ls).getD i 0 - q.eval ρ := by
  induction ls generalizing env ps with
  | nil => cases H; exact hg
  | cons e r ih =>
    obtain ⟨p, hp, H⟩ := Option.bind_eq_some_iff.mp H
    refine ih (env := env ++ [e.eval env]) (by simp [hl]) ?_ H
    intro i q hq
    by_cases hi : i < ps.length
    · rw [List.getElem?_append_left hi] at hq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact hg i q hq
    · have hlen := (List.getElem?_eq_some_iff.mp hq).1
      simp only [List.length_append, List.length_singleton] at hlen
      have : i = ps.length := by omega
      subst this
      simp only [List.getElem?_concat_length, Option.some.injEq] at hq
      subst hq
      rw [← hl, List.getD_eq_getElem?_getD, List.getElem?_concat_length]
      exact exprPoly_sound h0 hg hp

end NistP.Arith
