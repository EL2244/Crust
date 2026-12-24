import Faest.Proof.BitsLin
import Faest.Proof.GFField
import Faest.Proof.GFIrred
import Selection.Proof.Sdith.Eval
/-! Sums, bits and inverses. -/
namespace Selection.Sdith
open Faest Faest.Enum
variable {n m : Nat} {P : Params}

theorem total_succ {R : Type} [Zero R] [Add R] (n : Nat) (f : Nat → R) : total (n + 1) f = total n f + f n := rfl

theorem total_congr {R : Type} [Zero R] [Add R] {f g : Nat → R} (h : ∀ j < n, f j = g j) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, total_succ, ih fun j hj => h j (by omega), h n (by omega)]

theorem total_add (n : Nat) (f g : Nat → GF m) : total n (fun j => f j + g j) = total n f + total n g := by
  induction n with
  | zero => exact (GF.add_zero _).symm
  | succ n ih => simp only [total_succ, ih]; grind

theorem total_mul (n : Nat) (c : GF m) (f : Nat → GF m) : total n (fun j => c * f j) = c * total n f := by
  induction n with
  | zero => exact (GF.mul_zero _).symm
  | succ n ih => simp only [total_succ, ih]; grind

theorem total_zero {f : Nat → GF m} (h : ∀ j < n, f j = 0) : total n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, ih fun j hj => h j (by omega), h n (by omega), GF.add_zero]

theorem total_single {f : Nat → GF m} {k : Nat} (hk : k < n) (h : ∀ j < n, j ≠ k → f j = 0) : total n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases e : k = n
    · rw [total_zero fun j hj => h j (by omega) (by omega), GF.zero_add, e]
    · rw [ih (by omega) fun j hj => h j (by omega), h n (by omega) (Ne.symm e), GF.add_zero]

/-- An additive map commutes with sums. -/
theorem map_total {k : Nat} (φ : GF m → GF k) (h0 : φ 0 = 0) (h : ∀ a b, φ (a + b) = φ a + φ b) (n : Nat)
    (f : Nat → GF m) : φ (total n f) = total n fun j => φ (f j) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [total_succ, total_succ, h, ih]

/-- Sums that agree, of terms that agree but for one place, agree there too. -/
theorem total_cancel {f g : Nat → GF m} {k : Nat} (hk : k < n) (h : ∀ j < n, j ≠ k → f j = g j)
    (e : total n f = total n g) : f k = g k := by
  have := total_single (f := fun j => f j + g j) hk fun j hj hne => by rw [h j hj hne, GF.add_self]
  rw [total_add, e, GF.add_self] at this
  exact GF.add_eq_zero_iff.1 this.symm

theorem word_ext {a b : Word n} (h : ∀ j < n, a.bit j = b.bit j) : a = b := GF.ext (bv_ext h)

@[simp] theorem bit_add (a b : Word n) (j : Nat) : (a + b).bit j = (a.bit j ^^ b.bit j) := by simp [Word.bit]
@[simp] theorem bit_zero (j : Nat) : (0 : Word n).bit j = false := by simp [Word.bit]
theorem bit_part (a : Word n) (s len j : Nat) : (a.part s len).bit j = (decide (j < len) && a.bit (s + j)) := by
  simp [Word.bit, Word.part]
theorem part_add (a b : Word n) (s len : Nat) : (a + b).part s len = a.part s len + b.part s len :=
  word_ext fun j hj => by simp [bit_part, hj]
theorem part_zero (s len : Nat) : (0 : Word n).part s len = 0 := word_ext fun j hj => by simp [bit_part]

theorem bit_total (n : Nat) (f : Nat → Word m) (j : Nat) : (total n f).bit j = parity n fun k => (f k).bit j := by
  induction n with
  | zero => exact bit_zero j
  | succ n ih => rw [total_succ, bit_add, ih, parity_succ]

theorem times_eq (b : Bool) (c : K) : times b c = .ofBool b * c := (GF.ofBool_mul b c).symm
theorem ofBool_bit_add (a b : Word n) (j : Nat) :
    (GF.ofBool ((a + b).bit j) : K) = .ofBool (a.bit j) + .ofBool (b.bit j) := by rw [bit_add, GF.ofBool_xor]
theorem ofBool_bit_total (k : Nat) (f : Nat → Word n) (j : Nat) :
    (GF.ofBool ((total k f).bit j) : K) = total k fun t => .ofBool ((f t).bit j) :=
  map_total (fun a => .ofBool (Word.bit a j)) (by simp [GF.ofBool]) (fun a b => ofBool_bit_add a b j) k f
theorem ofBool_parity (k : Nat) (g : Nat → Bool) : (GF.ofBool (parity k g) : K) = total k fun t => .ofBool (g t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [parity_succ, GF.ofBool_xor, ih, total_succ]

theorem bit_xi_sum (g : Nat → Bool) {t : Nat} (ht : t < 128) :
    Word.bit (total 128 fun j => xi j * .ofBool (g j)) t = g t := by
  rw [bit_total, parity_single ht]
  · rw [GF.mul_comm, GF.ofBool_mul]; cases g t <;> simp [xi, Word.bit, ht]
  · intro j _ hj
    rw [GF.mul_comm, GF.ofBool_mul]; cases g j <;> simp [xi, Word.bit, hj]

/-! Fermat's theorem -/

def prod (l : List (GF n)) : GF n := l.foldr (· * ·) 1

theorem prod_perm {l l' : List (GF n)} (h : l.Perm l') : prod l = prod l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (a * ·) ih
  | swap a b l => simp only [prod, List.foldr_cons]; grind
  | trans _ _ h h' => exact h.trans h'

theorem prod_map (a : GF n) (l : List (GF n)) : prod (l.map (a * ·)) = a ^ l.length * prod l := by
  induction l with
  | nil => exact (GF.mul_one _).symm
  | cons b l ih =>
    show a * b * prod (l.map (a * ·)) = a ^ (l.length + 1) * (b * prod l)
    rw [ih, GF.pow_succ]; generalize a ^ l.length = c; grind

theorem prod_ne_zero [h : GF.IsField n] {l : List (GF n)} (hl : ∀ b ∈ l, b ≠ 0) : prod l ≠ 0 := by
  induction l with
  | nil => exact (GF.zero_ne_one_of_pos h.pos).symm
  | cons b l ih => exact GF.mul_ne_zero (hl b (by simp)) (ih fun c hc => hl c (by simp [hc]))

theorem fermat [GF.IsField n] {a : GF n} (ha : a ≠ 0) : a ^ (2 ^ n - 1) = 1 := by
  let l := (elems : List (GF n)).filter (· ≠ 0)
  have hm {b} : b ∈ l ↔ b ≠ 0 := by simp [l, complete]
  have hn : l.Nodup := nodup.filter _
  have hlen : l.length = 2 ^ n - 1 := by
    have := (perm_elems (l := 0 :: l) (List.nodup_cons.2 ⟨by simp [hm], hn⟩) fun b => by
      by_cases e : b = 0 <;> simp [hm, e]).length_eq
    have hc : (elems : List (GF n)).length = 2 ^ n := card_gf n
    simp only [List.length_cons] at this; omega
  have hp : (l.map (a * ·)).Perm l := by
    refine (List.perm_ext_iff_of_nodup (nodup_map_of_inj hn fun _ _ => GF.mul_left_cancel ha) hn).2 fun b => ?_
    simp only [List.mem_map, hm]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact GF.mul_ne_zero ha hc
    · intro hb
      obtain ⟨c, rfl⟩ := surj_of_inj (f := (a * ·)) (fun _ _ => GF.mul_left_cancel ha) b
      exact ⟨c, by rintro rfl; exact hb (GF.mul_zero a), rfl⟩
  have := prod_perm hp
  rw [prod_map, hlen] at this
  exact GF.mul_right_cancel (prod_ne_zero fun b => hm.1) (this.trans (GF.one_mul _).symm)

theorem pow_add' (a : GF n) (j k : Nat) : a ^ (j + k) = a ^ j * a ^ k := by
  induction k with
  | zero => exact (GF.mul_one _).symm
  | succ k ih => rw [← Nat.add_assoc, GF.pow_succ, GF.pow_succ, ih, GF.mul_assoc]

theorem inverseStep_mul (a : K) (k : Nat) : inverseStep a k * a = a ^ (2 ^ (k + 1) - 1) := by
  induction k with
  | zero => exact (GF.pow_succ a 0).symm
  | succ k ih =>
    have := Nat.two_pow_pos (k + 1)
    rw [inverseStep, ih, ← pow_add', ← GF.pow_succ]; congr 1; omega

theorem mul_inverse {a : K} (ha : a ≠ 0) : a * inverse a = 1 := by
  rw [GF.mul_comm, inverse, inverseStep_mul]; exact fermat ha

/-! The point `Δ` -/

theorem gray_lt {k j : Nat} (h : j < 2 ^ k) : j ^^^ j >>> 1 < 2 ^ k :=
  Nat.xor_lt_two_pow h (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h)

theorem bit_omega (e j t : Nat) : Word.bit (omega P e j) t =
    (decide (t < 128) && (decide (e * P.kappa ≤ t) && (j ^^^ j >>> 1).testBit (t - e * P.kappa))) := by
  simp only [omega, Word.bit, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, ge_iff_le]

theorem delta_ne_zero (i : Indices P) : delta i ≠ 0 := by
  have hκ : 0 < P.kappa := by cases P <;> decide
  have hw : P.tau * P.kappa ≤ 128 := by cases P <;> decide
  obtain ⟨e, he, hi⟩ : ∃ e < P.tau, i.get e ≠ 0 := by
    refine Classical.byContradiction fun h => i.ne_zero (bv_ext fun j hj => ?_)
    have he : j / P.kappa < P.tau := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have h0 : i.get (j / P.kappa) = 0 := Classical.byContradiction fun h' => h ⟨_, he, h'⟩
    have h1 : i.val.extractLsb' (j / P.kappa * P.kappa) P.kappa = 0 := BitVec.eq_of_toNat_eq h0
    have := congrArg (·.getLsbD (j % P.kappa)) h1
    simpa [Nat.mod_lt _ hκ, Nat.div_add_mod'] using this
  have hg : i.get e ^^^ i.get e >>> 1 ≠ 0 := fun h => by
    have : i.get e = i.get e >>> 1 := Nat.eq_of_testBit_eq fun t => by
      simpa [Nat.testBit_xor] using congrArg (·.testBit t) h
    omega
  obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero hg
  have htκ : t < P.kappa := Classical.byContradiction fun h => by
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (gray_lt (get_lt i e))
      (Nat.pow_le_pow_right (by decide) (by omega)))] at ht
    cases ht
  have hlt : (e + 1) * P.kappa ≤ P.tau * P.kappa := Nat.mul_le_mul_right _ he
  intro h0
  have := congrArg (Word.bit · (e * P.kappa + t)) h0
  simp only [delta, bit_total, bit_zero] at this
  rw [parity_single he] at this
  · rw [bit_omega, Nat.add_sub_cancel_left, ht] at this
    simp at this; grind
  · intro e' _ hne
    rw [bit_omega]
    by_cases hle : e' * P.kappa ≤ e * P.kappa + t
    · have h1 : e' < e := by
        have : e' * P.kappa < (e + 1) * P.kappa := by grind
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      have h2 : (e' + 1) * P.kappa ≤ e * P.kappa := Nat.mul_le_mul_right _ h1
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (gray_lt (get_lt i e'))
        (Nat.pow_le_pow_right (by decide) (by grind)))]
      simp
    · simp [hle]

theorem deltaInvertible : DeltaInvertible := fun _ i => mul_inverse (delta_ne_zero i)

end Selection.Sdith
