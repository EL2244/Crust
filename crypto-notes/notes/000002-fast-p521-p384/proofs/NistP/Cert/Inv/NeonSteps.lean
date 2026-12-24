import Mathlib.Tactic
import NistP.Cert.Inv.NeonDefs
import NistP.Arith.SlpEquivSound
import NistP.Inversion.PackedWords
import NistP.Inversion.PackedGroup
import NistP.Inversion.PackedPublic
/-! # The steps of the inversion in NEON lanes -/
namespace NistP.Cert.Inv.Neon
open Isa NistP.Inversion

def c1 (a : W) (lo len : Nat) : W := BitVec.ofNat 64 ((a.toNat >>> lo) % 2 ^ len + 2 ^ len * 0)
def c2 (a : W) (lo len : Nat) (b : W) (lo' len' : Nat) : W :=
  BitVec.ofNat 64 ((a.toNat >>> lo) % 2 ^ len + 2 ^ len * ((b.toNat >>> lo') % 2 ^ len' + 2 ^ len' * 0))

theorem c1_toNat (a : W) (lo : Nat) {len : Nat} (h : len ≤ 64) : (c1 a lo len).toNat = a.toNat / 2 ^ lo % 2 ^ len := by
  simp only [c1, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by omega) h))

theorem c2_toNat (a b : W) (lo lo' : Nat) {len len' : Nat} (h : len + len' ≤ 64) :
    (c2 a lo len b lo' len').toNat = a.toNat / 2 ^ lo % 2 ^ len + 2 ^ len * (b.toNat / 2 ^ lo' % 2 ^ len') := by
  simp only [c2, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have h1 := Nat.mod_lt (a.toNat / 2 ^ lo) (show 0 < 2 ^ len by positivity)
  have h2 := Nat.mod_lt (b.toNat / 2 ^ lo') (show 0 < 2 ^ len' by positivity)
  calc _ < 2 ^ len * (b.toNat / 2 ^ lo' % 2 ^ len' + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ 2 ^ len * 2 ^ len' := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) h

def sx (w : Nat) (a : W) : W := Op.eval (.sext w) a 0 0
def asrW (a : W) (k : Nat) : W := sx (64 - k) (c1 a k (64 - k))
def upW (a : W) (k len : Nat) : W := c2 0 0 k a 0 len
def zW (a : W) : W := Op.eval .ltu a 1 0
def bitW (a : W) (k : Nat) : W := zW (Op.eval .eqz (c2 0 0 k a k 1) 0 0)
def mux (a b c : W) : W := Op.eval .mux a b c

theorem asrW_word {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) {k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 31 ∨ k = 33) :
    asrW (word a) k = word (a / 2 ^ k) := by
  have := word_toNat a
  rcases hk with rfl | rfl | rfl | rfl <;>
  · simp only [asrW, sx, Op.eval, W.sval]
    rw [c1_toNat _ _ (by omega)]
    change word _ = _
    congr 1
    split <;> omega

theorem bitW_eq (a : W) {k : Nat} (hk : k < 64) : bitW a k = W.ofBool (decide (a.toNat / 2 ^ k % 2 = 1)) := by
  have e : c2 0 0 k a k 1 = 0 ↔ a.toNat / 2 ^ k % 2 = 0 := by
    rw [← BitVec.toNat_inj, c2_toNat _ _ _ _ (by omega)]; simp
  simp only [bitW, zW, Op.eval, e]
  rcases Nat.mod_two_eq_zero_or_one (a.toNat / 2 ^ k) with h | h <;> simp [h, W.ofBool]

theorem mux_bool (o : Bool) (b c : W) : mux (W.ofBool o) b c = if o then b else c := by
  cases o <;> simp [mux, Op.eval, W.ofBool]

theorem ovf_zero (y : W) : Op.eval (.ovfSub 64) y 0 0 = 0 := by
  have := y.isLt
  have a : -2 ^ 63 ≤ W.sval y 64 ∧ W.sval y 64 < 2 ^ 63 := by simp only [W.sval]; split <;> omega
  have z : W.sval 0 64 = 0 := by decide
  simp only [Op.eval, z]
  rw [decide_eq_false (by simp; omega), decide_eq_false (by simp; omega)]; rfl

theorem sign_bit (y : W) : c1 y 63 1 = W.ofBool (decide (y.toInt < 0)) := by
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [c1_toNat _ _ (by omega), BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * y.toNat < 2 ^ 64
  · rw [if_pos h, decide_eq_false (by omega)]; simp [W.ofBool]; omega
  · rw [if_neg h, decide_eq_true (by omega)]; simp [W.ofBool]; omega

def geW (t y n : W) : W := zW (mux t (c1 y 63 1) n ^^^ mux t (Op.eval (.ovfSub 64) y 0 0) 0)

theorem ge_eq (o : Bool) (y : W) : geW (W.ofBool o) y 1 = W.ofBool (o && decide (0 ≤ y.toInt)) := by
  simp only [geW, mux_bool, ovf_zero, sign_bit]
  cases o
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; rfl
  · by_cases h : y.toInt < 0
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem le_eq (o : Bool) (y : W) :
    zW (zW (mux (W.ofBool o) (Op.eval .eqz y 0 0) 0) &&& geW (W.ofBool o) y 0) = W.ofBool (o && decide (y.toInt ≤ 0)) := by
  simp only [geW, mux_bool, ovf_zero, sign_bit]
  cases o
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; rfl
  · by_cases z : y = 0
    · subst z; rfl
    · have : y.toInt ≠ 0 := fun h => z (BitVec.eq_of_toInt_eq h)
      simp only [Op.eval, decide_eq_false z]
      by_cases h : y.toInt < 0
      · rw [decide_eq_true h, decide_eq_true (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_false (by omega)]; rfl

def stepW (k kind : Nat) (F G y b : W) : List W :=
  let t := bitW G (if k % 2 = 1 then 1 else 2)
  let H := if kind = 0 then c2 G 2 30 0x80000000 0 32 else if kind = 2 then G.sshiftRight 1 + 0x40000000 else asrW G (if k % 2 = 1 then 1 else 2)
  let o := fun (a b : W) => if k % 3 = 2 then a + b else a - b
  let P := if k % 2 = 1 then o G (upW F 1 63) else o H F
  let swap := if k % 3 = 0 then zW (zW (mux t (Op.eval .eqz y 0 0) 0) &&& geW t y 0) else geW t y 1
  [mux swap H (if kind = 2 then F + 0x40000000 else F), mux t P (if k % 2 = 1 then G else H),
    if k % 3 = 0 then mux swap y (0 - y) else if k % 3 = 1 then mux swap b (y + 1) else mux swap y (y ^^^ (-1)), y]

theorem step_eval (C : Calls) (x : List W) {k kind : Nat} (h : k < 6 ∧ kind = 1 ∨ k = 0 ∧ kind = 0 ∨ k = 5 ∧ kind = 2) :
    (step k kind).eval C x = stepW k kind (x.getD 0 0) (x.getD 1 0) (x.getD 2 0) (x.getD 3 0) := by
  rcases h with ⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases k <;> kernel_rfl
  · kernel_rfl
  · kernel_rfl

/-- The registers before step `k`, with `a` added to `F`. -/
def Rep (k : Nat) (a : Int) (w : List W) (s : State) : Prop :=
  w.getD 0 0 = word (s.f + a) ∧ w.getD 1 0 = word ((if k % 2 = 1 then 2 else 4) * s.g) ∧
    w.getD 2 0 = word (if k % 3 = 0 then -s.y else s.y) ∧ (k % 3 = 1 → 0 ≤ s.y → w.getD 3 0 = word (-s.y))

theorem upW_one (a : Int) : upW (word a) 1 63 = word (2 * a) := by
  have := word_toNat a; have := word_toNat (2 * a)
  apply BitVec.eq_of_toNat_eq
  rw [upW, c2_toNat _ _ _ _ (by omega)]; simp; omega

/-- The selections of a step. -/
theorem select {k : Nat} {s : State} {a c : Int} {H Fa P K b : W} (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 62)
    (hc : c = if k % 2 = 1 then 2 else 1) (hH : H = word (s.g + a)) (hF : Fa = word (s.f + a))
    (hP : P = word (c * (if k % 3 = 2 then s.g + s.f else s.g - s.f))) (hK : K = word (c * s.g)) (hb : k % 3 = 1 → 0 ≤ s.y → b = word (-s.y)) :
    let y := word (if k % 3 = 0 then -s.y else s.y)
    let t := W.ofBool (decide (s.g % 2 = 1))
    let swap := if k % 3 = 0 then zW (zW (mux t (Op.eval .eqz y 0 0) 0) &&& geW t y 0) else geW t y 1
    Rep (k + 1) a [mux swap H Fa, mux t P K,
      if k % 3 = 0 then mux swap y (0 - y) else if k % 3 = 1 then mux swap b (y + 1) else mux swap y (y ^^^ (-1)), y] (Inversion.step (periodThree k) s) := by
  intro y t swap
  rw [abs_lt] at hy
  have e : swap = W.ofBool (decide (s.g % 2 = 1) && decide (0 ≤ s.y)) := by
    simp only [swap, t, y]
    split
    · rw [le_eq, word_toInt (by omega) (by omega)]; congr 2; apply decide_eq_decide.2; omega
    · rw [ge_eq, word_toInt (by omega) (by omega)]
  have neg : ∀ z : Int, (0 : W) - word z = word (-z) := fun z => by rw [← word_zero, word_sub, zero_sub]
  have not' : ∀ z : Int, word z ^^^ (-1 : W) = word (-z - 1) := fun z => xor_word_ones z
  subst hH hF hP hK
  rw [e]
  simp only [Rep, List.getD_cons_zero, List.getD_cons_succ, t, y, mux_bool, neg, not', word_add_one]
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have c := step_cases (periodThree k) s ho
  generalize Inversion.step (periodThree k) s = s' at c
  have hb' : k % 3 = 1 → (if s.g % 2 = 1 ∧ 0 ≤ s.y then b else word (s.y + 1)) = word (if s.g % 2 = 1 ∧ 0 ≤ s.y then -s.y else s.y + 1) := fun h => by
    split
    · exact hb h ‹_ ∧ _›.2
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases h3 with h3 | h3 | h3 <;> simp only [periodThree, h3, publicKind, Inversion.sign, Inversion.bit] at c <;>
    simp only [h3, show (k + 1) % 3 = (k % 3 + 1) % 3 by omega, reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, forall_const, false_imp_iff,
      and_true, hb', ← apply_ite word] at c ⊢ <;>
    (refine ⟨?_, ?_, ?_⟩ <;> (try constructor) <;> (try intro _) <;> (congr 1; split_ifs at * <;> simp_all <;> omega))

end NistP.Cert.Inv.Neon
