import NistP.Word.LanesOpsSound
/-! # Sums, differences, tests for zero and other operations on lanes -/
namespace NistP.Word.Lanes
open Isa Isa.Sym

section
variable {S : Shape} {c : Nat} {x : Nat → Bool} {X Y : Nat} {u v : W}

/-- Plane 0 of lane `c` as a word. -/
def wd (S : Shape) (c Z : Nat) : W := BitVec.ofNat 64 (Z >>> (S.w * c))

theorem wd_bit (Z i : Nat) (hi : i < 64) : (wd S c Z).getLsbD i = Z.testBit (S.w * c + i) := by
  rw [wd, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]; simp [hi]

variable (h : S.Ok) (hc : c < S.n)
include h hc

theorem first_up (Z : Nat) : Z &&& S.first = up S.w S.n fun c => (wd S c Z).toNat := by
  rw [h.first, h.masked (by decide)]
  exact up_congr fun c _ => by
    rw [wd, BitVec.toNat_ofNat, ones, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem wd_first (Z : Nat) : wd S c (Z &&& S.first) = wd S c Z :=
  BitVec.eq_of_getLsbD_eq fun i hi => by rw [wd_bit _ _ hi, wd_bit _ _ hi, fst0 h hc hi]

theorem sum_bit {A B i} (hi : i < 64) :
    ((A &&& S.first) + (B &&& S.first)).testBit (S.w * c + i) = (wd S c A + wd S c B).getLsbD i := by
  have lt : ∀ c, c < S.n → (fun c => (wd S c A).toNat + (wd S c B).toNat) c < 2 ^ S.w := fun c _ => by
    show (wd S c A).toNat + (wd S c B).toNat < 2 ^ S.w
    have := (wd S c A).isLt; have := (wd S c B).isLt
    exact h.small (by omega)
  rw [first_up h hc, first_up h hc, up_add, testBit_up lt (by rw [h.w]; omega)]
  simp only [hc, decide_true, Bool.true_and, BitVec.getLsbD, BitVec.toNat_add]
  rw [Nat.testBit_mod_two_pow]; simp [hi]

theorem diff_bit {A B i} (hi : i < 64) :
    ((A &&& S.first) + S.starts <<< 64 - (B &&& S.first)).testBit (S.w * c + i) = (wd S c A - wd S c B).getLsbD i := by
  rw [Nat.shiftLeft_eq]
  have le : ∀ c, c < S.n → (fun c => (wd S c B).toNat) c ≤ (fun c => (wd S c A).toNat + 2 ^ 64) c := fun c _ => by
    dsimp only; have := (wd S c B).isLt; omega
  have lt : ∀ c, c < S.n → (fun c => (wd S c A).toNat + 2 ^ 64 - (wd S c B).toNat) c < 2 ^ S.w := fun c _ => by
    dsimp only; have := (wd S c A).isLt
    exact h.small (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))
  rw [first_up h hc, first_up h hc, h.starts, Nat.mul_comm, mul_rep, up_add, up_sub _ _ _ _ le,
    testBit_up lt (by rw [h.w]; omega)]
  simp only [hc, decide_true, Bool.true_and, BitVec.getLsbD, BitVec.toNat_sub]
  rw [show (wd S c A).toNat + 2 ^ 64 - (wd S c B).toNat = 2 ^ 64 - (wd S c B).toNat + (wd S c A).toNat by
    have := (wd S c B).isLt; omega, Nat.testBit_mod_two_pow]
  simp [hi]

theorem nonzero_bit {A r} (hr : r < S.w) : (S.nonzero (A &&& S.first)).testBit (S.w * c + r) =
    (decide (r = 0) && !(wd S c A == 0)) := by
  have := h.first_bit hc (r := 0) h.pos
  rw [Shape.nonzero, Nat.testBit_and, h.starts_bit hc hr, Nat.testBit_shiftRight, first_up h hc, h.first, h.starts,
    mul_rep, up_add]
  by_cases e : r = 0
  · subst e
    rw [Nat.add_zero, show 64 + S.w * c = S.w * c + 64 by omega, testBit_up (fun c _ => ?_) (by rw [h.w]; omega)]
    · have := (wd S c A).isLt
      simp only [hc, decide_true, Bool.true_and, ones]
      cases z : wd S c A == 0
      · have : (wd S c A).toNat ≠ 0 := fun k => by
          have : wd S c A = 0#64 := BitVec.eq_of_toNat_eq (by simp [k])
          simp [this] at z
        rw [Nat.testBit_eq_decide_div_mod_eq, show ((wd S c A).toNat + 18446744073709551615) / 2 ^ 64 = 1 by omega]; simp
      · have : wd S c A = 0#64 := by simpa using z
        rw [this]; simp [Nat.testBit_lt_two_pow (show 18446744073709551615 < 2 ^ 64 by decide)]
    · have := (wd S c A).isLt; exact h.small (by simp [ones]; omega)
  · simp [e]

theorem low_idem : S.low X &&& S.first = S.low X := by rw [Shape.low, Nat.and_assoc, Nat.and_self]
theorem high_idem : S.high X &&& S.first = S.high X := by rw [Shape.high, Nat.and_assoc, Nat.and_self]

theorem loose_bit {i} (hi : i < 64) : (S.loose X).testBit (S.w * c + i) = (col S c X i 1 || col S c X i 2) := by
  rw [Shape.loose, fst0 h hc hi, Nat.testBit_or, col1, col2]

theorem low_bit {i} (hi : i < 64) :
    (wd S c (S.low X)).getLsbD i = (col S c X i 0 && !(col S c X i 1 || col S c X i 2)) := by
  have e0 : col S c X i 0 = X.testBit (S.w * c + i) := by simp [col]
  rw [wd_bit _ _ hi, Shape.low, fst0 h hc hi, Nat.testBit_xor, Nat.testBit_and, loose_bit h hc hi, e0]
  cases X.testBit (S.w * c + i) <;> cases (col S c X i 1 || col S c X i 2) <;> rfl

theorem high_bit {i} (hi : i < 64) :
    (wd S c (S.high X)).getLsbD i = (col S c X i 0 || (col S c X i 1 || col S c X i 2)) := by
  have e0 : col S c X i 0 = X.testBit (S.w * c + i) := by simp [col]
  rw [wd_bit _ _ hi, Shape.high, fst0 h hc hi, Nat.testBit_or, loose_bit h hc hi, e0]

/-- The least and the greatest value of a word that `X` describes. -/
theorem bounds (hx : Rel S x c ones X w) :
    Sub (wd S c (S.low X)) w ∧ Sub w (wd S c (S.high X)) ∧
      ∀ i, i < 64 → (S.loose X).testBit (S.w * c + i) = false → (wd S c (S.low X)).getLsbD i = (wd S c (S.high X)).getLsbD i := by
  have k : ∀ i, i < 64 → (col S c X i 1 || col S c X i 2) = false → w.getLsbD i = col S c X i 0 := fun i hi e => by
    simp only [Bool.or_eq_false_iff] at e
    exact (hx i hi).con (by simp [ones_bit, hi]) e.1 e.2
  refine ⟨fun i e => ?_, fun i e => ?_, fun i hi e => ?_⟩
  · have hi := BitVec.lt_of_getLsbD e
    rw [low_bit h hc hi] at e
    cases a : (col S c X i 1 || col S c X i 2) <;> rw [a] at e
    · rw [k i hi a]; simpa using e
    · simp at e
  · have hi := BitVec.lt_of_getLsbD e
    rw [high_bit h hc hi]
    cases a : (col S c X i 1 || col S c X i 2)
    · rw [← k i hi a, e]; simp
    · simp
  · rw [low_bit h hc hi, high_bit h hc hi, ← loose_bit h hc hi, e]; simp

theorem ends_rel {r : W} {a b : Nat}
    (k : ∀ i, i < 64 → (S.loose X).testBit (S.w * c + i) = false → (S.loose Y).testBit (S.w * c + i) = false →
      a.testBit (S.w * c + i) = b.testBit (S.w * c + i) → r.getLsbD i = a.testBit (S.w * c + i)) :
    Rel S x c ones (S.ends X Y a b) r := fun i hi => by
  have e : ∀ p, p < S.K + 3 → col S c (S.ends X Y a b) i p =
      (decide (p = 0) && a.testBit (S.w * c + i) || decide (p = 1) && ((S.loose X).testBit (S.w * c + i) ||
        (S.loose Y).testBit (S.w * c + i) || (a.testBit (S.w * c + i) ^^ b.testBit (S.w * c + i)))) := fun p hp => by
    show (S.ends X Y a b).testBit _ = _
    rw [Shape.ends, Nat.testBit_or, fst h hc hp hi, snd h hc hp hi]; simp [Nat.testBit_or, Nat.testBit_xor]
  refine .plain (fun p hp => by rw [e _ (by omega)]; simp) fun _ z => ?_
  rw [e 1 (by omega)] at z
  rw [e 0 (by omega)]
  simp only [show (1 = 0) = False from by decide, show (1 = 1) = True from by decide, show (0 = 0) = True from by decide,
    decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.or_eq_false_iff] at z ⊢
  have := k i hi z.1.1 z.1.2 (by simpa using z.2)
  simpa using this

theorem addL_rel (hx : Rel S x c ones X u) (hy : Rel S x c ones Y v) : Rel S x c ones (S.addL X Y) (u + v) := by
  obtain ⟨x0, x1, xe⟩ := bounds h hc hx
  obtain ⟨y0, y1, ye⟩ := bounds h hc hy
  simp only [Shape.addL, force_eq]
  refine ends_rel h hc fun i hi lx ly e => ?_
  have a := sum_bit (A := S.low X) (B := S.low Y) h hc hi
  have b := sum_bit (A := S.high X) (B := S.high Y) h hc hi
  rw [low_idem h hc, low_idem h hc] at a; rw [high_idem h hc, high_idem h hc] at b
  rw [a]; rw [a, b] at e
  rw [add_as_adc, add_as_adc (wd S c _)]
  exact known_adc x0 x1 y0 y1 false i hi (xe i hi lx) (ye i hi ly) (by rw [← add_as_adc, ← add_as_adc]; exact e)

theorem subL_rel (hx : Rel S x c ones X u) (hy : Rel S x c ones Y v) : Rel S x c ones (S.subL X Y) (u - v) := by
  obtain ⟨x0, x1, xe⟩ := bounds h hc hx
  obtain ⟨y0, y1, ye⟩ := bounds h hc hy
  simp only [Shape.subL, force_eq]
  refine ends_rel h hc fun i hi lx ly e => ?_
  have a := diff_bit (A := S.low X) (B := S.high Y) h hc hi
  have b := diff_bit (A := S.high X) (B := S.low Y) h hc hi
  rw [low_idem h hc, high_idem h hc] at a; rw [high_idem h hc, low_idem h hc] at b
  rw [a]; rw [a, b] at e
  rw [sub_as_adc, sub_as_adc (wd S c _)]
  exact known_adc x0 x1 y1.not y0.not true i hi (xe i hi lx) (by simp [ye i hi ly]) (by rw [← sub_as_adc, ← sub_as_adc]; exact e)

end
end NistP.Word.Lanes
