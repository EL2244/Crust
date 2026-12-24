import Proof.Lanes.WhenSound
/-! # Soundness of the rules for zeros and maxima -/
namespace PQ.Lanes
open Isa

variable {α : Nat → Int} {σ : Nat → W}

/-- The linear form has the value; ranges are ignored. -/
def Val.Eq (α : Nat → Int) (v : Val) (V : Int) : Prop := V * 2 ^ v.s = v.c + v.ts.sum α

theorem Val.Eq.add {a b : Val} {A B : Int} (ha : a.Eq α A) (hb : b.Eq α B) : (a.add b).Eq α (A + B) := by
  unfold Val.Eq at *
  unfold Val.add
  cases e : Nat.beq a.s b.s
  · cases f : Nat.ble a.s b.s
    · have : b.s ≤ a.s := by rw [← Bool.not_eq_true, Nat.ble_eq] at f; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
      simp only [Bool.cond_false, Ts.add_sum, Ts.scale_sum, p2_eq]
      rw [show a.s - b.s = d by omega]
      have : B * 2 ^ a.s = 2 ^ d * (B * 2 ^ b.s) := by rw [hd, pow_add]; ring
      rw [add_mul, this, ha, hb]; ring
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true f)
      simp only [Bool.cond_false, Bool.cond_true, Ts.add_sum, Ts.scale_sum, p2_eq]
      rw [show b.s - a.s = d by omega]
      have : A * 2 ^ b.s = 2 ^ d * (A * 2 ^ a.s) := by rw [hd, pow_add]; ring
      rw [add_mul, this, ha, hb]; ring
  · simp only [Bool.cond_true, Ts.add_sum]
    rw [← Nat.eq_of_beq_eq_true e] at hb
    rw [add_mul, ha, hb]; ring

theorem Val.Eq.scale {a : Val} {A : Int} (m : Int) (ha : a.Eq α A) : (a.scale m).Eq α (m * A) := by
  unfold Val.scale
  cases z : izero m
  · have e : m * A * 2 ^ a.s = m * a.c + (a.ts.scale m).sum α := by rw [Ts.scale_sum, mul_assoc, ha, mul_add]
    cases ineg m <;> exact e
  · rw [izero_iff.1 z, zero_mul A]; exact (Val.const_at (α := α) 0).eq

theorem Val.same_eq {a b : Val} {A B : Int} (ha : a.Eq α A) (hb : b.Eq α B) (h : a.same b = true) : A = B := by
  have d : (a.sub b).Eq α (A + -1 * B) := ha.add (hb.scale (-1))
  simp only [Val.same, Bool.and_eq_true, izero_iff] at h
  rw [Val.Eq, h.1, Ts.eq_nil h.2, Ts.sum, add_zero, mul_eq_zero] at d
  have : (2 : Int) ^ (a.sub b).s ≠ 0 := by positivity
  have := d.resolve_right this
  omega

theorem Ent.word_is {e : Ent} {x : W} (h : e.Is σ x.toNat) : (e.slice 0 64 false).Is (anchor σ) x.toNat := by
  have := (Ent.slice_is false h (lo := 0) (len := 64) (by decide)).1
  rwa [show x.toNat >>> 0 % 2 ^ 64 = x.toNat from fld_word x] at this

theorem Ent.exact_at {e : Ent} {x : W} (h : e.Is σ x.toNat) : e.exact.At (anchor σ) x.toNat := by
  have := Ent.slice_exact h (lo := 0) (len := 64) (by decide)
  rwa [show x.toNat >>> 0 % 2 ^ 64 = x.toNat from fld_word x] at this

theorem ofBool_nat (b : Bool) : (W.ofBool b).toNat = if b then 1 else 0 := by cases b <;> rfl

theorem fitsU_lt {v : Val} {x len : Nat} (h : v.At α x) (f : v.fitsU len = true) : x < 2 ^ len := by
  simp only [Val.fitsU, Bool.and_eq_true, ile_iff, p2_eq] at f
  have := h.hi; have := cast_pow len; omega

theorem belowZero_is {ea eb : Ent} {x y : W} (ha : ea.Is σ x.toNat) (hb : eb.Is σ y.toNat) :
    (belowZero ea eb).Is (anchor σ) (W.ofBool (x.toNat < y.toNat)).toNat := by
  unfold belowZero
  rw [ofBool_nat]
  split
  · rename_i t e
    refine (Ent.when_word hb t).congr ?_
    rw [known_eq (Ent.word_is ha) x.isLt e]
    split <;> simp_all
  · rename_i t _ e
    have := known_eq (Ent.word_is hb) y.isLt e
    refine ⟨by split <;> simp, by decide, (Ent.when_word ha t).congr ?_⟩
    rw [this]
    split <;> simp_all <;> omega
  · trivial

theorem zeroOf_is {o : Op} {x y z : W} {ea eb ec : Ent} {t : Nat} (ha : ea.Is σ x.toNat) (hb : eb.Is σ y.toNat)
    (hc : ec.Is σ z.toNat) : (zeroOf o ea eb ec t).Is (anchor σ) (o.eval x y z).toNat := by
  cases o <;> try trivial
  case eqz =>
    simp only [zeroOf, Op.eval, ofBool_nat]
    refine ⟨by split <;> simp, by decide, (Ent.when_word ha 0).congr ?_⟩
    rw [Nat.le_zero, ← show x = 0 ↔ x.toNat = 0 from BitVec.toNat_inj.symm]
    split <;> simp_all
  case sub =>
    simp only [zeroOf, Op.eval]
    cases e : (ea.slice 0 64 false).isZero 64
    · trivial
    · have x0 := isZero_eq (Ent.word_is ha) x.isLt e
      have := y.isLt
      cases Nat.beq t 0
      · cases f : Nat.ble (eb.slice 0 64 false).top 1
        · trivial
        · have : y.toNat < 2 ^ 1 :=
            Nat.lt_of_lt_of_le (Ent.word_is hb).1 (Nat.pow_le_pow_right (by decide) (Nat.le_of_ble_eq_true f))
          refine ⟨by rw [BitVec.toNat_sub]; omega, by decide, (Ent.when_is hb (lo := 0) (len := 1) 0 true (by decide)).congr ?_⟩
          show _ ↔ y.toNat % 2 ^ 1 + 1 = 2 ^ 1
          rw [BitVec.toNat_sub]; omega
      · refine (Ent.when_word hb 0).congr ?_
        rw [BitVec.toNat_sub]; omega
  case ltu =>
    simp only [zeroOf, Op.eval]
    cases Nat.beq t 1
    · exact belowZero_is ha hb
    · cases e : Nat.ble (ea.slice 0 64 false).top 1 && ieq eb.exact.lo 1 && ieq eb.exact.hi 1
      · trivial
      · simp only [Bool.and_eq_true, Nat.ble_eq, ieq_iff] at e
        have l := (Ent.exact_at hb).lo
        have h := (Ent.exact_at hb).hi
        have := Nat.lt_of_lt_of_le (Ent.word_is ha).1 (Nat.pow_le_pow_right (by decide) e.1.1)
        refine (Ent.when_is ha (lo := 0) (len := 1) 0 true (by decide)).congr ?_
        rw [ofBool_nat]
        show _ ↔ x.toNat % 2 ^ 1 + 1 = 2 ^ 1
        have : y.toNat = 1 := by have := e.1.2; have := e.2; omega
        split <;> simp_all; omega
  case borrow w =>
    simp only [zeroOf, Op.eval]
    cases e : Nat.ble w 64 && (ea.slice 0 64 false).isZero 64 && (ec.slice 0 64 false).isZero 64
    · trivial
    · simp only [Bool.and_eq_true, Nat.ble_eq] at e
      refine (Ent.when_is hb (lo := 0) (len := w) 0 false (by omega)).congr ?_
      rw [isZero_eq (Ent.word_is ha) x.isLt e.1.2, isZero_eq (Ent.word_is hc) z.isLt e.2, ofBool_nat]
      show _ ↔ y.toNat % 2 ^ w ≤ 0
      split <;> simp_all
      omega
  case sbb =>
    simp only [zeroOf, Op.eval]
    cases e : (ea.slice 0 64 false).isZero 64 && (eb.slice 0 64 false).isZero 64
    · trivial
    · rw [Bool.and_eq_true] at e
      refine (Ent.when_is hc (lo := 0) (len := 1) 0 false (by decide)).congr ?_
      have x0 := isZero_eq (Ent.word_is ha) x.isLt e.1
      have y0 := isZero_eq (Ent.word_is hb) y.isLt e.2
      show _ ↔ z.toNat % 2 ^ 1 ≤ 0
      rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_and, show (1 : W).toNat = 1 from rfl, Nat.and_one_is_mod]
      omega
  case lts =>
    simp only [zeroOf, Op.eval]
    cases e : ea.exact.fitsU 63 && eb.exact.fitsU 63
    · trivial
    · rw [Bool.and_eq_true] at e
      have h1 := fitsU_lt (Ent.exact_at ha) e.1
      have h2 := fitsU_lt (Ent.exact_at hb) e.2
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
      simp only [Int.ofNat_lt]
      exact belowZero_is ha hb
  case sext w =>
    simp only [zeroOf, Op.eval]
    cases e : Nat.blt 0 w && Nat.ble w 64 && (ea.slice 0 w true).v.fitsU (w - 1)
    · trivial
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at e
      have h1 : x.toNat % 2 ^ w < 2 ^ (w - 1) := fitsU_lt (Ent.slice_exact ha (lo := 0) (by omega)) e.2
      have p : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have : (BitVec.ofInt 64 (W.sval x w)).toNat = x.toNat % 2 ^ w := by
        rw [W.sval, ite_eq_left (by omega), BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt)
      rw [this]
      exact Ent.when_is ha (lo := 0) t false (by omega)
  case mux =>
    have ey := Ent.exact_at hb
    have ez := Ent.exact_at hc
    have x0 : x = 0 ↔ x.toNat = 0 := BitVec.toNat_inj.symm
    simp only [zeroOf, Op.eval]
    split
    · rename_i a b _
      cases e : a.same ec.exact && b.same eb.exact
      · trivial
      · rw [Bool.and_eq_true] at e
        obtain ⟨A, B, hA, hB, k⟩ := ha.2.2.2.1
        obtain rfl := Val.same_eq hA.eq ez.eq e.1
        obtain rfl := Val.same_eq hB.eq ey.eq e.2
        refine ((Ent.when_word hb t).append (Ent.when_word hc t)).congr ?_
        split at k <;> split <;> rename_i c <;> rw [x0] at c <;> omega
    · cases e : ile 1 eb.exact.lo && ile ec.exact.hi 0
      · trivial
      · simp only [Bool.and_eq_true, ile_iff] at e
        have := ey.lo; have := ez.hi
        refine (Ent.when_word ha 0).congr ?_
        split <;> rename_i c <;> rw [x0] at c <;> omega

end PQ.Lanes
