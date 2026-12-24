import NistP.Edge.Sym.Exec
import NistP.Edge.Ops
import NistP.Word.HelpersC
/-!
# The operations of the language on bit vectors
-/
namespace NistP.Edge.Sym
open Isa

variable {t : Ty} {w : Nat}

theorem pat_eq (h : t.bits = w) (z : Int) : t.pat z = (BitVec.ofInt w z).toNat := by
  subst h; simp [Ty.pat, BitVec.toNat_ofInt]

theorem pat_val {s : Ty} (h : t.bits ≤ s.bits) (n : Nat) : t.pat (s.val n) = n % 2 ^ t.bits := by
  rw [← Ty.pat_nat]
  simp only [Ty.val, Ty.pat]
  split
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le h
    rw [e, Int.pow_add, Int.sub_mul_emod_self_left]
  · rfl

theorem ofInt_val (h : t.bits = w) (x : BitVec w) : BitVec.ofInt w (t.val x.toNat) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [← pat_eq h, pat_val (Nat.le_refl _), h, Nat.mod_eq_of_lt x.isLt]

theorem val_signed (h : t.bits = w) (s : t.signed = true) (x : BitVec w) : t.val x.toNat = x.toInt := by
  simp only [Ty.val, s, h, true_and, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> first | omega | rfl | simp

theorem add_bv (h : t.bits = w) (k : t.wraps = true) (x y : BitVec w) : Op.eval .add t x.toNat y.toNat = some (x + y).toNat := by
  rw [Op.eval, Ty.fit_wraps k, pat_eq h, BitVec.ofInt_add, ofInt_val h, ofInt_val h]
theorem mul_bv (h : t.bits = w) (k : t.wraps = true) (x y : BitVec w) : Op.eval .mul t x.toNat y.toNat = some (x * y).toNat := by
  rw [Op.eval, Ty.fit_wraps k, pat_eq h, BitVec.ofInt_mul, ofInt_val h, ofInt_val h]
theorem sub_bv (h : t.bits = w) (k : t.wraps = true) (x y : BitVec w) : Op.eval .sub t x.toNat y.toNat = some (x - y).toNat := by
  rw [Op.eval, Ty.fit_wraps k, pat_eq h, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ofInt_val h, ofInt_val h,
    BitVec.sub_eq_add_neg]
theorem shl_bv (h : t.bits = w) (k : t.wraps = true) (x : BitVec w) {n : Nat} (hn : n < w) :
    Op.eval .shl t x.toNat n = some (x <<< n).toNat := by
  rw [Op.eval, if_pos ⟨h ▸ hn, .inl k⟩, Ty.fit_wraps k, pat_eq h, BitVec.ofInt_mul, ofInt_val h, Ty.two_pow, BitVec.ofInt_natCast]
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
theorem shr_bv (h : t.bits = w) (s : t.signed = false) (x : BitVec w) {n : Nat} (hn : n < w) :
    Op.eval .shr t x.toNat n = some (x >>> n).toNat := by
  rw [Op.shr_unsigned s (h ▸ hn) (h ▸ x.isLt), BitVec.toNat_ushiftRight]
theorem sar_bv (h : t.bits = w) (s : t.signed = true) (x : BitVec w) {n : Nat} (hn : n < w) :
    Op.eval .shr t x.toNat n = some (x.sshiftRight n).toNat := by
  rw [Op.eval, if_pos (h ▸ hn), val_signed h s, pat_eq h]; rfl

theorem plain_iff {m : Nat} : plain t m = true ↔ (if t.signed then 2 * m else m) < 2 ^ t.bits := by
  unfold plain; cases t.signed <;> simp
theorem plain_lt {m n : Nat} (h : plain t m = true) (k : n ≤ m) : n < 2 ^ t.bits := by
  rw [plain_iff] at h; split at h <;> omega
theorem plain_val {m n : Nat} (h : plain t m = true) (k : n ≤ m) : t.val n = n := by
  rw [plain_iff] at h
  cases s : t.signed
  · exact Ty.val_unsigned s n
  · rw [s] at h; exact Ty.val_small (by simp at h; omega)
theorem plain_fit {m n : Nat} (h : plain t m = true) (k : n ≤ m) : t.fit n = some n := by
  simp only [Ty.fit, Ty.pat_nat, Nat.mod_eq_of_lt (plain_lt h k), plain_val h k, or_true, ite_true]

theorem lt_ones {a m : Nat} (h : a ≤ m) : a < 2 ^ (m.log2 + 1) := Nat.lt_of_le_of_lt h Nat.lt_log2_self
theorem le_ones {a m : Nat} (h : a < 2 ^ (m.log2 + 1)) : a ≤ ones m := by rw [Nat.pow_succ] at h; unfold ones; omega

theorem tz_find : ∀ (n x : Nat), x ≠ 0 → x < 2 ^ n → (List.range n).find? x.testBit = some (tzAux n x) ∧ tzAux n x < n
  | 0, x, h, k => by omega
  | n + 1, x, h, k => by
    rw [List.range_succ_eq_map, List.find?_cons, Nat.testBit_zero, tzAux]
    by_cases e : x % 2 = 1
    · simp [e]
    · have := tz_find n (x / 2) (by omega) (by rw [Nat.pow_succ] at k; omega)
      have f : x.testBit ∘ Nat.succ = (x / 2).testBit := funext fun i => Nat.testBit_succ x i
      simp only [e, decide_false, ite_false, List.find?_map, f, this.1, Option.map_some]
      exact ⟨by rw [Nat.add_comm], by omega⟩

theorem ctz_bv (h : t.bits = 64) {x : W} (k : x ≠ 0) (b : Nat) (y z : W) :
    Op.eval .ctz t x.toNat b = some (Isa.Op.eval .tzcnt x y z).toNat ∧ (Isa.Op.eval .tzcnt x y z).toNat ≤ 63 := by
  have := tz_find 64 x.toNat (fun e => k (BitVec.eq_of_toNat_eq e)) x.isLt
  simp only [Op.eval, Isa.Op.eval, h, this.1, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

theorem clz_bv (h : t.bits = 64) {x : W} (k : x ≠ 0) (b : Nat) (y z : W) :
    Op.eval .clz t x.toNat b = some (Isa.Op.eval .lzcnt x y z).toNat ∧ (Isa.Op.eval .lzcnt x y z).toNat ≤ 63 := by
  have n0 : x.toNat ≠ 0 := fun e => k (BitVec.eq_of_toNat_eq e)
  have l : x.toNat.log2 < 64 := (Nat.log2_lt n0).2 x.isLt
  simp only [Op.eval, Isa.Op.eval, h, k, ite_false, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨List.find?_range_eq_some.2 ⟨?_, by simp; omega, fun j hj => ?_⟩, by omega⟩
  · rw [show 64 - 1 - (63 - x.toNat.log2) = x.toNat.log2 by omega]; exact Nat.testBit_log2 n0
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

open NistP.Word.C in
theorem pair_bits (f : Bool → Bool → Bool) (g : ∀ {w}, BitVec w → BitVec w → BitVec w)
    (h : ∀ {w} (x y : BitVec w) i, (g x y).getLsbD i = f (x.getLsbD i) (y.getLsbD i)) (a b c d : W) :
    g (Word.C.pair a b) (Word.C.pair c d) = Word.C.pair (g a c) (g b d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [h, pair_bit]
  split <;> rfl

end NistP.Edge.Sym
