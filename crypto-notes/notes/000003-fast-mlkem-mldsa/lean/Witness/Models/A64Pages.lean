import Isa.Run
import Mathlib.Tactic.Linarith
/-!
# The doubling multiplications as Arm's manual defines them

The model defines `sqdmulh` and `sqrdmulh` so that no word overflows.  This is proved equal to
`SignedSatQ(RShr(2 * element1 * element2, esize, round), esize)`.
-/
namespace PQ.Models
open Isa Isa.Core Isa.X86 Isa.A64

def RShr (v : Int) (shift : Nat) (round : Bool) : Int := (if round then v + 2 ^ (shift - 1) else v) / 2 ^ shift

def SignedSat (v : Int) (n : Nat) : Int := if v > 2 ^ (n - 1) - 1 then 2 ^ (n - 1) - 1 else if v < -2 ^ (n - 1) then -2 ^ (n - 1) else v

theorem product_range {x y m : Int} (h1 : -m ≤ x) (h2 : x < m) (h3 : -m ≤ y) (h4 : y < m) :
    -(m * m) < x * y ∧ ((x = -m ∧ y = -m) ∨ x * y ≤ m * m - m) := by
  refine ⟨by nlinarith, ?_⟩
  by_cases hx : x = -m
  · by_cases hy : y = -m
    · exact .inl ⟨hx, hy⟩
    · right; subst hx; have : -m + 1 ≤ y := by omega
      nlinarith
  · right; have : -m + 1 ≤ x := by omega
    rcases le_total 0 x with a | a <;> rcases le_total 0 y with b | b <;> nlinarith

theorem toInt_small {z : Int} (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) : (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem doubling_words (r w : Nat) (hw : w = 16 ∨ w = 32) (hr : r = 0 ∨ r = 2 ^ (w - 2)) (a b : W) (ha : a.toNat < 2 ^ w) (hb : b.toNat < 2 ^ w) :
    (if b.toNat = 2 ^ (w - 1) ∧ a.toNat = 2 ^ (w - 1) then BitVec.ofNat 64 (2 ^ (w - 1) - 1) else
      (BitVec.ofInt 64 (a.sval w) * BitVec.ofInt 64 (b.sval w) + BitVec.ofNat 64 r).sshiftRight (w - 1)).toInt =
      SignedSat ((2 * a.sval w * b.sval w + 2 * r) / 2 ^ w) w := by
  have range : ∀ x : W, x.toNat < 2 ^ w → -2 ^ (w - 1) ≤ x.sval w ∧ x.sval w < 2 ^ (w - 1) ∧ (x.toNat = 2 ^ (w - 1) ↔ x.sval w = -2 ^ (w - 1)) := by
    intro x hx; rcases hw with rfl | rfl <;> simp only [W.sval] <;> split <;> omega
  obtain ⟨a1, a2, a3⟩ := range a ha
  obtain ⟨b1, b2, b3⟩ := range b hb
  obtain ⟨r1, r2⟩ := product_range a1 a2 b1 b2
  rw [← BitVec.ofInt_mul, ← BitVec.ofInt_natCast 64 r, ← BitVec.ofInt_add, Int.mul_assoc]
  split
  · rename_i e
    rw [b3.1 e.1, a3.1 e.2]
    rcases hw with rfl | rfl <;> rcases hr with rfl | rfl <;> decide
  · rename_i e
    have r3 := r2.resolve_left fun z => e ⟨b3.2 z.2, a3.2 z.1⟩
    clear a1 a2 a3 b1 b2 b3 r2 e range
    generalize a.sval w * b.sval w = p at *
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rcases hw with rfl | rfl <;> rcases hr with rfl | rfl <;> rw [toInt_small (by omega) (by omega)] <;> unfold SignedSat <;>
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> omega

/-- An element of sqdmulh or sqrdmulh, before truncation to `w` bits. -/
theorem doubling (round : Bool) (w : Nat) (hw : w = 16 ∨ w = 32) (a b : W) (ha : a.toNat < 2 ^ w) (hb : b.toNat < 2 ^ w)
    (sym nx reg ld) : ((v3narrow (if round then .sqrdmulh else .sqdmulh) w (.c a) (.c b)).map fun e => (e.eval sym nx reg ld).toInt) =
      some (SignedSat (RShr (2 * a.sval w * b.sval w) w round) w) := by
  have h := doubling_words (if round then 2 ^ (w - 2) else 0) w hw (by cases round <;> simp) a b ha hb
  have flag : ∀ (x c u v : W), Op.eval .mux (Op.eval .eqz (x ^^^ c) 0 0) u v = if x.toNat = c.toNat then u else v := by
    intro x c u v
    by_cases e : x = c
    · subst e; simp [Op.eval, W.ofBool]
    · simp [Op.eval, W.ofBool, e, BitVec.toNat_inj]
  have e : ∀ (p q : Prop) [Decidable p] [Decidable q] (u v : W), (if p then (if q then u else v) else v) = if p ∧ q then u else v := by
    intro p q _ _ u v; by_cases p <;> by_cases q <;> simp [*]
  rcases hw with rfl | rfl <;> cases round <;>
    simp only [v3narrow, unlessLeast, doubledHigh, E.mux, E.op1, E.op2, E.xor, E.add, E.nat, E.c, E.sext, RShr, E.eval, Src.eval,
      Bool.false_eq_true, Nat.reduceLT, Nat.reduceBEq, ite_true, ite_false, Option.map_some, Option.some.injEq, show ∀ x y z, Op.eval .xor x y z = x ^^^ y from fun _ _ _ => rfl, flag, e] <;>
    simpa [Op.eval] using h

end PQ.Models
