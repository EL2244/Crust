import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import NistP.Inversion.Tree

/-!
# The word arithmetic of `Tree.lean` agrees with the integers (modulo `2^64` for the cut numbers)
-/
namespace NistP.Inversion.Tree
open Int64 (ofInt)

theorem toInt_ofInt {v : Int} (h : v.natAbs < 2 ^ 63) : (ofInt v).toInt = v :=
  Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem toInt_shift (x : Int64) {n : Nat} (h : n < 64) : (x >>> n.toInt64).toInt = x.toInt / 2 ^ n := by
  have e : ∀ n < 64, ((Nat.toInt64 n).toBitVec.smod 64).toNat = n := by decide
  rw [← Int64.toInt_toBitVec, Int64.toBitVec_shiftRight, BitVec.sshiftRight_eq', e n h, BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow, Int64.toInt_toBitVec]
  push_cast; rfl

private theorem shift32 {v : Int} (h : v.natAbs < 2 ^ 63) : ofInt v >>> 32 = ofInt (v / 4294967296) := by
  rw [← Int64.toInt_inj, toInt_ofInt (v := v / 4294967296) (by omega)]
  have := toInt_shift (ofInt v) (n := 32) (by decide)
  rw [toInt_ofInt h] at this
  exact this

private theorem low32 (v : Int) : ofInt v - ofInt (v / 4294967296) * 4294967296 = ofInt (v % 4294967296) := by
  rw [show (4294967296 : Int64) = ofInt 4294967296 from rfl, ← Int64.ofInt_mul, ← Int64.ofInt_sub]
  congr 1; omega

theorem cross_eq (a b c d : Int) : cross a b c d = (a * d - b * c).natAbs := by
  unfold cross
  split
  · rename_i h
    simp only [short, Bool.and_eq_true, decide_eq_true_eq] at h
    have m : ∀ x y : Int, x.natAbs ≤ 2147483647 → y.natAbs ≤ 2147483647 → (x * y).natAbs ≤ 2147483647 * 2147483647 :=
      fun x y hx hy => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
    have h1 := m a d (by omega) (by omega)
    have h2 := m b c (by omega) (by omega)
    simp only [← Int64.ofInt_mul, ← Int64.ofInt_sub, ← Int64.ofInt_neg]
    generalize a * d = x at *
    generalize b * c = y at *
    have e := toInt_ofInt (v := x - y) (by omega)
    have e' := toInt_ofInt (v := -(x - y)) (by omega)
    split
    · rename_i p
      rw [Int64.toNat_toUInt64_of_le p, ← Int64.toNat_toInt, e]
      rw [Int64.le_iff_toInt_le, e, Int64.toInt_zero] at p
      omega
    · rename_i p
      rw [Int64.le_iff_toInt_le, e, Int64.toInt_zero] at p
      rw [Int64.toNat_toUInt64_of_le (by rw [Int64.le_iff_toInt_le, e', Int64.toInt_zero]; omega), ← Int64.toNat_toInt, e']
      omega
  · rfl

/-- Low limbs lie in `[0, 2^32)`, top limbs in `[-2^32, 2^32]`. -/
def Limbs.Ok : Limbs → Prop
  | top a b => a.toInt.natAbs ≤ 2 ^ 32 ∧ b.toInt.natAbs ≤ 2 ^ 32
  | cons a b l => (0 ≤ a.toInt ∧ a.toInt < 2 ^ 32) ∧ (0 ≤ b.toInt ∧ b.toInt < 2 ^ 32) ∧ l.Ok

private theorem row_le {p q f g : Int} (h : p.natAbs + q.natAbs ≤ 2 ^ 29) (hf : f.natAbs ≤ 2 ^ 32)
    (hg : g.natAbs ≤ 2 ^ 32) : (p * f + q * g).natAbs ≤ 2 ^ 61 := by
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have := Nat.mul_le_mul_left p.natAbs hf
  have := Nat.mul_le_mul_left q.natAbs hg
  omega

private theorem row_eq (p q c : Int) (f g : Int64) :
    ofInt p * f + ofInt q * g + ofInt c = ofInt (p * f.toInt + q * g.toInt + c) := by
  simp only [Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_toInt]

private theorem mul_spec {p q r s : Int} (h1 : p.natAbs + q.natAbs ≤ 2 ^ 29) (h2 : r.natAbs + s.natAbs ≤ 2 ^ 29) :
    ∀ (l : Limbs) (c d : Int), l.Ok → c.natAbs ≤ 2 ^ 30 → d.natAbs ≤ 2 ^ 30 →
      (l.mul (ofInt p) (ofInt q) (ofInt r) (ofInt s) (ofInt c) (ofInt d)).Ok ∧
      (l.mul (ofInt p) (ofInt q) (ofInt r) (ofInt s) (ofInt c) (ofInt d)).f = p * l.f + q * l.g + c ∧
      (l.mul (ofInt p) (ofInt q) (ofInt r) (ofInt s) (ofInt c) (ofInt d)).g = r * l.f + s * l.g + d
  | .cons f g l, c, d, h, hc, hd => by
    have a := row_le (f := f.toInt) (g := g.toInt) h1 (by have := h.1; omega) (by have := h.2.1; omega)
    have b := row_le (f := f.toInt) (g := g.toInt) h2 (by have := h.1; omega) (by have := h.2.1; omega)
    simp only [Limbs.mul, row_eq, Limbs.f, Limbs.g, Limbs.Ok]
    obtain ⟨A, hA⟩ : ∃ A, p * f.toInt + q * g.toInt + c = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, r * f.toInt + s * g.toInt + d = B := ⟨_, rfl⟩
    rw [hA, hB, shift32 (by omega), shift32 (by omega), low32, low32, toInt_ofInt (by omega), toInt_ofInt (by omega)]
    obtain ⟨i1, i2, i3⟩ := mul_spec h1 h2 l (A / 4294967296) (B / 4294967296) h.2.2 (by omega) (by omega)
    refine ⟨⟨by omega, by omega, i1⟩, ?_, ?_⟩
    · rw [i2]; have := Int.emod_add_mul_ediv A 4294967296; linarith
    · rw [i3]; have := Int.emod_add_mul_ediv B 4294967296; linarith
  | .top f g, c, d, h, hc, hd => by
    have a := row_le h1 h.1 h.2
    have b := row_le h2 h.1 h.2
    simp only [Limbs.mul, row_eq, Limbs.f, Limbs.g]
    obtain ⟨A, hA⟩ : ∃ A, p * f.toInt + q * g.toInt + c = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, r * f.toInt + s * g.toInt + d = B := ⟨_, rfl⟩
    have eA := toInt_ofInt (v := A) (by omega)
    have eB := toInt_ofInt (v := B) (by omega)
    rw [hA, hB]
    split
    · rename_i hs
      have u : (-2147483648 : Int64).toInt = -2147483648 := rfl
      have v : (2147483648 : Int64).toInt = 2147483648 := rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le] at hs
      simp only [Limbs.Ok, Limbs.f, Limbs.g]
      omega
    · rw [shift32 (by omega), shift32 (by omega), low32, low32]
      simp only [Limbs.Ok, Limbs.f, Limbs.g]
      rw [toInt_ofInt (by omega), toInt_ofInt (by omega), toInt_ofInt (by omega), toInt_ofInt (by omega)]
      omega

theorem apply_spec {p q r s : Int} (h : p.natAbs + q.natAbs + r.natAbs + s.natAbs ≤ 2 ^ 29) {l : Limbs} (hl : l.Ok) :
    (l.apply (ofInt (p + 4294967296 * q)) (ofInt (r + 4294967296 * s))).Ok ∧
    (l.apply (ofInt (p + 4294967296 * q)) (ofInt (r + 4294967296 * s))).f = p * l.f + q * l.g ∧
    (l.apply (ofInt (p + 4294967296 * q)) (ofInt (r + 4294967296 * s))).g = r * l.f + s * l.g := by
  have hi : ∀ p q : Int, p.natAbs + q.natAbs ≤ 2 ^ 29 →
      (ofInt (p + 4294967296 * q) + 2147483648) >>> 32 = ofInt q := fun p q h => by
    rw [show (2147483648 : Int64) = ofInt 2147483648 from rfl, ← Int64.ofInt_add, shift32 (by omega)]
    congr 1; omega
  have lo : ∀ p q : Int, ofInt (p + 4294967296 * q) - ofInt q * 4294967296 = ofInt p := fun p q => by
    rw [show (4294967296 : Int64) = ofInt 4294967296 from rfl, ← Int64.ofInt_mul, ← Int64.ofInt_sub]
    congr 1; omega
  simp only [Limbs.apply]
  rw [hi p q (by omega), hi r s (by omega), lo, lo]
  simpa using mul_spec (p := p) (q := q) (r := r) (s := s) (by omega) (by omega) l 0 0 hl (by decide) (by decide)

private theorem wordF_eq : ∀ l : Limbs, l.wordF = ofInt l.f
  | .top a _ => (Int64.ofInt_toInt a).symm
  | .cons a _ l => by
    rw [Limbs.wordF, wordF_eq l, Limbs.f, Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_toInt]; rfl

private theorem wordG_eq : ∀ l : Limbs, l.wordG = ofInt l.g
  | .top _ b => (Int64.ofInt_toInt b).symm
  | .cons _ b l => by
    rw [Limbs.wordG, wordG_eq l, Limbs.g, Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_toInt]; rfl

private theorem cut_zero {r : Nat} (hr : r < 32) (a : Int64) (F : Int) :
    a >>> r.toInt64 + Int64.ofNat (2 ^ (32 - r)) * ofInt F = ofInt ((a.toInt + 4294967296 * F) / 2 ^ (32 * 0 + r)) := by
  have e : (4294967296 : Int) = 2 ^ r * (2 ^ (32 - r) : Nat) := by
    push_cast; rw [← pow_add, show r + (32 - r) = 32 by omega]; rfl
  rw [e, mul_assoc, Nat.mul_zero, Nat.zero_add, Int.add_mul_ediv_left _ _ (by positivity), Int64.ofInt_add,
    Int64.ofInt_mul, ← toInt_shift a (by omega), Int64.ofInt_toInt, Int64.ofInt_eq_ofNat]

private theorem cut_succ {a : Int} (h : 0 ≤ a ∧ a < 2 ^ 32) (F : Int) (j r : Nat) :
    (a + 4294967296 * F) / 2 ^ (32 * (j + 1) + r) = F / 2 ^ (32 * j + r) := by
  rw [show 32 * (j + 1) + r = 32 + (32 * j + r) by omega, pow_add, ← Int.ediv_ediv_of_nonneg (by positivity)]
  congr 1; omega

theorem cutF_eq {r : Nat} (hr : r < 32) : ∀ (j : Nat) (l : Limbs), l.Ok →
    l.cutF r (.ofNat (2 ^ (32 - r))) j = ofInt (l.f / 2 ^ (32 * j + r))
  | _, .top _ _, _ => by rw [Limbs.cutF]; rfl
  | 0, .cons a _ l, _ => by rw [Limbs.cutF, wordF_eq, cut_zero hr]; rfl
  | j + 1, .cons a _ l, h => by rw [Limbs.cutF, cutF_eq hr j l h.2.2, Limbs.f, cut_succ h.1]

theorem cutG_eq {r : Nat} (hr : r < 32) : ∀ (j : Nat) (l : Limbs), l.Ok →
    l.cutG r (.ofNat (2 ^ (32 - r))) j = ofInt (l.g / 2 ^ (32 * j + r))
  | _, .top _ _, _ => by rw [Limbs.cutG]; rfl
  | 0, .cons _ b l, _ => by rw [Limbs.cutG, wordG_eq, cut_zero hr]; rfl
  | j + 1, .cons _ b l, h => by rw [Limbs.cutG, cutG_eq hr j l h.2.2, Limbs.g, cut_succ h.2.1]

/-- The unsigned comparison lets values within the bound pass. -/
theorem within {v : Int} {c : Nat} (hc : c < 2 ^ 62) (h : v.natAbs ≤ c) :
    (ofInt v + .ofNat c).toUInt64 ≤ (Int64.ofNat c + .ofNat c).toUInt64 := by
  rw [← Int64.ofInt_eq_ofNat, ← Int64.ofInt_add, ← Int64.ofInt_add]
  refine Int64.toUInt64_le ?_ ?_ <;> rw [Int64.le_iff_toInt_le]
  · rw [toInt_ofInt (v := v + c) (by omega), Int64.toInt_zero]; omega
  · rw [toInt_ofInt (by omega), toInt_ofInt (by omega)]; omega

end NistP.Inversion.Tree
