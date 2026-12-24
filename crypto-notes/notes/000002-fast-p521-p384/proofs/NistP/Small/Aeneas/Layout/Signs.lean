import NistP.Small.Aeneas.Layout.Places
/-! # Negation on words -/
namespace NistP.Small.Aeneas.Layout
open Isa (W)

theorem join_nat (a b : W) : ((a &&& 4294967295#64) ||| (b <<< 32)).toNat = a.toNat % 2 ^ 32 + 2 ^ 32 * (b.toNat % 2 ^ 32) := by
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
    show b.toNat * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * (b.toNat % 2 ^ 32) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.add_comm]

/-- Both halves of a word, negated under the mask. -/
def pairs (x s : W) : W := (((x ^^^ s) - s) &&& 4294967295#64) ||| ((((x ^^^ s) >>> 32) - s) <<< 32)

theorem pairs_zero (x : W) : pairs x 0 = x := BitVec.eq_of_toNat_eq (by
  have := x.isLt
  rw [pairs, join_nat]; simp [Nat.shiftRight_eq_div_pow]; omega)

theorem pairs_ones (x : W) : pairs x (.allOnes 64) = Avx2.negated x := BitVec.eq_of_toNat_eq (by
  have := x.isLt
  rw [pairs, join_nat, BitVec.xor_allOnes]
  simp only [Avx2.negated, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega)

/-- The upper half may be shifted first. -/
theorem shifted (x : W) : (((x >>> 32) ^^^ .allOnes 64) - .allOnes 64) <<< 32 = (((x ^^^ .allOnes 64) >>> 32) - .allOnes 64) <<< 32 := BitVec.eq_of_toNat_eq (by
  have := x.isLt
  rw [BitVec.xor_allOnes, BitVec.xor_allOnes]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega)

theorem less (x b : W) : (x ^^^ .allOnes 64) + ((b + 1) &&& .allOnes 64) = b - x := by
  rw [BitVec.xor_allOnes, BitVec.and_allOnes, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm (~~~x)]; rfl

theorem wsum_less : ∀ (a : List ℕ) (b l : List W) (m : List ℕ), l.length = m.length → m.length = b.length → (∀ e ∈ l.zip m, e.1.toNat ≤ e.2) → (∀ e ∈ m.zip b, e.1 ≤ e.2.toNat) →
    wsum a (List.zipWith (· - ·) b l) + wsum a l = wsum a b ∧ ∀ m' : List ℕ, (∀ e ∈ b.zip m', e.1.toNat ≤ e.2) → ∀ e ∈ (List.zipWith (· - ·) b l).zip m', e.1.toNat ≤ e.2
  | a, [], [], _, _, _, _, _ => by simp [wsum]
  | _, [], _ :: _, _, h1, h2, _, _ | _, _ :: _, [], _, h1, h2, _, _ => by cases h1.trans h2
  | a, y :: b, x :: l, k :: m, h1, h2, h3, h4 => by
    simp only [List.zip_cons_cons, List.forall_mem_cons, List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3 h4
    have s : (y - x).toNat + x.toNat = y.toNat := by have := y.isLt; rw [BitVec.toNat_sub]; omega
    refine ⟨?_, fun m' => ?_⟩
    · cases a with
      | nil => simp [wsum]
      | cons c a =>
        have := (wsum_less a b l m h1 h2 h3.2 h4.2).1
        simp only [wsum, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
        rw [← s, ← this]; ring
    · cases m' with
      | nil => simp
      | cons k' m' =>
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.forall_mem_cons]
        exact fun h => ⟨by omega, (wsum_less [] b l m h1 h2 h3.2 h4.2).2 m' h.2⟩

/-- b is a multiple of p, above the limbs of class 0 and within class 1. -/
def Bias (p : ℕ) (cls : ℕ → Class) (b : List W) : Prop :=
  (cls 0).at' = (cls 1).at' ∧ (cls 1).below = none ∧ (cls 0).most.length = b.length ∧ (cls 1).most.length = b.length ∧
    (∀ e ∈ (cls 0).most.zip b, e.1 ≤ e.2.toNat) ∧ (∀ e ∈ b.zip (cls 1).most, e.1.toNat ≤ e.2) ∧ wsum (cls 1).at' b % p = 0
instance (p cls b) : Decidable (Bias p cls b) := by unfold Bias; infer_instance

theorem Bias.negates {p cls place b} (h : Bias p cls b) {l v} (r : (limbFormat p cls place).rep 0 l v) : (limbFormat p cls place).rep 1 (List.zipWith (· - ·) b l) (-v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨⟨r1, r2, -⟩, r4⟩ := r
  obtain ⟨s, t⟩ := wsum_less (cls 1).at' b l _ r1 h3 r2 h5
  refine ⟨⟨by simp; omega, t _ h6, by simp [h2]⟩, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← r4, h1, ← Nat.cast_add, s]
  exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero h7)

end NistP.Small.Aeneas.Layout
