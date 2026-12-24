import Aggregate.Flat.Proof.RingField
import Aggregate.Inner.Statement.Equations

/-! # Sums over rows and entries, and the segments of a slot -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Iop Aggregate.Iop.Inner
open Aggregate.Circuit.Compact (W)

theorem sum_split {M : Type} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (a * b), f i = ∑ h ∈ range b, ∑ l ∈ range a, f (l + a * h) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp only [add_comm]

theorem eqZ_cat {R : Type} [CommRing R] (a b : ℕ) (p p' : ℕ → R) {l : ℕ} (h : ℕ) (hl : l < 2 ^ a) :
    eqZ (a + b) (cat a p p') (l + 2 ^ a * h) = eqZ a p l * eqZ b p' h := by
  unfold eqZ
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [add_comm, Nat.testBit_two_pow_mul_add _ hl, if_pos hk, cat, if_pos hk]
  · refine prod_congr rfl fun k _ => ?_
    rw [add_comm l, Nat.testBit_two_pow_mul_add _ hl, if_neg (show ¬ a + k < a by omega), cat,
      if_neg (show ¬ a + k < a by omega), Nat.add_sub_cancel_left]

theorem cat_self {A : Type} (a : ℕ) (p : ℕ → A) : cat a p (fun k => p (a + k)) = p := funext fun k => by
  unfold cat
  split_ifs with h
  · rfl
  · exact congrArg p (Nat.add_sub_cancel' (not_lt.1 h))

theorem eqZ_two {R : Type} [CommRing R] (a b : ℕ) (p : ℕ → R) {l : ℕ} (h : ℕ) (hl : l < 2 ^ a) :
    eqZ (a + b) p (l + 2 ^ a * h) = eqZ a p l * eqZ b (fun k => p (a + k)) h := by
  conv_lhs => rw [← cat_self a p]
  exact eqZ_cat a b _ _ h hl

/-- The value of segment `m` at coefficient `u`. -/
def seg (L : ℕ → W) (m u : ℕ) : ℤ :=
  if m < 5 then Decode.Z L m u else if m = 5 then Decode.plane L 250 u + 8380416 * Decode.plane L 251 u else Decode.yv L (m - 6) u

namespace Pub
variable (P : Pub)
/-- The slots in the groups that hold a signer. -/
def used : ℕ := 2 ^ (P.r - 4) * ((P.s + 2 ^ (P.r - 4) - 1) / 2 ^ (P.r - 4))

theorem le_used : P.s ≤ P.used := by
  have : 0 < 2 ^ (P.r - 4) := by positivity
  have := Nat.div_add_mod (P.s + 2 ^ (P.r - 4) - 1) (2 ^ (P.r - 4))
  have := Nat.mod_lt (P.s + 2 ^ (P.r - 4) - 1) ‹0 < _›
  unfold used; omega

end Pub

end Aggregate.Flat
