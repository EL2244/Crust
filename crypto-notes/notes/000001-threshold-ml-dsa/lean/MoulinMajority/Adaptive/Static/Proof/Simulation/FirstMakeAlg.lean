-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FirstMakeAlg`.
import MoulinMajority.Adaptive.Static.Proof.KeyConsistency.Test
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstMakeLaw
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeLin
open Common Moulin Moulin.Proof
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable (W : Weights) (A : Mat) (c : Proof.Class) (s : Pair) (qm : Proof.Quotient) (ω : Omega) {m m' : Vals}

def moveOf (W : Weights) (s1 : Vec 5 ℤ) : Vals := fun k => (if k < 1280 then nth s1 k else -nth (weigh W s1) (k - 1280) : ℤ)
def mbOf (x : Vals) : Vals := fun k => ((x (1280 + k)).1, (x k).2)
theorem tz_congr {o o' : OutputShares} (h1 : o .key = o' .key) (h2 : o .quotient = o' .quotient) : publicVectorShares A o = publicVectorShares A o' := by
  simp only [publicVectorShares, h1, h2]
theorem moved_congr {o o' : OutputShares} (h1 : o .key = o' .key) (h2 : o .tieMask = o' .tieMask) : movedValues o = movedValues o' := by
  unfold movedValues; rw [h1, h2]
theorem tz_mid (k : Fin (6 * 256)) : (publicVectorShares A (midKey c.row s qm ω m) k).1 = opened A s qm k :=
  (congrArg (· k |>.1) (tz_congr A rfl rfl)).trans (tzOf_eq c A s qm k)
theorem q_unit : (q : Fp) * (q : Fp)⁻¹ = 1 :=
  mul_inv_cancel₀ fun h => absurd ((ZMod.natCast_eq_zero_iff q Moulin.P).1 h) (by decide)
theorem tz_sim (b) (Tz : Vec 6 Fp) (k : Fin (6 * 256)) : (publicVectorShares A (simKey b Tz ω m) k).1 = Tz k := by
  have h : simKey b Tz ω m .key = 0 := rfl
  have h' : simKey b Tz ω m .quotient = ofP ((q : Fp)⁻¹ • nth Tz) := rfl
  simp only [publicVectorShares, h, h', ofP, nth_fin, both, Pi.zero_apply, Prod.fst_zero, ringMul, mul_zero, sum_const_zero, zero_add,
    Pi.smul_apply, smul_eq_mul, ← mul_assoc, q_unit, one_mul]
def keySecret (W : Weights) (r : Row) (s : Pair) (o : OutputShares) : Prop := o .seedCoin = 0 ∧ o .testBits = 0 ∧ o .key = cut (2944, 0) (keyAndGram r s) ∧
  o .tieMask = cut (21, 1301) (mbOf (moveOf W s.1))
theorem secret_of (h : m - m' = cut (21, 1301) (mbOf (moveOf W s.1))) (Tz) :
    keySecret W c.row s (midKey c.row s qm ω m - simKey (bits c.row s) Tz ω m') :=
  ⟨sub_self _, sub_self _, sub_zero _, h⟩
theorem tz_secret : cut (1536, 0) (publicVectorShares A (midKey c.row s qm ω m - simKey (bits c.row s) (opened A s qm) ω m')) = 0 := by
  rw [(lin_tzPoints A).map_sub]
  funext k
  refine Prod.ext ?_ (by simp only [cut, Nat.not_lt_zero, if_false, Pi.zero_apply, Prod.snd_zero])
  show (if k < 1536 then _ else 0) = 0
  split_ifs with h
  · exact sub_eq_zero.2 ((tz_mid A c s qm ω ⟨k, h⟩).trans (tz_sim A ω _ _ ⟨k, h⟩).symm)
  · rfl
variable {W s} {r : Row} {o : OutputShares}
theorem plain_low {k : ℕ} (h : k < 1280) : keyAndGram r s k = moveOf W s.1 k := by
  simp only [keyAndGram, cut, moveOf, flat, h, show k < 2944 by omega, show k < 2816 by omega, if_true]
theorem keySecret.moved (h : keySecret W r s o) : movedValues o = cut (1301, 1301) (moveOf W s.1) := by
  obtain ⟨-, -, h1, h2⟩ := h
  funext k
  refine Prod.ext ?_ (by rw [movedValues, h2]; rfl)
  simp only [movedValues, cat, h1, h2, cut, mbOf]
  by_cases a : k < 1280
  · rw [if_pos a, if_pos (by omega), if_pos (by omega), plain_low (W := W) a]
  · rw [if_neg a, show 1280 + (k - 1280) = k by omega]
    exact if_congr (by omega) rfl rfl
theorem rows_move : rowsOn W (cut (1301, 1301) (moveOf W s.1)) = 0 := by
  have e (k : ℕ) (h : k < 1301) : cut (1301, 1301) (moveOf W s.1) k = moveOf W s.1 k := by simp only [cut, h, if_true]
  have z (l : ℕ) (h : l < 21) : ∑ k : Fin (5 * 256), (((W (.ofNat 21 l) k).val : ℤ) - 128) • cut (1301, 1301) (moveOf W s.1) k +
      cut (1301, 1301) (moveOf W s.1) (1280 + l) = 0 := by
    rw [e _ (by omega), sum_congr rfl fun k _ => by rw [e k (by have := k.2; omega), moveOf, if_pos k.2, nth_fin], moveOf,
      if_neg (by omega), Nat.add_sub_cancel_left, nth_eq, dif_pos h, show Fin.ofNat 21 l = ⟨l, h⟩ from Fin.ext (Nat.mod_eq_of_lt h),
      weigh, Int.cast_neg, Int.cast_sum, add_neg_eq_zero]
    exact sum_congr rfl fun k _ => by rw [zsmul_eq_mul, Int.cast_mul]
  funext l
  unfold rowsOn cut
  split_ifs with h
  · exact congrArg (fun x : Twin => (x.1, x.2)) (z l h)
  · rfl
theorem keySecret.more (h : keySecret W r s o) : keyMore W o = 0 := by rw [keyMore, h.2.1, h.moved, rows_move, cat_zero]
theorem keySecret.store (h : keySecret W r s o) (z : Twin) :
    cut (2944, 1280) (fun n => (((z • o) .key n).1, ((z • o) .tieMask n).2)) = z • keyAndGram r s := by
  obtain ⟨-, -, h1, h2⟩ := h
  funext k
  refine Prod.ext ?_ ?_
  · show (if k < 2944 then z.1 * (o .key k).1 else 0) = z.1 * (keyAndGram r s k).1
    rw [h1]
    split_ifs with a
    · exact congrArg _ (if_pos a)
    · exact (mul_zero _).symm.trans (congrArg _ (if_neg a).symm)
  · show (if k < 1280 then z.2 * (o .tieMask k).2 else 0) = z.2 * (keyAndGram r s k).2
    rw [h2]
    split_ifs with a
    · rw [plain_low (W := W) a]; exact congrArg _ (if_pos (by omega))
    · exact (mul_zero _).symm.trans (congrArg _ (if_neg a).symm)
theorem wide_less (wm : Vec 5 ℤ) {wb : Fin 21 → ℤ} : (fun i => ((joined (5 * 256) (nth wm) (nth wb) i : ℤ) : Twin)) -
    simWide (s.1 - wm) (weigh W s.1 + wb) = moveOf W s.1 := by
  funext k
  rw [Pi.sub_apply, simWide, moveOf, ← Int.cast_sub, joined]
  refine congrArg _ ?_
  by_cases a : k < 1280
  · rw [if_pos a, if_pos a, if_pos a, nth_eq, nth_eq, nth_eq, dif_pos a, dif_pos a, dif_pos a, Pi.sub_apply]; ring
  · rw [if_neg a, if_neg a, if_neg a, nth_eq, nth_eq, nth_eq]
    split_ifs
    · rw [Pi.add_apply]; ring
    · rfl
theorem toNat_one {b : Bool} (h : (b.toNat : Fp) = 1) : b = true := by
  cases b
  · exact absurd h (by rw [Bool.toNat_false, Nat.cast_zero]; exact zero_ne_one)
  · rfl
end MoulinMajority.Adaptive.Up
