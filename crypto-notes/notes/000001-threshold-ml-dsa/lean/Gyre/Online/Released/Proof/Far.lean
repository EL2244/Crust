import Gyre.Online.Released.Statement
import Common.Tools.Mean
import Common.Tools.Norm
import Common.Tools.Ring
/-! # A uniform vector lies far from the lattice -/
noncomputable section
namespace Gyre.Online.Released
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem ratio_le {n k c : ℕ} (h : 2 ^ n * 2 ^ k ≤ c) : ((2 ^ n : ℕ) : ℝ≥0∞) / c ≤ 2⁻¹ ^ k := by
  have hc : c ≠ 0 := by rintro rfl; simp at h
  rw [← ENNReal.inv_pow, ENNReal.div_le_iff (by simpa using hc) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast h
theorem card_vec (n : ℕ) (S : Type) [Fintype S] : Fintype.card (Vec n S) = Fintype.card S ^ (n * 256) := by
  rw [Fintype.card_fun, Fintype.card_fin]
theorem card_pairs {a b n : ℕ} (h : a * (5 * 256) + b * (6 * 256) = n) :
    Fintype.card (Vec 5 (Fin (2 ^ a)) × Vec 6 (Fin (2 ^ b))) = 2 ^ n := by
  rw [Fintype.card_prod, card_vec, card_vec, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add, h]
theorem pow_big {n k m c : ℕ} (hc : 2 ^ 22 ≤ c) (h : n + k ≤ 22 * m) : 2 ^ n * 2 ^ k ≤ c ^ m :=
  calc 2 ^ n * 2 ^ k = 2 ^ (n + k) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (22 * m) := Nat.pow_le_pow_right (by omega) h
    _ = (2 ^ 22) ^ m := pow_mul _ _ _
    _ ≤ c ^ m := Nat.pow_le_pow_left hc _
theorem card_big {n k r : ℕ} (h : n + k ≤ 22 * (r * 256)) : 2 ^ n * 2 ^ k ≤ Fintype.card (Vec r Fq) :=
  (pow_big ((show 2 ^ 22 ≤ q by unfold q; omega).trans_eq (ZMod.card q).symm) h).trans_eq (card_vec r Fq).symm
theorem back {x : Fq} {B : ℕ} (h : x.valMinAbs.natAbs ≤ B) : (((x.valMinAbs + B).toNat : ℕ) : Fq) - B = x := by
  have : (((x.valMinAbs + B).toNat : ℕ) : ℤ) = x.valMinAbs + B := by omega
  rw [← Int.cast_natCast, this]; simp

theorem far_of (A : Mat) (e : Vec 6 Fq) {n k : ℕ} (h1 : 10 * (5 * 256) + 5 * (6 * 256) = n) (h2 : n + k ≤ 22 * (6 * 256)) :
    mean (unif (Vec 6 Fq)) (fun b => ind (∃ x, Near A (b + e) x)) ≤ 2⁻¹ ^ k := by
  let g (y : Vec 5 (Fin (2 ^ 10)) × Vec 6 (Fin (2 ^ 5))) : Vec 6 Fq :=
    A.app (fun i => ((y.1 i).val : Fq) - (288 : ℕ)) - (fun k => ((y.2 k).val : Fq) - (9 : ℕ)) - e
  have sub : {b | ∃ x, Near A (b + e) x} ⊆ g '' Set.univ := by
    rintro b ⟨x, h1, h2⟩
    have a1 (i) : (x i).valMinAbs.natAbs ≤ 288 := size_le_iff.1 h1 i
    have a2 (k) : ((A.app x - (b + e)) k).valMinAbs.natAbs ≤ 9 := size_le_iff.1 h2 k
    refine ⟨(fun i => ⟨((x i).valMinAbs + (288 : ℕ)).toNat, by have := a1 i; omega⟩,
      fun k => ⟨(((A.app x - (b + e)) k).valMinAbs + (9 : ℕ)).toNat, by have := a2 k; omega⟩), trivial, ?_⟩
    have c1 := funext fun i => back (a1 i)
    have c2 := funext fun k => back (a2 k)
    dsimp only [g]
    rw [c1, c2]
    change A.app x - (A.app x - (b + e)) - e = b
    abel
  have card : {b | ∃ x, Near A (b + e) x}.encard ≤ (2 ^ n : ℕ) := by
    refine (Set.encard_le_encard sub).trans ((Set.encard_image_le _ _).trans_eq ?_)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, card_pairs h1]
  exact (mean_unif_set _ _ card).trans (ratio_le (card_big h2))
theorem far (A : Mat) (e : Vec 6 Fq) : mean (unif (Vec 6 Fq)) (fun b => ind (∃ x, Near A (b + e) x)) ≤ 2⁻¹ ^ 13000 :=
  far_of A e (n := 20480) (by omega) (by omega)
end Gyre.Online.Released
