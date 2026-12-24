import Refine.MoulinHelped.Proof.Engine.Points
import Moulin.Proof.Majority.Check.Base
import MoulinHelped.Proof.Check.Sized
open Moulin MoulinMajority.Check MoulinHelped
noncomputable section
namespace Refine.Helped.Check
open Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
open MoulinMajority.Check.Chk (through_at through_map)
abbrev Pairs := InnerProduct
variable (P : Plan) (c : Pairs)

def best (products n : ℕ) : ℕ := 2 ^ (((List.range n).argmin fun j => 2 ^ j + ceilDiv products (2 ^ j)).getD 0)
theorem best_one (products : ℕ) : best products 1 = 1 := rfl
theorem best_succ (products : ℕ) {n : ℕ} (hn : 0 < n) : best products (n + 1) =
    if 2 ^ n + ceilDiv products (2 ^ n) < best products n + ceilDiv products (best products n) then 2 ^ n else best products n := by
  unfold best
  rw [List.range_succ, List.argmin_concat]
  cases e : (List.range n).argmin fun j => 2 ^ j + ceilDiv products (2 ^ j) with
  | none => exact absurd (List.argmin_eq_none.1 e) (by simp; omega)
  | some j => simp only [Option.getD_some]; split_ifs <;> rfl
theorem best_le (products n : ℕ) : 0 < best products (n + 1) ∧ best products (n + 1) ≤ 2 ^ n := by
  refine ⟨Nat.two_pow_pos _, ?_⟩
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [best_succ _ n.succ_pos]; split_ifs; exacts [le_rfl, ih.trans (Nat.pow_le_pow_right two_pos n.le_succ)]
theorem best_k1 : best P.products 17 = P.k1 := rfl

theorem second_inj : Set.InjOn P.second.at (range P.k1) := P.second_injOn.mono fun x hx => by
  have := mem_range.1 (mem_coe.1 hx); exact mem_coe.2 (mem_range.2 (by show x < 2 * P.k1 - 1; omega))
variable {c} {y : ℕ → Fp} (hy : ∀ n < P.k1 * P.k2, c.y n = algebraMap Fp Kp (y n))
theorem piece_lt {j n : ℕ} (hj : j < P.k1) (hn : n < P.k2) : j * P.k2 + n < P.k1 * P.k2 := by nlinarith
include hy
theorem second_low {j : ℕ} (hj : j < P.k1) :
    P.second.H c (algebraMap Fp Kp (P.second.at j)) = ∑ n ∈ range P.k2, y (j * P.k2 + n) • c.x (j * P.k2 + n) := by
  refine sum_congr rfl fun n hn => ?_
  have (v : ℕ → Kp) : P.second.ext v (algebraMap Fp Kp (P.second.at j)) n = v (j * P.k2 + n) :=
    through_at (K := Kp) (second_inj P) _ (mem_range.2 hj)
  rw [this, this, Algebra.smul_def, mul_comm]
  exact congrArg (· * _) (hy _ (piece_lt P hj (mem_range.1 hn)))
theorem second_high (e : Fp) (u : Fin 8) : MoulinMajority.Check.coords (P.second.H c (algebraMap Fp Kp e)) u = ∑ n ∈ range P.k2,
    (∑ l ∈ range P.k1, weightAt (range P.k1) P.second.at l e * MoulinMajority.Check.coords (c.x (l * P.k2 + n)) u) *
      ∑ l ∈ range P.k1, weightAt (range P.k1) P.second.at l e * y (l * P.k2 + n) := by
  rw [Fold.H, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun n hn => ?_
  have e2 : P.second.ext c.y (algebraMap Fp Kp e) n =
      algebraMap Fp Kp (∑ l ∈ range P.k1, weightAt (range P.k1) P.second.at l e * y (l * P.k2 + n)) := by
    rw [Fold.ext, ← through_map, map_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [map_mul, Algebra.smul_def]
    exact congrArg (_ * ·) (hy _ (piece_lt P (mem_range.1 hl) (mem_range.1 hn)))
  rw [e2, mul_comm, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Fold.ext, ← through_map]
  unfold through
  rw [map_sum, Finset.sum_apply]
  congr 1
  exact sum_congr rfl fun l _ => by rw [map_smul]; rfl
theorem second_y (r : Kp) {n : ℕ} (hn : n < P.k2) :
    P.second.ext c.y r n = ∑ j ∈ range P.k1, y (j * P.k2 + n) • weightAt (range P.k1) P.second.at j r := by
  show ∑ j ∈ range P.k1, weightAt (range P.k1) P.second.at j r * c.y (j * P.k2 + n) = _
  refine sum_congr rfl fun j hj => ?_
  rw [Algebra.smul_def, mul_comm, hy _ (piece_lt P (mem_range.1 hj) hn)]
omit hy
variable (c) (ρ : ℕ → Kp) (τ : Sums) (r : Kp)
theorem second_z : (P.second.folded c ρ τ r).z =
    weightAt (range (2 * P.k1 - 1)) P.second.at 0 r * (c.z - ∑ m ∈ range (P.k1 - 1), (nth τ m + ρ m)) +
      ∑ m ∈ range (2 * P.k1 - 2), weightAt (range (2 * P.k1 - 1)) P.second.at (m + 1) r * (nth τ m + ρ m) := by
  have := P.k1_pos
  show ∑ a ∈ range (2 * P.k1 - 1), weightAt (range (2 * P.k1 - 1)) P.second.at a r • P.second.opened c ρ τ a = _
  generalize weightAt (K := Kp) (range (2 * P.k1 - 1)) P.second.at = W
  rw [show 2 * P.k1 - 1 = 2 * P.k1 - 2 + 1 by omega, sum_range_succ', add_comm]
  simp [Fold.opened, Plan.second]
theorem fourth_z (h : 0 < P.k2) : (P.fourth.folded c ρ τ r).z =
    weightAt (range (2 * P.k2 + 1)) Nat.cast 0 r * (nth τ 0 + ρ 0) +
      weightAt (range (2 * P.k2 + 1)) Nat.cast 1 r * (c.z - ∑ m ∈ range (P.k2 - 1), (nth τ (m + 1) + ρ (m + 1))) +
      ∑ m ∈ range (2 * P.k2 - 1), weightAt (range (2 * P.k2 + 1)) Nat.cast (m + 2) r * (nth τ (m + 1) + ρ (m + 1)) := by
  show ∑ a ∈ range (2 * (P.k2 + 1) - 1), weightAt (range (2 * (P.k2 + 1) - 1)) Nat.cast a r • P.fourth.opened c ρ τ a = _
  rw [show 2 * (P.k2 + 1) - 1 = 2 * P.k2 + 1 by omega]
  generalize weightAt (K := Kp) (range (2 * P.k2 + 1)) Nat.cast = W
  rw [show 2 * P.k2 + 1 = 2 * P.k2 - 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ']
  simp [Fold.opened, Plan.fourth, sum_Ico_eq_sum_range, add_comm 1]
  ring
theorem fourth_ext (v : ℕ → Kp) : P.fourth.ext v r 0 = ∑ j ∈ range (P.k2 + 1), weightAt (range (P.k2 + 1)) Nat.cast j r * v j := by
  simp [Fold.ext, Plan.fourth, through]
theorem fourth_H : P.fourth.H c r = P.fourth.ext c.x r 0 * P.fourth.ext c.y r 0 := by simp [Fold.H, Plan.fourth]
theorem fourth_low (h : P.k2 < Moulin.P) {e : ℕ} (he : e ≤ P.k2) : P.fourth.H c (algebraMap Fp Kp (e : Fp)) = c.x e * c.y e := by
  have hi : Set.InjOn (Nat.cast : ℕ → Fp) (range (P.k2 + 1)) := fun a ha b hb e => by
    have ha := mem_range.1 (mem_coe.1 ha); have hb := mem_range.1 (mem_coe.1 hb)
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff a b Moulin.P).1 e) (by omega) (by omega)
  have (v : ℕ → Kp) : P.fourth.ext v (algebraMap Fp Kp (e : Fp)) 0 = v e := by
    have := through_at (K := Kp) hi (fun j => v (j * 1 + 0)) (mem_range.2 (Nat.lt_succ_of_le he))
    simpa [Fold.ext, Plan.fourth] using this
  rw [fourth_H, this, this]
theorem fourth_past {e : ℕ} (h : e < Moulin.P) (he : P.k2 < e) (v : ℕ → Kp) : P.fourth.ext v (algebraMap Fp Kp (e : Fp)) 0 =
    ((e.factorial : Fp) * ((e - P.k2 - 1).factorial : Fp)⁻¹) • ofCoords fun u => ∑ j ∈ range (P.k2 + 1),
      MoulinMajority.Check.coords (v j) u * apart (P.k2 + 1) Nat.cast j * (((e - j - 1).factorial : Fp) * ((e - j).factorial : Fp)⁻¹) := by
  rw [fourth_ext]
  apply MoulinMajority.Check.coords.injective
  funext u
  rw [map_smul, LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [weight_past h he (Nat.le_of_lt_succ (mem_range.1 hj)), ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
  ring
end Refine.Helped.Check
