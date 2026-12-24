import Graupel.Proof.NoiseSplitNear
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel.RingOk (X)

def dbl (φ : Auto) : RingSk →+ RingSk := .id RingSk + (φ : RingSk →+ RingSk)
theorem dbl_apply (φ : Auto) (x : RingSk) : dbl φ x = x + φ x := rfl
def odds (i : ℕ) : RingSk →+ RingSk := (AddMonoidHom.mulLeft (back (2 ^ i))).comp (.id RingSk - ((rs (6 - i)).map : RingSk →+ RingSk))
theorem odds_apply (i : ℕ) (x : RingSk) : odds i x = back (2 ^ i) * (x - (rs (6 - i)).map x) := rfl
def strand : ℕ → ℕ → RingSk →+ RingSk
  | 0, _ => .id RingSk
  | i + 1, j => if j < 2 ^ i then (dbl (rs (6 - i)).map).comp (strand i j) else (odds i).comp (strand i (j - 2 ^ i))
theorem strand_low {i j : ℕ} (h : j < 2 ^ i) (x : RingSk) : strand (i + 1) j x = dbl (rs (6 - i)).map (strand i j x) := by
  rw [strand, if_pos h]; rfl
theorem strand_high (i j : ℕ) (x : RingSk) : strand (i + 1) (2 ^ i + j) x = odds i (strand i j x) := by
  rw [strand, if_neg (by omega), Nat.add_sub_cancel_left]; rfl
theorem strand_comm (hC : Abelian) {φ : Auto} (hφ : φ (RingSk.ofOk X) = RingSk.ofOk X) (x : RingSk) :
    ∀ i j, φ (strand i j x) = strand i j (φ x)
  | 0, _ => rfl
  | i + 1, j => by
    rw [strand]
    split_ifs <;> simp only [AddMonoidHom.comp_apply, dbl_apply, odds_apply, back, map_add, map_mul, map_sub, map_pow, hφ,
      comm hC φ, strand_comm hC hφ x i]
theorem X_neg : RingSk.ofOk X ^ 256 = -1 := by
  have := (RingOk.X_prim.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right
  rw [← map_pow, this, map_neg, map_one]
theorem X_flip {a b : ℕ} (h : a % 512 = 256 + b) : RingSk.ofOk X ^ a = -RingSk.ofOk X ^ b := by
  rw [pow_mod_of_pow_eq_one X_one, h, pow_add, X_neg, neg_one_mul]
variable (hA : Autos)
include hA
theorem level_flip {i : ℕ} (hi : i < 4) (t : ℕ) :
    (rs (6 - i)).map (RingSk.ofOk X ^ (2 ^ i * t)) = (-1) ^ t * RingSk.ofOk X ^ (2 ^ i * t) := by
  have : (rs (6 - i)).map (RingSk.ofOk X ^ 2 ^ i) = -RingSk.ofOk X ^ 2 ^ i := by
    interval_cases i
    exacts [(auto_X hA (k := 257) (by decide) 0 0 0 _).trans (X_flip rfl),
      (auto_X hA (k := 385) (by decide) 0 0 0 _).trans (X_flip rfl),
      (auto_X hA (k := 449) (by decide) 0 0 0 _).trans (X_flip rfl),
      (auto_X hA (k := 481) (by decide) 0 0 0 _).trans (X_flip rfl)]
  rw [pow_mul, map_pow, this, neg_pow]
theorem strand_pow : ∀ i ≤ 4, ∀ j < 2 ^ i, ∀ j' < 2 ^ i, ∀ t,
    strand i j (RingSk.ofOk X ^ (2 ^ i * t + j')) = if j' = j then 2 ^ i * RingSk.ofOk X ^ (2 ^ i * t) else 0
  | 0, _, j, hj, j', hj', t => by
    obtain rfl : j = 0 := by omega
    obtain rfl : j' = 0 := by omega
    simp [strand]
  | i + 1, hi, j, hj, j', hj', t => by
    have ih := strand_pow i (by omega)
    have flip := level_flip hA (show i < 4 by omega)
    have two (x : RingSk) : (rs (6 - i)).map (2 ^ i * x) = 2 ^ i * (rs (6 - i)).map x := by rw [map_mul, map_pow, map_ofNat]
    have small : 2 ^ i ≤ 8 := Nat.pow_le_pow_right two_pos (show i ≤ 3 by omega)
    have parts (j) (hj : j < 2 ^ (i + 1)) : j < 2 ^ i ∨ ∃ k < 2 ^ i, j = 2 ^ i + k :=
      (lt_or_ge j (2 ^ i)).imp_right fun h => ⟨j - 2 ^ i, by omega, by omega⟩
    have even : 2 ^ (i + 1) * t = 2 ^ i * (2 * t) := by ring
    have odd (k) : 2 ^ (i + 1) * t + (2 ^ i + k) = 2 ^ i * (2 * t + 1) + k := by ring
    have turn : back (2 ^ i) * RingSk.ofOk X ^ (2 ^ i * (2 * t + 1)) = RingSk.ofOk X ^ (2 ^ i * (2 * t)) := by
      rw [back, ← pow_add, show 512 - 2 ^ i + 2 ^ i * (2 * t + 1) = 512 + 2 ^ i * (2 * t) by rw [mul_add]; omega, pow_add,
        X_one, one_mul]
    rcases parts j hj with h | ⟨k, h, rfl⟩ <;> rcases parts j' hj' with h' | ⟨k', h', rfl⟩
    · rw [strand_low h, even, ih j h j' h']
      split_ifs
      · rw [dbl_apply, two, flip, pow_mul (-1), neg_one_sq, one_pow]; ring
      · exact map_zero _
    · rw [strand_low h, odd, ih j h k' h', if_neg (show 2 ^ i + k' ≠ j by omega)]
      split_ifs
      · rw [dbl_apply, two, flip, pow_succ (-1), pow_mul (-1), neg_one_sq, one_pow]; ring
      · exact map_zero _
    · rw [strand_high, even, ih k h j' h', if_neg (show j' ≠ 2 ^ i + k by omega)]
      split_ifs
      · rw [odds_apply, two, flip, pow_mul (-1), neg_one_sq, one_pow]; ring
      · exact map_zero _
    · rw [strand_high, odd, ih k h k' h', even]
      simp only [Nat.add_left_cancel_iff]
      split_ifs
      · rw [odds_apply, two, flip, pow_succ (-1), pow_mul (-1), neg_one_sq, one_pow, ← turn]; ring
      · exact map_zero _
omit hA
def poly (g : Fin 256 → ℤ) : RingSk := ∑ i, g i • RingSk.ofOk X ^ i.val
theorem poly_lanes (g : Fin 256 → ℤ) :
    poly g = ∑ n : Fin 16, ∑ j : Fin 16, g ⟨16 * n + j, by omega⟩ • RingSk.ofOk X ^ (2 ^ 4 * n.val + j.val) := by
  rw [poly, ← (finProdFinEquiv (m := 16) (n := 16)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
  have e : finProdFinEquiv (n, j) = (⟨16 * n + j, by omega⟩ : Fin 256) := Fin.ext (add_comm ..)
  rw [e]; rfl
theorem strand_poly (hA : Autos) (g : Fin 256 → ℤ) (j : Fin 16) :
    strand 4 j (poly g) = ∑ n : Fin 16, (16 * g ⟨16 * n + j, by omega⟩) • RingSk.ofOk X ^ (16 * n.val) := by
  rw [poly_lanes, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_sum, sum_eq_single j (fun j' _ ne => ?_) (by simp), map_zsmul, strand_pow hA 4 le_rfl j j.2 j j.2, if_pos rfl,
    zsmul_eq_mul, zsmul_eq_mul]
  · push_cast; ring
  · rw [map_zsmul, strand_pow hA 4 le_rfl j j.2 j' j'.2, if_neg fun e => ne (Fin.ext e), smul_zero]

variable {h : Hidden} {sw : Switch}
theorem Ready.layer (S : Ready h sw) {i : ℕ} (hn : rs (6 - i) ∈ used) {T : List (RingSk × RingSk)} {y : RingSk} {B : ℝ}
    (H : T.length = 2 ^ i ∧ ∀ j < 2 ^ i, Near h false (T.getD j 0) (strand i j y) B) : (Noise.layer sw T i).length = 2 ^ (i + 1) ∧
    ∀ j < 2 ^ (i + 1), Near h false ((Noise.layer sw T i).getD j 0) (strand (i + 1) j y) (2 * B + gain (rs (6 - i))) := by
  obtain ⟨len, H⟩ := H
  refine ⟨by simp [Noise.layer, len, pow_succ, mul_two], fun j hj => ?_⟩
  rcases lt_or_ge j (2 ^ i) with lo | hi
  · have := S.double hn (H j lo)
    rw [List.getD_eq_getElem _ _ (len ▸ lo)] at this
    rwa [Noise.layer, List.getD_append _ _ _ _ (by simpa [len]), List.getD_eq_getElem _ _ (by simpa [len]), List.getElem_map,
      strand_low lo]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    have lo : k < 2 ^ i := by omega
    have := (S.less hn (H k lo)).turn (512 - 2 ^ i)
    rw [List.getD_eq_getElem _ _ (len ▸ lo)] at this
    rwa [Noise.layer, List.getD_append_right _ _ _ _ (by simp [len]), List.length_map, len, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa [len]), List.getElem_map, strand_high]
end Graupel.Proof.Noise.Walk
