import Pingo.Seeds.Statement.Sharing
import Common.Tools.StatDist

/-! # A number below `n` reduced modulo `P`, for `P ≤ n ≤ 2 P` -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds
open scoped ENNReal

lemma piece_apply {B F : Type} [Fintype B] [Nonempty B] (fe : B → F) (x : F) :
    piece fe x = mean (unif B) fun s => ind (fe s = x) := by
  rw [← mean_ind_eq, piece, mean_map]

variable {n P : ℕ} [NeZero n] [NeZero P]

lemma mass_le (h : n ≤ 2 * P) (x : ZMod P) : piece (fun s : Fin n => (s.val : ZMod P)) x ≤ 2 / n := by
  rw [piece_apply]
  have := mean_unif_set {s : Fin n | (s.val : ZMod P) = x} 2 (by
    refine le_trans (Set.encard_le_encard_of_injOn (t := ({x.val, x.val + P} : Set ℕ)) (f := Fin.val) (fun s hs => ?_)
      Fin.val_injective.injOn) ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl))
    have e : x.val = s.val % P := by rw [← show (s.val : ZMod P) = x from hs, ZMod.val_natCast]
    have := s.2
    rw [e]
    by_cases c : s.val < P
    · exact .inl (Nat.mod_eq_of_lt c).symm
    · refine .inr ?_
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact (Nat.sub_add_cancel (by omega)).symm)
  simpa using this

lemma le_mass (h : P ≤ n) (x : ZMod P) : (n : ℝ≥0∞)⁻¹ ≤ piece (fun s : Fin n => (s.val : ZMod P)) x := by
  rw [piece_apply]
  have e := mean_ind_eq (unif (Fin n)) ⟨x.val, x.val_lt.trans_le h⟩
  rw [unif_apply, Fintype.card_fin] at e
  rw [← e]
  exact mean_ind_mono _ fun s _ hs => by rw [hs, ZMod.natCast_zmod_val]

lemma dist_le (h : P ≤ n) :
    statDist (piece fun s : Fin n => (s.val : ZMod P)) (unif (ZMod P)) ≤ (n - P) / n := by
  have hP : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hh : (P : ℝ) ≤ n := by exact_mod_cast h
  rw [statDist_comm, statDist_eq_excess]
  have e : excess (unif (ZMod P)) (piece fun s : Fin n => (s.val : ZMod P)) ≤ P * ((P : ℝ≥0∞)⁻¹ - (n : ℝ≥0∞)⁻¹) := by
    rw [excess, tsum_fintype]
    refine (sum_le_card_nsmul _ _ ((P : ℝ≥0∞)⁻¹ - (n : ℝ≥0∞)⁻¹) fun x _ => ?_).trans (by simp [ZMod.card])
    rw [unif_apply, ZMod.card]
    exact tsub_le_tsub_left (le_mass h x) _
  have t : (P : ℝ≥0∞)⁻¹ ≠ ⊤ := by simpa using NeZero.ne P
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.sub_ne_top t)) e).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (ENNReal.inv_le_inv.2 (by exact_mod_cast h)) t]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_inv]
  field_simp

theorem fieldPiece : FieldPiece := by
  refine ⟨(dist_le (n := 2 ^ 255) (P := prime) (Nat.sub_le _ _)).trans (le_of_eq ?_), fun x =>
    (mass_le (n := 2 ^ 255) (P := prime) (by norm_num) x).trans (le_of_eq ?_)⟩
  · norm_num
  · rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_comm 2⁻¹,
      mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, one_div]

end Pingo.Seeds.Proof
