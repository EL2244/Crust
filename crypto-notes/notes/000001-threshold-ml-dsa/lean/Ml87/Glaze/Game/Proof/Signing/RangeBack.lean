import Ml87.Glaze.Game.Proof.Signing.RangeSix
import Ml87.Glaze.Game.Proof.Signing.RangeTail
import Ml87.Glaze.Game.Proof.Signing.PartsPlan
import Ml87.Glaze.Game.Proof.Signing.Accepts
-- A copy of `Glaze.Game.Proof.Signing.RangeBack` at the constants of ML-DSA-87.
/-! # Short terms keep each hint in range -/
noncomputable section
namespace Glaze.Game.Signing.Range
open Common hiding Vec
open Common.KeyOnly JointTest Classical Real Prem
open Finset hiding image
open scoped ENNReal Matrix

theorem back {ι : Type} [Fintype ι] (w : ι → Fq) {T : ℕ} (hT : Fintype.card ι = T) (h20 : T ≤ 25) (a pt : Fq) {m z : ℤ}
    (hp : pt = 4092 * (∑ l, (((w l).val / 4092 : ℕ) : ZMod (2 ^ 11))).val + 2046 * T + a)
    (hm : |(decompose pt).2 - 523776 * m| ≤ 265982) (m1 : |m| ≤ 1) (hz : |∑ l, frac (w l) + z| < 257700) :
    ∃ e : ℤ, -523776 < e ∧ e < 523776 ∧ a + ∑ l, w l + z = 523776 * ((useHint false pt + m).val : Fq) + e := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ l, (w l).val / 4092 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ l, (w l).val % 4092 % 4 := ⟨_, rfl⟩
  have c : C ≤ T * 2048 := hC.trans_le ((sum_le_card_nsmul _ _ 2048 fun l _ => by
    have : (w l).val < 8380417 := ZMod.val_lt _
    omega).trans_eq (by rw [card_univ, hT, smul_eq_mul]))
  have d : D ≤ T * 3 := hD.trans_le ((sum_le_card_nsmul _ _ 3 fun l _ => by omega).trans_eq (by rw [card_univ, hT, smul_eq_mul]))
  have s : ∑ l, ((w l).val : ℤ) = 4092 * C + ∑ l, frac (w l) + T * 2044 + D := by
    rw [hC, hD, Nat.cast_sum, Nat.cast_sum, mul_sum, ← hT, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by rw [frac]; omega
  have s' := congrArg (Int.cast : ℤ → Fq) s
  rw [← Nat.cast_sum, ← hC, ZMod.val_natCast] at hp
  have lo := high_add_low pt
  generalize useHint false pt = h at lo ⊢
  generalize ∑ l, frac (w l) = G at *
  have hh : h.val < 16 := ZMod.val_lt h
  have j : ((h + m).val : ℤ) = h.val + m - 16 * ((h.val + m) / 16) := by
    rw [show h + m = ((h.val + m : ℤ) : ZMod 16) by simp, ZMod.val_intCast, Int.emod_def]; rfl
  have j' := congrArg (Int.cast : ℤ → Fq) j
  have k := congrArg (Nat.cast : ℕ → Fq) (Nat.mod_add_div C (2 ^ 11))
  rw [abs_le] at hm m1
  rw [abs_lt] at hz
  refine ⟨(decompose pt).2 - 523776 * m - (h.val + m) / 16 + G + D - 2 * T - (C / 2 ^ 11 : ℕ) + z, by omega, by omega, ?_⟩
  generalize ((h.val : ℤ) + m) / 16 = δ at *
  generalize C / 2 ^ 11 = n at *
  generalize C % 2 ^ 11 = x at *
  generalize (decompose pt).2 = u at *
  push_cast [ZMod.natCast_zmod_val] at s' j' k ⊢
  linear_combination s' - 523776 * j' - 4092 * k + lo - hp + (n + δ) * q_zero
theorem move_le {R : Rules} {k x} (h : Edged R k x) (j i) :
    |lowBits (R.point k x) i - 523776 * R.move k x j i| ≤ 265982 ∧ |R.move k x j i| ≤ 1 := by
  have b : |lowBits (R.point k x) i| ≤ 261888 := by rewrite [lowBits_form]; exact abs_low_le _
  rw [Rules.move]
  split_ifs with c d
  all_goals try (obtain ⟨n, rfl, -⟩ := c; have a := h n; rw [le_abs] at a)
  all_goals simp only [abs_le] at b ⊢; omega

variable {ρ : Row} {Γ : Setting} {S : Finset (Party Γ.ρ)} {d : Deal Γ.ρ}
theorem shift_le (row : ρ ∈ rows) {x κ} (p : (ρ.checked x κ).Passes 60 54.9 0.0159925) {c : Chal} (f : Fit c) (i : Fin (8 * 256)) :
    |(shifted c ((ρ.D : ℝ)⁻¹ • real x)).2 i| ≤ ρ.bt / 10000 * ρ.dev.2 := by
  have k := (keyCheck' _ _ _ _ _ _ (inRange row) p (JointTest.Proof.fit_admissible f)).2.1
  rw [Glaze.Proof.shiftSq_eq (inRange row)] at k
  let j : Fin (15 * 256) := ⟨7 * 256 + i, by omega⟩
  have one := (single_le_sum (fun l _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_univ j)).trans k
  have e : ((ρ.checked x κ).matrix *ᵥ fun k => (c k : ℝ)) j = (shifted c ((ρ.D : ℝ)⁻¹ • real x)).2 i :=
    congrFun (congrArg Prod.snd (parts_shift (ρ := ρ) (x := x) (κ := κ) (c := c))) i
  have l : ¬ j.divNat.val < 7 := by rw [Fin.coe_divNat]; show ¬ (7 * 256 + i.val) / 256 < 7; omega
  have v : (ρ.checked x κ).dev j.divNat ^ 2 + (ρ.checked x κ).round ^ 2 = ρ.dev.2 ^ 2 := by
    simp only [Row.checked, if_neg l, (dev_sq row).2.1, sub_add_cancel]
  have F := rowFacts row
  have b : ρ.B ≤ ρ.bt / 10000 := by
    rw [Row.B, Row.b, div_le_iff₀ F.scale]
    exact (Int.floor_le _).trans_eq (by ring)
  have s := F.dev.2
  rw [e, v, div_le_iff₀ (by positivity), show (ρ.checked x κ).len = ρ.B from rfl] at one
  refine abs_le_of_sq_le_sq (one.trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (by linarith [F.B.1]) b 2)) (sq_nonneg _)
/-- The centre of the summed nonce. -/
def centreAt (S : Finset (Party Γ.ρ)) (d : Deal Γ.ρ) (c : Chal) : RealPair := -shifted c ((Γ.ρ.D : ℝ)⁻¹ • real (∑ i ∈ S, Γ.Δ.rest d S i))
theorem centre_le (rest : Rested S d) {c : Chal} (f : Fit c) (i) : |(centreAt S d c).2 i| ≤ (Γ.row #S).T' * ((Γ.row #S).bt / 10000 * (Γ.row #S).dev.2) := by
  rw [centreAt, ← Accepting.centre, Prod.snd_sum, Finset.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun (l : S) _ => (abs_neg _).trans_le (shift_le rest.row (rest.check l l.2).2 f i)).trans_eq ?_)
  rw [card_univ, Fintype.card_coe, nsmul_eq_mul, ← rest.size]

/-- The level that the three random terms rarely pass. -/
def level (ρ : Row) : ℝ := 121601 + (60 * 4096 ^ 2 + ρ.dev₂ ^ 2) / 12800
theorem rows_room : ∀ ρ ∈ rows, (121601 + (60 * 4096 ^ 2 + ρ.dev₂ ^ 2) / 12800 + (ρ.bt / 10000) ^ 2 * ρ.T' * ((12 * ρ.dev₂ ^ 2 - ρ.T' * 4092 ^ 2) / 12) / 24000 +
    (9.3 * 8 * ρ.width.2) ^ 2 * ρ.α₀.getD (ρ.N.choose (ρ.T - 1) * ρ.α) / 1500 + 6375 : ℚ) ≤ 257700 ∧ 0 ≤ ρ.α₀.getD (ρ.N.choose (ρ.T - 1) * ρ.α) := by
  decide +kernel
theorem dev_total (row : ρ ∈ rows) : ρ.T' * ρ.dev.2 ^ 2 = (12 * ρ.dev₂ ^ 2 - ρ.T' * 4092 ^ 2) / 12 := by
  have T : (0 : ℝ) < ρ.T' := Nat.cast_pos.2 (rowFacts row).t.1
  have b : (12 * 17980 ^ 2 + ρ.T' * 4092 ^ 2 : ℝ) ≤ 12 * ρ.dev₂ ^ 2 := by exact_mod_cast (Accepting.rows_width ρ row).2.1
  rw [Row.dev, sq_sqrt (div_nonneg (by linarith) (by positivity))]
  field_simp
theorem room_le (row : ρ ∈ rows) : level ρ + ρ.T' * (ρ.bt / 10000 * ρ.dev.2) + 9.3 * 8 * ρ.width.2 * √(keyVar ρ) ≤ 257700 := by
  obtain ⟨a, b⟩ := rows_room ρ row
  have a := (Rat.cast_le (K := ℝ)).2 a
  have b : 0 ≤ keyVar ρ := Rat.cast_nonneg.2 b
  have e := dev_total row
  have v := sq_sqrt b
  have am (x : ℝ) : x ≤ x ^ 2 / 24000 + 6000 := by nlinarith [sq_nonneg (x - 12000)]
  have am' (x : ℝ) : x ≤ x ^ 2 / 1500 + 375 := by nlinarith [sq_nonneg (x - 750)]
  have x := am (ρ.T' * (ρ.bt / 10000 * ρ.dev.2))
  have y := am' (9.3 * 8 * ρ.width.2 * √(keyVar ρ))
  rw [mul_pow _ √_, v] at y
  rw [show (ρ.T' * (ρ.bt / 10000 * ρ.dev.2) : ℝ) ^ 2 = (ρ.bt / 10000) ^ 2 * ρ.T' * (ρ.T' * ρ.dev.2 ^ 2) by ring, e] at x
  rw [level]
  rw [keyVar] at y ⊢
  generalize ρ.α₀.getD _ = V at *
  push_cast at a
  linarith

theorem in_range {k : Public} (rest : Rested S d) (rules : (Γ.rules #S).signers = (Γ.row #S).T') (w : S → Common.Vec 8 Fq) (edge : Edged (Γ.rules #S) k (∑ l, cells (w l)))
    (j) {c : Chal} (f : Fit c) (cap : Capped d c) (y : Pair)
    (hy : ¬ ∃ i ∈ univ, level (Γ.row #S) ≤ |∑ l, (frac (w l i) : ℝ) + (scale c (low k.2) i : ℤ) - (y.2 i - (centreAt S d c).2 i)|) (i) :
    let r := k.1.2.app (modq (offsetVec ((Γ.rules #S).offset k (∑ l, cells (w l))))) + ∑ l, w l + modq (scale c (low k.2 - d.secret.2) - y.2)
    useHint (highBits r i ≠ (Γ.rules #S).high k (∑ l, cells (w l)) j i) (r i) = (Γ.rules #S).high k (∑ l, cells (w l)) j i := by
  obtain ⟨m0, m1⟩ := move_le edge j i
  rewrite [lowBits_form] at m0
  have near := not_le.1 fun h => hy ⟨i, mem_univ _, h⟩
  obtain ⟨e, e0, e1, he⟩ := back (fun l => w l i) ((Fintype.card_coe S).trans rest.size) (Accepting.rows_width _ rest.row).2.2.2
    (k.1.2.app (modq (offsetVec ((Γ.rules #S).offset k (∑ l, cells (w l))))) i) _ (z := (scale c (low k.2 - d.secret.2) - y.2) i)
    (by simp only [Rules.point, summed, rules, Pi.add_apply, Finset.sum_apply, cells]) m0 m1 (by
      have a := centre_le rest f i
      have b := cap.2 i
      have r : _ + _ + 9.3 * 8 * Γ.ρ.width.2 * √(keyVar Γ.ρ) ≤ _ := room_le (ρ := Γ.row #S) rest.row
      rw [← Int.cast_lt (R := ℝ), scale_sub]
      simp only [Pi.sub_apply]
      push_cast
      rw [abs_le] at a b
      rw [abs_lt] at near ⊢
      constructor <;> linarith [near.1, near.2, a.1, a.2, b.1, b.2])
  intro r
  exact useHint_back (he ▸ by simp only [r, Pi.add_apply, Finset.sum_apply, modq]) e0 e1 decide_eq_true_iff

end Glaze.Game.Signing.Range
