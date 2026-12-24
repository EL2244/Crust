import Ml87.Glaze.Groups.Proof.Relation.Ranges
import Ml87.Glaze.Groups.Proof.Relation.Roots
-- A copy of `Ml87.Glaze.Joined.Proof.Relation.Laws` for keys on small groups.
/-! # The laws of a block on numbered entries, and bounds of a line -/
noncomputable section
namespace Glaze.Game.Joined.Relation
open Finset MvPolynomial JointTest

section
variable (L : Line) (t : Spoken) (v β : ℕ → Score)
/-- The bit that the laws read. -/
def readBit (i : ℕ) : Score := (t.bits (Fin.ofNat _ i)).toNat + (1 - 2 * (t.bits (Fin.ofNat _ i)).toNat) * v (603 + i)
def turned (O : Fin 257 → Fin 257 → ℤ) (i : Fin 257) : Score := ∑ l : Fin 257, O i l * v (272 + l)
def dualOf (c : Chal) (f : Fin 257 → Score) (j : ℕ) : Score := (256 : Score)⁻¹ *
  (valueAt (fun k => (c k : Score)) (zeta j) * valueAt (fun k => f k.castSucc) (zeta j)⁻¹ + valueAt (fun k => (c k : Score)) (zeta j)⁻¹ * valueAt (fun k => f k.castSucc) (zeta j))
/-- The value of a law at the entries `v` and the bits `β`. -/
def value : Law → Score
  | .bit i => v (603 + i) ^ 2 - v (603 + i)
  | .norm => ∑ i : Fin 257, v (272 + i) ^ 2 + weigh β 0 17 (2 ^ 17 - 1) - 4101 ^ 2
  | .one => ∑ i ∈ range 63, β (17 + i) - 1
  | .top => v 270 - ∑ u ∈ range 32, β (17 + (31 + u))
  | .index => ∑ i ∈ range 31, ((i : ZMod 32) - t.shown.shifts.1).val * β (17 + i) + ((31 : ZMod 32) - t.shown.shifts.1).val * v 270 - v 271
  | .index' => ∑ u ∈ range 32, ((u : ZMod 32) - t.shown.shifts.2).val * β (17 + (31 + u)) - v 134 * v 270
  | .ends false => v 133 - ∑ i ∈ range 63, lowEnd i * β (17 + i) - weigh β 80 13 (2 ^ 13 - 1)
  | .ends true => ∑ i ∈ range 63, highEnd i * β (17 + i) - v 133 - weigh β 93 13 (2 ^ 13 - 1)
  | .pad => ∑ j : Fin 128, valueAt (fun k => (t.shown.pick.2 k : Score)) (zeta j) * valueAt (fun k => (t.shown.pick.2 k : Score)) (zeta j)⁻¹ / 128 * v j ^ 2 +
      v 132 ^ 2 + weigh β 106 17 (2 ^ 17 - 1) - L.b ^ 2
  | .root => 2 * v 132 - weigh β 106 17 (2 ^ 17 - 1) - weigh β 123 17 (2 ^ 17 - 1)
  | .dual j => v (136 + j) - dualOf t.shown.pick.2 (turned v t.shown.O) j
  | .last => v 268 - turned v t.shown.O (Fin.last _)
  | .cut => ∑ j ∈ range 128, v j * v (136 + j) + v 132 * v 268 - 2 ^ 20 * v 269 - weigh β 162 20 (2 ^ 20 - 1) + 2 ^ 19
  | .quotient => v 269 - weigh β 140 22 (2 * L.N₁) + L.N₁
  | .score => t.shown.o - v (264 + t.shown.n % 4) - L.C + L.m₀ * v 133 * v 269 + L.m₁ * v 133 ^ 2 - weigh β 182 33 (2 * L.slack) + L.slack
  | .link j => v (529 + j) + ∑ p, t.shown.lam p j * v (264 + p) - t.shown.link j
  | .tie j => v (128 + j) + ∑ i, t.shown.Υ j i * v i - t.shown.t j
  | .test j => v (533 + j) + ∑ i, t.G j i * v (272 + i) - t.z j
end

theorem eval_valueAt {κ : Kind} (w : Spot κ → Score) (f : Fin 256 → Form κ) (x : Score) : eval w (valueAt f x) = valueAt (fun k => eval w (f k)) x := by
  simp only [valueAt, map_sum, smul_eval, smul_eq_mul]
theorem eval_ranged {κ : Kind} (w : Spot κ → Score) (β : ℕ → Form κ) (first n : ℕ) (R : ℤ) : eval w (ranged β first n R) = weigh (fun i => eval w (β i)) first n R := by
  simp only [ranged, weigh, map_sum, map_mul, map_intCast]
theorem eval_form (L : Line) (t : Spoken) (w : Spot .block → Score) (l : Law) :
    eval w (l.form L t) = value L t (fun n => w (spot n)) (readBit t fun n => w (spot n)) l := by
  have e : (readBit t fun n => w (spot n)) = fun i => ((t.bits (Fin.ofNat _ i)).toNat + (1 - 2 * (t.bits (Fin.ofNat _ i)).toNat) * w (spot (603 + i)) : Score) := rfl
  rcases l with _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Law.form, value, dualOf, turned, entry, e, eval_valueAt w, eval_ranged w, map_sub, map_add, map_mul, map_pow, map_sum, map_natCast, map_intCast,
      map_ofNat, map_one, smul_eval, eval_X, eval_C]
theorem solves_iff (Γ : Setting) (t : Spoken) (w : Spot .block → Score) : Solves Γ (κ := .block) t w ↔
    ∀ l, value (Γ.line t.shown.row) t (fun n => w (spot n)) (readBit t fun n => w (spot n)) l = 0 :=
  forall_congr' fun l => by rw [← eval_form]; rfl

theorem number_spot {n : ℕ} (h : n < 833) : (spot n : Spot .block).number = n := by
  simp only [spot, Spot.number, Fin.val_ofNat, Kind.rows]; omega

/-! ## One bit among 63 -/
section
variable {β : ℕ → Score} {σ : ℕ} (h : σ < 63) (hot : ∀ i < 63, β (17 + i) = if i = σ then 1 else 0) (g : ℕ → Score)
include hot
theorem sum_low : ∑ i ∈ range 31, g i * β (17 + i) = if σ < 31 then g σ else 0 := Argument.sum_hot (fun i _ => hot i (by omega)) g
include h
theorem sum_all : ∑ i ∈ range 63, g i * β (17 + i) = g σ := (Argument.sum_hot hot g).trans (if_pos h)
theorem sum_high : ∑ u ∈ range 32, g u * β (17 + (31 + u)) = if σ < 31 then 0 else g (σ - 31) := by
  split_ifs with d
  · exact sum_eq_zero fun u hu => by rw [hot _ (by have := mem_range.1 hu; omega), if_neg (by omega), mul_zero]
  · exact (Argument.sum_hot (τ := σ - 31) (fun u hu => (hot _ (by omega)).trans (if_congr (by omega) rfl rfl)) g).trans (if_pos (by omega))
end

/-! ## Bounds of a line -/
theorem b_mem {L : Line} (row : L ∈ lines) : 0 ≤ L.b ∧ L.b < 45200 := by
  have l := Real.log_two_gt_d9
  have m : (4017 * L.bt : ℝ) ≤ 1000000 * L.m₀ := by exact_mod_cast (by decide +kernel : ∀ L ∈ lines, 4017 * L.bt ≤ 1000000 * L.m₀) L row
  have t : (0 : ℝ) ≤ L.bt := by positivity
  refine ⟨Int.floor_nonneg.2 (by unfold Line.scale; positivity), Int.floor_lt.2 ?_⟩
  rw [Line.scale]
  rcases L.m₀.eq_zero_or_pos with h | h
  · rw [h]; norm_num
  · have : (0 : ℝ) < L.m₀ := by exact_mod_cast h
    rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
    push_cast; nlinarith
theorem N₁_mem {L : Line} (row : L ∈ lines) : 0 ≤ L.N₁ ∧ L.N₁ ≤ 1120700 := by
  have := b_mem row
  unfold Line.N₁; omega
theorem millions_le : ∀ L ∈ lines, L.millions ≤ 2450 := by decide +kernel

end Glaze.Game.Joined.Relation
