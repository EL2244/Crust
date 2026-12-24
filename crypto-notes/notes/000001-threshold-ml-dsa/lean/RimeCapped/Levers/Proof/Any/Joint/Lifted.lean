import RimeCapped.Levers.Proof.Readings.Joint
import RimeCapped.Proof.Any.Joint.Lifted
import RimeCapped.Levers.Statement.Any.Bound
/-! # The row of a sum of nonces meets the premises of a row, and the law of a kept draw given its index -/
noncomputable section
namespace RimeCapped.Levers
open Finset hiding image
open Classical Function Real Common Levers.Row
open scoped ENNReal

section
variable {ρ : Row} {κ : Choice} {A : Mat} {e : ℝ} {N : Place → ℝ} (t : Vec 6 Fq) (h : Centre) (F : Fit ρ κ) (G : Good ρ κ A) (S : ρ.Side e N) (I : ρ.Places)
include F G S I
theorem index_mass_ne_zero (k : ρ.Index) : (sure (ρ.coarse e N A t h)).map (fun y => (index (image A y - t) : ρ.Index)) k ≠ 0 :=
  (index_apply t h F G S I k).trans_ne
    (ENNReal.ofReal_pos.2 (div_pos (cosetReal_pos F G (F.above_broad S I) _ _) (gridSum_pos t h F G S I))).ne'
/-- The mass of a kept draw given its index. -/
theorem given_index_apply (k : ρ.Index) (y : Pair) : given (sure (ρ.coarse e N A t h)) (fun y => index (image A y - t) = k) y =
    if image A y = point k + t then .ofReal (bell (ρ.broad e) (cast y - h) / cosetReal A (ρ.broad e) h (point k + t)) else 0 := by
  have s := gridSum_pos t h F G S I
  have c := cosetReal_pos F G (F.above_broad S I) h (point k + t)
  have z := (event_eq_map _ _ _).trans_ne (index_mass_ne_zero t h F G S I k)
  have m := kept_index t h F G S I y k
  rw [ind, mul_ite, mul_one, mul_zero] at m
  rw [Common.given_apply z, event_eq_map, index_apply t h F G S I]
  refine (congrArg (· * _) (Eq.trans (by congr) m)).trans ?_
  split_ifs
  · rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (div_pos c s), div_div_div_cancel_right₀ s.ne']
  · exact zero_mul _
/-- If a weight f turns the coarse density into c times the lowered density at the vector moved by r, then the moved vector under this weight is Gaussian
on its coset. -/
theorem mean_given_index (k : ρ.Index) {f : Pair → ℝ≥0∞} {c : ℝ≥0∞} {r : Vec 6 ℤ}
    (hf : ∀ y, .ofReal (bell (ρ.broad e) (cast y - h)) * f y = .ofReal (bell (lowered e I) (cast (y.1, y.2 + r) - h)) * c) (φ : Pair → ℝ≥0∞) :
    mean (given (sure (ρ.coarse e N A t h)) fun y => index (image A y - t) = k) (fun y => f y * φ (y.1, y.2 + r)) =
      .ofReal (cosetReal A (lowered e I) h (point k + modq r + t) / cosetReal A (ρ.broad e) h (point k + t)) * c *
        mean (onCoset e A h I (point k + modq r + t)) φ := by
  have b := cosetReal_pos F G (F.above_broad S I) h (point k + t)
  have l := cosetReal_pos F G (F.above_lowered S I) h (point k + modq r + t)
  rw [mean, mean, ← ENNReal.tsum_mul_left, ← (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight r)).tsum_eq fun y => _ * _ * (onCoset e A h I _ y * φ y)]
  refine tsum_congr fun y => ?_
  change _ = _ * _ * (onCoset e A h I _ (y.1, y.2 + r) * φ (y.1, y.2 + r))
  have g : image A (y.1, y.2 + r) = point k + modq r + t ↔ image A y = point k + t := by rw [image_refined, add_right_comm, add_left_inj]
  rw [given_index_apply t h F G S I, onCoset_apply F G (F.share S).1 (F.share S).2]
  simp only [g]
  split_ifs
  · rw [← mul_assoc, ← mul_assoc, mul_right_comm _ c, ← ENNReal.ofReal_mul (div_pos l b).le, div_mul_div_comm,
      mul_comm (cosetReal A (lowered e I) _ _), mul_div_mul_right _ _ l.ne', ENNReal.ofReal_div_of_pos b, ENNReal.ofReal_div_of_pos b,
      div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ _ (f y), hf, mul_right_comm _ c]
  · simp
/-- The ratio of the two coset sums lies within e₁ of 1. -/
theorem coset_ratio_mem (w w' : Vec 6 Fq) : ENNReal.ofReal (cosetReal A (lowered e I) h w / cosetReal A (ρ.broad e) h w') ≤ .ofReal κ.e1 ∧
    1 ≤ ENNReal.ofReal κ.e1 * .ofReal (cosetReal A (lowered e I) h w / cosetReal A (ρ.broad e) h w') := by
  have b := cosetReal_pos F G (F.above_broad S I) h w'
  rw [← ENNReal.ofReal_mul F.e1_pos.le, ENNReal.one_le_ofReal, ← mul_div_assoc, one_le_div b]
  exact ⟨ENNReal.ofReal_le_ofReal ((div_le_iff₀ b).2 (cosetReal_ratio F G (F.above_lowered S I) (F.above_broad S I) _ _ _ _)),
    cosetReal_ratio F G (F.above_broad S I) (F.above_lowered S I) _ _ _ _⟩
end

namespace Any
variable {G : Sharing} {κ : Choice} {ℓ h : ℕ} {A : Mat} {e : ℝ} {N : Place → ℝ}
/-- The row of a sum of h + 1 nonces, with its bounds on the normaliser, its share and no tests. -/
def lifted (G : Sharing) (h : ℕ) : Row := { G.ρ.summed (h + 1) with
  NA := (G.bound (h + 1)).1, NW := (G.bound (h + 1)).2, NA' := (G.bound' (h + 1)).1, NW' := (G.bound' (h + 1)).2, η := G.ρ.η / (h + 1)
  admits := fun _ _ => False, check := fun _ _ => False }
theorem lifted_V1 : (lifted G h).V1 = (h + 1) * G.ρ.V1 := congrArg (· * G.ρ.V1) (Nat.cast_succ h)
theorem lifted_V0 : (lifted G h).V0 = (h + 1) * G.ρ.V0 := congrArg (· * G.ρ.V0) (Nat.cast_succ h)
theorem lifted_VA : (lifted G h).VA = (h + 1) * G.ρ.VA := congrArg (· * G.ρ.VA) (Nat.cast_succ h)
theorem lifted_VB : (lifted G h).VB = (h + 1) * G.ρ.VB := congrArg (· * G.ρ.VB) (Nat.cast_succ h)
theorem lifted_VW : (lifted G h).VW = (h + 1) * G.ρ.VW := congrArg (· * G.ρ.VW) (Nat.cast_succ h)
theorem lifted_var1 (i) : (lifted G h).var1 i = (h + 1) * G.ρ.var1 i := by unfold var1; rw [lifted_V0, lifted_V1, mul_ite]
theorem lifted_wide (p) : (lifted G h).byRow (lifted G h).VA (lifted G h).VW p = (h + 1) * G.ρ.byRow G.ρ.VA G.ρ.VW p := by
  rw [lifted_VA, lifted_VW, byRow, byRow, mul_ite]; rfl
theorem lifted_var (I : G.ρ.Places) (p) : var (ρ := lifted G h) I p = (h + 1) * var I p := by unfold var; rw [lifted_VB, lifted_wide, mul_ite]
theorem lifted_good (F : Levers.Fit G.ρ κ) (g : Good G.ρ κ A) (h : ℕ) : Good (lifted G h) κ A := fun (I : G.ρ.Places) => by
  have z := F.smoothing.1.1
  have one : (1 : ℝ) ≤ h + 1 := le_add_of_nonneg_left (Nat.cast_nonneg h)
  have := Good.eps_le (ρ := G.ρ) (A := A) (I := I) (V := (fun i => κ.ζ * (lifted G h).var1 i, fun p => κ.ζ * var (ρ := lifted G h) I p)) F g ⟨fun i => ?_, fun p => ?_⟩
  · refine le_of_eq_of_le (congrArg _ (funext ?_)) this
    rintro (i | i) <;> rfl
  · exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (F.var1_pos i).le one).trans_eq (lifted_var1 i).symm) z.le
  · exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (F.var_pos I p).le one).trans_eq (lifted_var I p).symm) z.le
theorem lifted_side (m : (e, N) ∈ [(0, G.Ns (h + 1)), (G.ρ.η, G.Ns' (h + 1))]) : (lifted G h).Side (e / (h + 1)) N := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [zero_div]; exact Row.side_signer _
  · exact Row.side_simulator (lifted G h)
theorem lifted_fit (F : Fit G κ ℓ) (hh : h < most G) : Levers.Fit (lifted G h) κ := by
  have R := F.row.1
  have pos : (0 : ℝ) < h + 1 := Nat.cast_add_one_pos h
  have one : (1 : ℝ) ≤ h + 1 := le_add_of_nonneg_left (Nat.cast_nonneg h)
  obtain ⟨⟨a, a'⟩, b, c, c'⟩ := R.variances
  obtain ⟨u1, u2, η0, η1, rest⟩ := R.shares
  have η2 : G.ρ.η / (h + 1) ≤ G.ρ.η := div_le_self η0 one
  have J := F.joint (h + 1) (mem_Icc.2 ⟨le_add_self, hh⟩)
  refine ⟨R.sizes, ?_, fun x hx => ?_, ⟨R.fine.1, fun e he u => ?_⟩, ⟨u1, u2, div_nonneg η0 pos.le, fun z => η1 ?_, rest⟩, R.pieces,
    ⟨⟨R.smoothing.1.1, R.smoothing.1.2.1, R.smoothing.1.2.2.trans (sub_le_sub_left η2 1)⟩, R.smoothing.2.1, R.smoothing.2.2.1,
      R.smoothing.2.2.2.1, R.smoothing.2.2.2.2.1, le_trans ?_ R.smoothing.2.2.2.2.2⟩, R.orders, R.levels, R.moves, R.pick, R.passes,
    fun _ _ x => x.elim, fun _ _ x => x.elim⟩
  · rw [lifted_V1, lifted_V0, lifted_VA, lifted_VB, lifted_VW]
    exact ⟨⟨mul_pos pos a, mul_le_mul_of_nonneg_left a' pos.le⟩, mul_pos pos b, mul_lt_mul_of_pos_left c pos, mul_le_mul_of_nonneg_left c' pos.le⟩
  · rcases List.mem_pair.1 hx with rfl | rfl
    · refine ⟨fun p u => le_of_eq_of_le ?_ ((J _ List.mem_cons_self).1 p u), (J _ List.mem_cons_self).2⟩
      simp only [zero_mul, lifted_wide, Nat.cast_succ]; rfl
    · have J := J _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨fun p u => le_of_eq_of_le ?_ (J.1 p u), J.2⟩
      rw [lifted_wide, lifted_VB, ← mul_assoc, show (lifted G h).η = G.ρ.η / (h + 1) from rfl, div_mul_cancel₀ _ pos.ne', Nat.cast_succ]; rfl
  · obtain ⟨s, s0, -, hs, k, -⟩ := R.fine_bound G.ρ.side_simulator
    have he : e ≤ G.ρ.η := by
      rcases List.mem_pair.1 he with rfl | rfl
      exacts [η0, η2]
    have n := R.narrow_pos G.ρ.side_simulator
    have l : G.ρ.fineVar G.ρ.η ≤ (lifted G h).fineVar e := by
      rw [fineVar_eq, fineVar_eq, lifted_VA, lifted_VB, ← mul_sub]
      refine harmonic_le n R.gap_pos ?_ (le_mul_of_one_le_left R.gap_pos.le one)
      exact mul_le_mul (sub_le_sub_left he 1) (le_mul_of_one_le_left b.le one) b.le (by linarith [R.eta_lt_one])
    have hB := pow_pos R.fine.1 (G.ρ.nR)
    rw [div_pow, ← mul_div_assoc, div_eq_one_iff_eq hB.ne'] at hs
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normaliser_nonneg _ _ _) ?_ _) (by norm_num)) hs
    exact normaliser_le_of_le (R.fineVar_pos G.ρ.side_simulator) l k u
  · exact (div_eq_zero_iff.1 z).resolve_right pos.ne'
  · exact mean_mono _ fun A _ => ind_mono (mt fun g => lifted_good R g h)
end Any
end RimeCapped.Levers
