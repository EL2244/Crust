import Graupel.Proof.GammaMain
import Graupel.Proof.KeepNoiseAll
import Graupel.Proof.RealMain
import Graupel.Proof.RowsOne
import Graupel.Proof.TwoRealKeys
import Graupel.Proof.TwoRealRing
import Graupel.Proof.TwoSignCoreFlag
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Statement.Reductions.Imitate
open Common Graupel.Reshare Graupel.Reshare.Range
noncomputable section
namespace Graupel.Proof.Two.Actual
open Classical Finset Function Real Mldsa.LawG.VG Graupel.Proof.Actual
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_mono chance_or)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (error)
open Graupel (RQ)
open Graupel (Row)
open Graupel.LockRing (centred)
open Graupel.Proof.Keep (centre norm_centre)
open Graupel.Proof.Weights (chance_map)
open scoped ENNReal
set_option maxRecDepth 100000

theorem premised : Premised := fun C K Z dS L ⟨tries, grid, ⟨c, cert⟩, constants⟩ => by
  rcases constants with rfl | rfl
  · exact ⟨by simp only [proved]; refine ⟨?_, ?_, le_rfl, ?_, ?_⟩ <;> positivity, grid,
      Plan.bridge C (engine Z dS) K Z dS c tries cert, Gamma.factor C _ tries grid fun l =>
        (Gamma.capped (engine Z dS) K Z dS c cert l).2.trans (by norm_num), Rows.one_held.1⟩
  · exact Gamma.atPrinted C (engine Z dS) K Z dS c tries grid cert Rows.one_held.2

theorem noise_key : rowsOk.noise.map (·.2.1) = Keep.Noise.law.map ringElement := ext_mean fun g => by
  simp only [mean_map, mean_bind', mean_pure', okErrors, mean_const]; rfl
theorem noise_zero (r) : rowsOk.noise.map (zeroRows · r) = Keep.Noise.law.map ringElement :=
  (PMF.map_comp (fun x : rowsOk.R => x.2.2) _ (·.1 r)).symm.trans ((congrArg _ Rows.noise_tail).trans
    ((ext_mean fun g => by simp only [mean_map, mean_bind, mean_const]).trans (each_at (fun _ => Keep.Noise.law.map ringElement) r)))
theorem noise_lock (r) : rowsOk.noise.map (·.2.2.2 r) = Keep.Noise.law.map LockRing.element :=
  (PMF.map_comp (fun x : rowsOk.R => x.2.2) _ (·.2 r)).symm.trans ((congrArg _ Rows.noise_tail).trans
    ((ext_mean fun g => by simp only [mean_map, mean_bind, mean_const]).trans (each_at (fun _ => Keep.Noise.law.map LockRing.element) r)))

theorem norm_centred (v : Coefficients) : Bind.norm (LockRing.centred (LockRing.element v)) ≤ Bind.norm v := by
  refine sqrt_le_sqrt (sum_le_sum fun k _ => sq_le_sq.2 ?_)
  have := ZMod.natAbs_min_of_le_div_two lockModulus (LockRing.centred (LockRing.element v) k) (v k) (by rw [Rows.centred_cut8, ZMod.coe_valMinAbs])
    (ZMod.natAbs_valMinAbs_le _)
  rw [← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast this
theorem one_row {β : Type} {f : rowsOk.R → β} {g : Coefficients → β} (law : rowsOk.noise.map f = Keep.Noise.law.map g) (c : β → Coefficients)
    (h : ∀ v, Bind.norm (c (g v)) ≤ Bind.norm v) : Range.chance rowsOk.noise (fun e => 700 < Bind.norm (c (f e))) ≤ .ofReal (2 ^ (-1254 : ℝ)) := by
  refine (chance_map rowsOk.noise f fun y => 700 < Bind.norm (c y)).symm.trans_le ?_
  rw [law, chance_map]
  refine ((chance_mono _ fun e _ l => l.trans_le (h _)).trans Keep.Noise.row_tail).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [rpow_def_of_pos two_pos, exp_le_exp]; linarith [log_two_lt_d9]
theorem sizes : Sizes := fun K Z dS H t n bad R zero => by
  refine (keys_le (B' := fun _ => False) (F := fun _ => False) (G := fun e : rowsOk.R =>
    (∃ r, 700 < Bind.norm (centre (zeroRows e r))) ∨ ∃ r, 700 < Bind.norm (LockRing.centred (e.2.2.2 r))) fun κ _ b => .inr (.inr ?_)).trans ?_
  · by_contra! no
    refine b ⟨fun r => ?_, fun r => ?_⟩
    · have := within_red (b := 42200 / realQ) ((no.1 r).trans (by norm_num [realQ]))
      rw [Keep.red_centre] at this
      rw [zero, phase_zero]; exact this
    · have := (Bind.norm_sq _).ge.trans (pow_le_pow_left₀ (Bind.norm_nonneg' _) (no.2 r) 2)
      exact_mod_cast this.trans (show _ ≤ (42200 : ℝ) ^ 2 by norm_num)
  · have none {α : Type} (p : PMF α) : Range.chance p (fun _ => False) = 0 := by simp [Range.chance]
    have a := Range.chance_exists_le _ _ _ fun r => one_row (noise_zero r) centre norm_centre
    have b := Range.chance_exists_le _ _ _ fun r => one_row (noise_lock r) LockRing.centred norm_centred
    rw [none, none, zero_add, zero_add]
    refine ((chance_or ..).trans (add_le_add a b)).trans ?_
    rw [← add_mul, ← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      show (-1248 : ℝ) = (6 : ℕ) + -1254 by norm_num, rpow_add two_pos, rpow_natCast]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
theorem exact_of {K : ℕ} {Z : Rejection.Band K} {dS : Fin K → ℂ} {H : Host (engine Z dS)} {t n bad} {κ : Up.Keys (engine Z dS)} (h : Drawn κ)
    (light : ∀ k, ∑ i, κ.k.D k i ^ 2 ≤ 729) (row : ¬ 700 < Bind.norm (centre (error κ κ.table).2.1)) {d} (hd : d.2.1 = 0)
    (short : ∀ r, ∑ i, Rows.locks (error κ (added κ.table d)) r i ^ 2 ≤ 42200 ^ 2)
    (p : ∀ j, Promises (H.at j) { κ with table := added κ.table d }) (p' : Products H { κ with table := added κ.table d }) : (setup H t n bad).Exact { κ with table := added κ.table d } := by
  have const := (junked K Z dS H t n bad).2 { κ with table := added κ.table d }
  have less (a : ℝ) : (2 : ℝ) ^ a / 16 = 2 ^ (a - 4) := by rw [rpow_sub two_pos]; norm_num
  refine ⟨(p 0).cert, fun α k c j ok hc => ⟨?_, fun g => ?_⟩, switched K Z dS H t n bad { κ with table := added κ.table d } h.ternary short,
    row_met h row hd, fun k => ⟨h.small k, light k, Lock.support.2.1 _ (Up.Sums.Wit.of_each h.2.1 k)⟩, p'⟩
  · have := const _ _ _ _ (by positivity) light ((p j).const α k c ok hc).1
    rwa [less, show (-118.55 : ℝ) - 4 = -122.55 by norm_num] at this
  · have := const _ _ _ _ (by positivity) light (((p j).const α k c ok hc).2 g)
    rwa [less, show (-123.9 : ℝ) - 4 = -127.9 by norm_num] at this
theorem narrowed : Narrowed := fun K Z dS H t n bad e R spare kept => by
  have rest := add_le_add lanes_long ((one_row noise_key centre norm_centre).trans (two_le (b := -195) (by norm_num)))
  rw [twice, show (-195 : ℝ) + 1 = -194 by norm_num] at rest
  refine (keys_le fun κ h b => ?_).trans ((add_le_add kept.2 rest).trans (ENNReal.ofReal_add kept.1 (by positivity)).ge)
  by_contra! no
  exact b ⟨fun d hd short => exact_of h no.2.1 no.2.2.not_gt (hd.elim (· ▸ rfl) (spare d)) short.2 (no.1 d hd short).1 (no.1 d hd short).2⟩

theorem handed : Handed := fun _ K Z dS _ H t n bad R e _ ready room most lo hi spare kept =>
  ⟨⟨fun r => fits K Z dS H _ _ _ (room r).1 ((room r).2.1.trans most) (room r).2.2, fun r => (room r).2.1, most⟩, ready.tries,
    (by decide : 10 ≤ 11).trans ready.grid, narrowed K Z dS H t n bad e R spare kept, add_nonneg kept.1 (by positivity), lo, hi⟩
end Graupel.Proof.Two.Actual
