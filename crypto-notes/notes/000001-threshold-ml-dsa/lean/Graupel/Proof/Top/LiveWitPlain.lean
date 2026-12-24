import Graupel.Proof.GPlanWitRun
import Graupel.Proof.HeadPoly
import Graupel.Proof.RealWitRing
import Graupel.Proof.RoundLemma
import Graupel.Proof.RowsSlots
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Liveness
open Graupel.Proof
/-! # Graupel: a seed and streams at which the nonce is 0 and the rejection test accepts, and coins that give no noise -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common
open Graupel (entry signs)
set_option maxRecDepth 100000

/-! ## The generator -/
/-- The seed is 1 on the last 20 rows of its first part, and 0 elsewhere. -/
def seed : GeneratorSeed := fun b r _ => if b = 0 ∧ 40 ≤ r.val then (1, 0) else 0
/-- The streams are 0 but for one row of the third output. -/
def streams : Streams := fun i g row _ => if i = 2 ∧ g = 0 ∧ row = 0 then (75, 0) else 0
theorem traced_eq (i r a) : residue seed streams i r a = if i = 2 ∧ 40 ≤ r.val then 150 else 0 := by
  have zero (y : SlotField) : SlotField.times 0 y = 0 := by simp [SlotField.times]
  rw [residue, sum_eq_single 0 (fun g _ h => by simp [streams, h, zero]) (by simp),
    sum_eq_single 0 (fun b _ h => sum_eq_zero fun d _ => by
      rw [streams, if_neg fun e => h (Fin.ext (by have := congrArg Fin.val e.2.2; simp only [Fin.val_zero] at this ⊢; omega)), zero])
      (by simp),
    sum_eq_single 0 (fun d _ h => by
      rw [streams, if_neg fun e => h (Fin.ext (by have := congrArg Fin.val e.2.2; simp only [Fin.val_zero] at this ⊢; omega)), zero])
      (by simp)]
  by_cases u : i = 2 <;> by_cases v : 40 ≤ r.val <;> simp [streams, seed, u, v, SlotField.times]
  norm_num
/-- The outputs of the step maps: 10 at the third output on the last 20 rows, and 0 elsewhere. -/
def plain : PlainBlock := fun j _ π => if π = 1 ∧ 40 ≤ j.1.val then (10, 0) else 0
theorem generate_eq : generate seed streams = plain := by
  funext j t π
  simp only [generate, residues, residues, traced_eq, plain]
  by_cases v : 40 ≤ j.1.val <;> simp only [v, and_true, and_false, if_false] <;> revert π <;> decide +kernel
theorem entry_eq (z s i) : entry plain z s i = if i = 2 ∧ z = 2 then 10 else 0 := by
  have := s.1.isLt
  have := z.isLt
  simp only [entry, plain, Fin.ext_iff, Fin.val_one, Fin.val_two]
  split_ifs <;> first | rfl | omega
theorem pv_eq (n s) : arrayW plain n s = if n = 8 then 10 else 0 := by
  simp only [arrayW, entry_eq]; revert n; decide +kernel
theorem nonce_eq (k) : nonce plain k = 0 := by
  have w : mixInput plain = 0 := by funext w s; simp only [mixInput, pv_eq, Pi.zero_apply]; revert w; decide +kernel
  have m : mix 0 = 0 := by simpa using Plan.mixed_add 0 0
  exact Prod.ext (funext fun _ => by simp [nonce, nonceCoefficient, w, m])
    (funext fun _ => by simp [nonce, nonceCoefficient, w, m])
theorem accepts_plain (k c) : (rejectionTest plain k c 0 0).2 (rangeOf (rejectionTest plain k c 0 0).1) := by
  have t (x) : logRatio x c 0 0 = 0 := by simp [logRatio, Plan.paired_zero]
  have s (x) : signs plain 3 x = 1 := prod_eq_one fun z _ => by simp only [entry_eq]; revert z; decide +kernel
  have i : maskBits plain k = 0 := by simp [maskBits, s]
  simp only [rejectionTest, rejectionTest, t, i, exponentialNoise, pv_eq]
  decide +kernel
/-- The dealer can draw the seed. -/
theorem seed_mem : ∃ x ∈ rowsSk.secret.support, seedOf x = seed := by
  obtain ⟨S, hS⟩ := (partsOf sparseTernary).support_nonempty
  obtain ⟨v, hv⟩ := Rows.slots_held.2.2.1 S seed
  exact ⟨(S, v), (PMF.mem_support_bind_iff ..).2 ⟨S, hS, (PMF.mem_support_bind_iff ..).2 ⟨v, Plan.Wit.mem_each fun _ =>
    Plan.Wit.mem_each fun _ => Plan.Wit.mem_each fun _ => Actual.Wit.gauss_mem (by norm_num) _,
    (PMF.mem_support_pure_iff ..).2 rfl⟩⟩, hv⟩

/-! ## Noise -/
/-- Each entry of the sampler's table is less than half of the range. -/
theorem entry_lt (s : ℝ) (K n : ℕ) {k : ℕ} (h : 1 ≤ k) : 2 * tableEntry s K n k < 256 ^ n := by
  have r0 (j) : 0 ≤ gaussWeight s j := (Real.exp_pos _).le
  have all : 0 ≤ ∑ j ∈ Icc 1 K, gaussWeight s j := sum_nonneg fun j _ => r0 j
  have Z : 0 < gaussMass s K := by rw [gaussMass]; linarith
  have le : (tableEntry s K n k : ℝ) ≤ 256 ^ n * (∑ j ∈ Icc 1 K, gaussWeight s j) / gaussMass s K := by
    rw [tableEntry, Nat.cast_sum, mul_sum, sum_div]
    exact (sum_le_sum fun j _ => Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (r0 j)) Z.le)).trans
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left h) fun j _ _ => div_nonneg (mul_nonneg (by positivity) (r0 j)) Z.le)
  rw [le_div_iff₀ Z, gaussMass] at le
  have pos : (0 : ℝ) < 256 ^ n := by positivity
  have : (2 * tableEntry s K n k : ℝ) < 256 ^ n := by
    by_contra! no
    nlinarith [mul_le_mul_of_nonneg_right no all]
  exact_mod_cast this
theorem scan_full : tableScan (fun _ => 255) = 0 := by
  have x : ∑ i : Fin 16, (255 : Fin 256).val * 256 ^ i.val = 256 ^ 16 - 1 := by decide +kernel
  have none : #{k ∈ Icc 1 155 | (256 ^ 16 - 1) / 2 < tableEntry 13.2 155 16 k} = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun k h => by have := entry_lt 13.2 155 16 (mem_Icc.1 h).1; omega)
  simp only [tableScan, tableScan, x, none, Nat.cast_zero, neg_zero, ite_self]
/-- The bytes that give the noise 0. -/
def silent : NoiseBytes := fun _ _ => 255
theorem value_silent (d : Noise) : d.value silent = 0 := sum_eq_zero fun _ _ => (congrArg _ scan_full).trans (mul_zero _)
/-- With no noise, the sampler only rounds. -/
theorem added_le (E : Evaluator) (d m x) : |added E d m x silent| ≤ 1 / 2 := by
  have pos : (0 : ℝ) < 2 ^ d.bits := by positivity
  rw [added, smudge, value_silent, Round.out_eq, Int.cast_zero, add_zero, add_div, div_right_comm, div_self pos.ne',
    abs_le]
  constructor <;> linarith [Int.floor_le ((E.scaled d.bits m x : ℝ) / 2 ^ d.bits + 1 / 2),
    Int.lt_floor_add_one ((E.scaled d.bits m x : ℝ) / 2 ^ d.bits + 1 / 2)]
theorem sum_added_le (E : Evaluator) (S : Finset Party) (d m) (x : Party → ZQ) : |∑ j ∈ S, added E d m (x j) silent| ≤ #S / 2 :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => added_le E d m (x j)).trans_eq (by rw [nsmul_eq_mul]; ring))
theorem smudge_zero {E : Evaluator} (h : ∀ k m, E.scaled k m 0 = 0) (d m) : smudge E d m 0 silent = 0 := by
  have pos : (0 : ℝ) < 2 ^ d.bits := by positivity
  rw [smudge, value_silent, h, Round.out_eq, Int.cast_zero, add_zero, zero_add, div_right_comm, div_self pos.ne']
  norm_num

/-! ## The offset and the hint -/
theorem rot_single (g : ZMod 512) (p i : Fin (5 * 256)) : ∃ u : ℤ, |u| ≤ 1 ∧ rot g (Pi.single p 1 : Vec 5 Fq) i = u := by
  obtain ⟨⟨j, e⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [rot, scale, ringMul, sum_eq_single e (fun e' _ h => by rw [Pi.single_eq_of_ne (by simp [h]), mul_zero]) (by simp),
    Pi.single_apply]
  split_ifs
  all_goals first | (use 0; simp; done) | (use 1; simp; done) | (use -1; simp)
theorem offset_short (k) : size (centred (offset k)) ≤ 2 := Finset.sup_le fun i _ => by
  obtain ⟨u, hu, e⟩ := rot_single (k.val : ZMod 512) 0 i
  obtain ⟨u', hu', e'⟩ := rot_single (k.val / 512 : ℕ) 256 i
  have := ZMod.natAbs_min_of_le_div_two q (offset k i).valMinAbs (u + u')
    (by rw [ZMod.coe_valMinAbs, offset, Pi.add_apply, e, e', Int.cast_add]) (ZMod.natAbs_valMinAbs_le _)
  rw [abs_le] at hu hu'
  show (offset k i).valMinAbs.natAbs ≤ 2
  omega
theorem scale_zero {n : ℕ} (c : Challenge) : scale c (0 : Vec n Fq) = 0 := funext fun _ => by simp [scale, ringMul]
theorem app_zero (v : Vec 5 Fq) : Mat.app 0 v = 0 := funext fun _ => by simp [Mat.app, ringMul]
theorem modq_zero {n : ℕ} : modq (0 : Vec n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem round_zero : round14 0 = 0 := funext fun _ => by
  simp only [round14, roundTo, Pi.zero_apply]; decide +kernel
theorem high_zero : high 0 = 0 := funext fun _ => by simp only [high_form, Pi.zero_apply]; decide +kernel
theorem highPart_zero (k) : highPart 0 0 k = 0 := by
  have z (j) : column 0 j = 0 := rfl
  funext i
  simp only [highPart, roundedHigh, offsetPoint, z, rot, scale_zero, round_zero, add_zero, Pi.zero_apply]
  decide +kernel
end Graupel.Live
