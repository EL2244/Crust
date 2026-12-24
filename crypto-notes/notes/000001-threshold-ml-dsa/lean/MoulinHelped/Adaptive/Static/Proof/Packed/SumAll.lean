-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SumAll`.
import Moulin.Proof.Chain.DitherSplit
import MoulinHelped.Adaptive.Static.Model.Steps
import MoulinHelped.Proof.Packed.SumLaw
open Common Moulin Moulin.Sampler MoulinMajority.IdealSigner
noncomputable section
set_option exponentiation.threshold 400
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Round
open MoulinHelped.Round
open Classical Finset Shared.Games Moulin.Proof Real
open Shared.Games.Engine (Near J)
open Moulin.Sampler (weights w)
open Moulin.Proof.Chain.Dither (squares chain chain_pos)
open scoped ENNReal
variable {G : Setup}

def Narrow (f : ℕ) (d e : ℕ × ℕ) : Prop :=
  1 ≤ e.1 ∧ e.1 ≤ 20 ∧ 0 < e.2 ∧ e.2 ≤ w (e.1 + 1) ∧ 1 ≤ squares d ∧ 1 ≤ squares e ∧ squares d < (f + 1) * squares e
instance (f d e) : Decidable (Narrow f d e) := by unfold Narrow; infer_instance
theorem premises : ∀ f < 64, 1 ≤ f → Narrow f Class.c32.row.d1 (narrowChain f Class.c32.row.d1) ∧
    Narrow f Class.c32.row.d2 (narrowChain f Class.c32.row.d2) := by decide +kernel
theorem Narrow.short {f d e} (h : Narrow f d e) : (weights e.1 e.2).length ≤ 21 := by
  have := h.2.1
  unfold weights; split_ifs <;> simp <;> omega
theorem dev_sq (d : ℕ × ℕ) : dev d ^ 2 = 13.2 ^ 2 * squares d := by
  have := Chain.Dither.width_sq d
  have P : (Moulin.P : ℝ) ^ 2 ≠ 0 := by norm_num
  rwa [Chain.width, div_pow, div_left_inj' P] at this
theorem dev_nonneg (d : ℕ × ℕ) : 0 ≤ dev d := by unfold dev spread; positivity
theorem five_le_dev {d : ℕ × ℕ} (h : 1 ≤ squares d) : 5 ≤ dev d := by
  have : (1 : ℝ) ≤ squares d := by exact_mod_cast h
  exact (pow_le_pow_iff_left₀ (by norm_num) (dev_nonneg d) two_ne_zero).1 (by rw [dev_sq]; nlinarith)
theorem Narrow.near {f d e} (h : Narrow f d e) : Engine.Near (wide e) (dev e) chain := by
  have one (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  exact (Engine.laws.2 e.1 e.2 h.1 h.2.2.2.1).mono (mul_le_mul (pow_le_pow_right₀ (one _) h.short)
    (pow_le_pow_right₀ (one _) (by have := h.short; omega)) (by positivity) (by positivity))

def value : ℝ := chain ^ 64 * J 3 ^ 63 * (1 + 1 / 2 ^ 250)
theorem one_le_chain : 1 ≤ chain :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
theorem Narrow.sum_le {f d e} (h : Narrow f d e) (hf : f < 64) (z : ℤ) : MoulinHelped.Round.sumLaw (wide e) (f + 1) z ≤
    .ofReal value * MoulinHelped.Round.conv (gauss (dev d) 0) (gauss (√((f + 1) * dev e ^ 2 - dev d ^ 2)) 0) z := by
  obtain ⟨-, -, -, -, hd, he, more⟩ := id h
  have more' : (squares d : ℝ) + 1 ≤ (f + 1) * squares e := by exact_mod_cast more
  have gap : 25 ≤ (f + 1) * dev e ^ 2 - dev d ^ 2 := by rw [dev_sq, dev_sq]; nlinarith
  have e5 := five_le_dev he
  have e5' : 5 ≤ √((f + 1) * dev e ^ 2 - dev d ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have J1 := Engine.one_le_J 3
  refine (MoulinHelped.Round.near_sum h.near e5 f z).trans ((mul_le_mul_right (MoulinHelped.Round.split (five_le_dev hd) e5'
    (Real.sqrt_pos.2 (by positivity)) ?_ z) _).trans ?_)
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]; push_cast; ring
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := chain_pos; positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ one_le_chain (by omega))
      (pow_le_pow_right₀ J1 (by omega)) (by positivity) (by have := chain_pos; positivity)) (by positivity))) _
theorem value_le : value ^ (2816 * 32) ≤ exp (2 ^ (-76.4 : ℝ)) := by
  have up (x : ℝ) : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  have a : (2 : ℝ) ^ (-104.04 : ℝ) ≤ 1 / 2 ^ 104 := Engine.rpow_le (e := 104.04) (by norm_num)
  have b : (2 : ℝ) ^ (-104.61 : ℝ) ≤ 0.7072 / 2 ^ 104 := by
    refine (rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (-104.61 : ℝ) ≤ -209 / 2)).trans ?_
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [← rpow_natCast, ← rpow_mul zero_le_two, show (-209 / 2 * (2 : ℕ) : ℝ) = -(209 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  have c : 0.7578 / 2 ^ 76 ≤ (2 : ℝ) ^ (-76.4 : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).1 ?_
    rw [← rpow_natCast ((2 : ℝ) ^ _), ← rpow_mul zero_le_two, show (-76.4 * (5 : ℕ) : ℝ) = -(382 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  have j : J 3 ≤ 1 + 1 / 2 ^ 249 := by
    have := Engine.delta_three
    unfold J; rw [Engine.delta_eq]; norm_num at this ⊢; linarith
  have ch : chain ≤ exp (35.144 / 2 ^ 104) := calc
    _ ≤ exp (1 / 2 ^ 104) ^ 21 * exp (0.7072 / 2 ^ 104) ^ 20 := by
        unfold chain; gcongr
        exacts [(add_le_add_right a 1).trans (up _), (add_le_add_right b 1).trans (up _)]
    _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have v : value ≤ exp (64 * (35.144 / 2 ^ 104) + 64 / 2 ^ 249) := calc
    _ ≤ exp (35.144 / 2 ^ 104) ^ 64 * exp (1 / 2 ^ 249) ^ 63 * exp (1 / 2 ^ 249) := by
        have := chain_pos; have := Engine.one_le_J 3
        unfold value; gcongr
        exacts [j.trans (up _), le_trans (by norm_num) (up _)]
    _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
  have v0 : 0 ≤ value := by have := chain_pos; have := Engine.one_le_J 3; unfold value; positivity
  refine (pow_le_pow_left₀ v0 v _).trans ?_
  rw [← exp_nat_mul]
  exact exp_le_exp.2 (le_trans (by norm_num) c)
theorem f_range {t : Task G} (hG : G.Ok) (ht : t.Ok) : 1 ≤ t.f ∧ t.f < 64 := by
  obtain ⟨j, hj⟩ := ht.2.1
  obtain ⟨h3, hn, -⟩ := (hG.2 t.committee).2.2.resolve_left (Finset.ne_empty_of_mem (ht.1 hj))
  have : #(G.members t.committee) ≤ #(Icc 1 128) := card_le_card_of_injOn G.point (fun i _ => by simpa using hG.1 i) (hG.2 t.committee).1.injOn
  simp only [Nat.card_Icc] at this
  unfold Setup.minBatch at hn
  unfold Task.f; omega
variable {t : Task G} (hc : G.params t.committee = .c32) (hf : 1 ≤ t.f ∧ t.f < 64)
include hc hf
theorem narrow_facts : Narrow t.f t.row.d1 t.roundingRow.d1 ∧ Narrow t.f t.row.d2 t.roundingRow.d2 := by
  simp only [Task.row, Task.roundingRow, Setup.roundingRow, hc]
  exact premises t.f hf.2 hf.1
theorem summed_le (x : Pair) : t.summed x ≤ .ofReal value ^ 2816 * t.blurred x := by
  obtain ⟨a, b⟩ := narrow_facts hc hf
  have l : t.summed = MoulinHelped.Round.prodLaw (MoulinHelped.Round.sumLaw (wide t.roundingRow.d1) (t.f + 1)) (MoulinHelped.Round.sumLaw (wide t.roundingRow.d2) (t.f + 1)) := MoulinHelped.Round.prodLaw_sum ..
  have r : t.blurred = _ := Eq.trans (by simp only [Task.blurred, MoulinHelped.Round.conv]; rfl) (MoulinHelped.Round.prodLaw_conv (gauss (dev t.row.d1) 0) (gauss (dev t.row.d2) 0)
    (gauss (√((t.f + 1) * dev t.roundingRow.d1 ^ 2 - dev t.row.d1 ^ 2)) 0) (gauss (√((t.f + 1) * dev t.roundingRow.d2 ^ 2 - dev t.row.d2 ^ 2)) 0))
  rw [l, r]
  exact MoulinHelped.Round.prodLaw_le (a.sum_le hf.2) (b.sum_le hf.2) x
theorem batch_le (F : (Fin 32 → Pair) → ℝ≥0∞) : mean (each 32 fun _ => t.summed) F ≤
    .ofReal (exp (2 ^ (-76.4 : ℝ))) * mean (each 32 fun _ => t.blurred) F := by
  have v0 : 0 ≤ value := by have := chain_pos; have := Engine.one_le_J 3; unfold value; positivity
  refine (Chain.Dither.mean_each_le (c := .ofReal value ^ 2816) (fun _ F => ?_) F).trans (mul_le_mul_left ?_ _)
  · rw [mean, mean, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun x => (mul_le_mul_left (summed_le hc hf x) _).trans_eq (mul_assoc ..)
  · rw [← pow_mul, ← ENNReal.ofReal_pow v0]; exact ENNReal.ofReal_le_ofReal value_le

omit hf in
theorem residue_shift (x a : Both Fp) (d ρ : Pair) :
    residue t.row (x - a) (d + ρ) = residue t.row (x - (a - unlift t.row ρ)) d := by
  have e : t.row = Class.c32.row := by rw [Task.row, hc]
  have n1 : ((q : ℕ) : Fp) * (Class.c32.row.lift1 : ℕ) ≠ 0 := by decide +kernel
  have n2 : ((q : ℕ) : Fp) * (Class.c32.row.lift2 : ℕ) ≠ 0 := by decide +kernel
  have one {c : Fp} (hc : c ≠ 0) (x a d ρ : Fp) : -c * (x - a) - (d + ρ) = -c * (x - (a - ρ / c)) - d := by field_simp; ring
  rw [e]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp only [residue] <;> congr 1 <;>
    simp only [unlift, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply, Int.cast_add]
  exacts [one n1 .., one n2 ..]
omit hc hf in
theorem residue_shift' (t : Task G) (x a : Both Fp) (d ρ : Pair) :
    residue t.row (x - a) (d + ρ) = residue t.row (x - (a - unlift t.row ρ)) d := by
  have n : ∀ c : Proof.Class, ((q : ℕ) : Fp) * (c.row.lift1 : ℕ) ≠ 0 ∧ ((q : ℕ) : Fp) * (c.row.lift2 : ℕ) ≠ 0 := fun c => by
    cases c <;> decide +kernel
  have one {c : Fp} (hc : c ≠ 0) (x a d ρ : Fp) : -c * (x - a) - (d + ρ) = -c * (x - (a - ρ / c)) - d := by field_simp; ring
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp only [residue] <;> congr 1 <;>
    simp only [unlift, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply, Int.cast_add]
  exacts [one (n _).1 .., one (n _).2 ..]
omit hc hf in
theorem mean_blurred (t : Task G) (F : (Fin 32 → Pair) → ℝ≥0∞) : mean (each 32 fun _ => t.blurred) F =
    mean (each 32 fun _ => normal (dev t.row.d1) (dev t.row.d2)) fun δ => mean (each 32 fun _ => t.excess) fun R => F (δ + R) := by
  have e : t.blurred = MoulinHelped.Round.conv (normal (dev t.row.d1) (dev t.row.d2)) t.excess := by simp only [Task.blurred, MoulinHelped.Round.conv]; rfl
  rw [e, MoulinHelped.Round.each_conv, MoulinHelped.Round.conv, mean_bind]
  exact congrArg _ (funext fun δ => mean_map ..)
end MoulinHelped.Adaptive.Round
