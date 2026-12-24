import Graupel.Proof.Delivery.TieCloseMean
import Graupel.Proof.Delivery.TieCloseVec
open Graupel.Proof Graupel.Proof.Flood
/-! # Graupel: the real summed shares and those in the clear have nearly one law -/
noncomputable section
namespace Graupel.Luck.Close
open Classical Finset Function Common Graupel.Live
open Common (avg)
open Graupel.Proof.Flood (Div)
open Graupel.NoiseDraw (bits)
open scoped ENNReal

/-- The ideal draws of both parts. -/
def idealVec (η : ℕ) (r : RealPair) : PMF ((Fin (5 * 256) → Fq) × (Fin (6 * 256) → Fq)) :=
  pairLaw (each _ fun i => idealLaw .wide η (r.1 i)) (each _ fun i => idealLaw .narrow η (r.2 i))
/-- The summed shares of both parts, for the integer centres C1 and C2. -/
def vecLaw (S : Finset Party) (C1 : Fin (5 * 256) → Party → ℤ) (C2 : Fin (6 * 256) → Party → ℤ) :
    PMF ((Fin (5 * 256) → Fq) × (Fin (6 * 256) → Fq)) :=
  pairLaw (each _ fun i => coordLaw .wide S (C1 i)) (each _ fun i => coordLaw .narrow S (C2 i))
/-- The centres in the clear: the least signer holds the scaled value. -/
def simC (S : Finset Party) (b : ℕ) {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (j : Party) : ℤ :=
  if IsLeast (S : Set Party) j then round (2 ^ b * v i) else 0

/-- One part, coefficient by coefficient, against the ideal draws at the centres X. -/
theorem part_div (d : NoiseDraw) {n : ℕ} {S : Finset Party} (hS : S.Nonempty) (C : Fin n → Party → ℤ) (X x : Fin n → ℝ)
    (c : Fin n → Party → ℝ) (M : Fin n → ℤ) (hC : ∀ i, ∀ j ∈ S, |(C i j : ℝ) - 2 ^ bits d * c i j| ≤ 2)
    (sum : ∀ i, ∑ j ∈ S, c i j = X i + M i * q + x i) :
    Flood.Div 4096 (each n fun i => coordLaw d S (C i)) (each n fun i => idealLaw d #S (X i))
      (∑ i, cost d #S (x i)) :=
  Flood.Div.each (by norm_num) fun i => by
    have := coord_div d hS (hC i) (sum i)
    rwa [idealLaw_shift d (card_pos.2 hS)] at this
theorem sum_lead {S : Finset Party} (hS : S.Nonempty) (v : ℝ) :
    ∑ j ∈ S, (if IsLeast (S : Set Party) j then v else 0) = v := by
  have m := S.min'_mem hS
  have least : ∀ j, IsLeast (S : Set Party) j ↔ j = S.min' hS := fun j =>
    ⟨fun h => le_antisymm (h.2 (mem_coe.2 m)) (S.min'_le j (mem_coe.1 h.1)), fun e => e ▸ ⟨mem_coe.2 m, fun i h => S.min'_le i h⟩⟩
  simp only [least]
  rw [sum_ite_eq' S (S.min' hS) fun _ => v, if_pos m]
theorem lead_near (b : ℕ) (S : Finset Party) (v : ℝ) (j : Party) :
    |((if IsLeast (S : Set Party) j then round (2 ^ b * v) else 0 : ℤ) : ℝ) - 2 ^ b * (if IsLeast (S : Set Party) j then v else 0)| ≤ 2 := by
  split_ifs
  · rw [abs_sub_comm]; exact (abs_sub_round _).trans (by norm_num)
  · simp
theorem costs_sum (d : NoiseDraw) (hd : d = .wide ∨ d = .narrow) {S : Finset Party} (hS : S.Nonempty)
    (h : #S ≤ 128) {n : ℕ} (x : Fin n → ℝ) : ∑ i, cost d #S (x i) ≤ n / 2 ^ 88 + (∑ i, x i ^ 2) / 2 ^ 7 := by
  refine (sum_le_sum fun i _ => cost_le d hd (one_le_card.2 hS) h (x i)).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]; ring

theorem sim_div {S : Finset Party} (hS : S.Nonempty) (h : #S ≤ 128) (r : RealPair) :
    Flood.Div 4096 (vecLaw S (simC S (bits .wide) r.1) (simC S (bits .narrow) r.2)) (idealVec #S r) (1 / 2 ^ 76) := by
  refine (Div.pair (by norm_num) (part_div .wide hS _ r.1 0 (fun i j => if IsLeast (S : Set Party) j then r.1 i else 0) 0
    (fun i j _ => lead_near _ S _ j) fun i => by simp [sum_lead hS])
    (part_div .narrow hS _ r.2 0 (fun i j => if IsLeast (S : Set Party) j then r.2 i else 0) 0
    (fun i j _ => lead_near _ S _ j) fun i => by simp [sum_lead hS])).mono (by norm_num) ?_
  have a := costs_sum .wide (.inl rfl) hS h (0 : Fin (5 * 256) → ℝ)
  have b := costs_sum .narrow (.inr rfl) hS h (0 : Fin (6 * 256) → ℝ)
  simp only [Pi.zero_apply, sum_const_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at a b
  have n : (5 * 256 : ℕ) / (2 : ℝ) ^ 88 + (6 * 256 : ℕ) / 2 ^ 88 ≤ 1 / 2 ^ 76 := by norm_num
  simp only [Pi.zero_apply] at a b ⊢
  linarith
theorem real_div {S : Finset Party} (hS : S.Nonempty) (h : #S ≤ 128) (r : RealPair)
    (C : ℕ → Fin (5 * 256 + 6 * 256) → Party → ℤ) (e : Fin (5 * 256 + 6 * 256) → ℝ)
    (he : ∑ i, e i ^ 2 ≤ (2 ^ (-121.5 : ℝ)) ^ 2)
    (cen : ∀ (b : ℕ) i, ∃ (c : Party → ℝ) (M : ℤ), (∀ j, |(C b i j : ℝ) - 2 ^ b * c j| ≤ 2) ∧
      ∑ j ∈ S, c j = Fin.append r.1 r.2 i + M * q + q * e i) :
    Flood.Div 4096 (vecLaw S (fun i => C (bits .wide) (i.castAdd _)) (fun i => C (bits .narrow) (i.natAdd _))) (idealVec #S r)
      (1 / 2 ^ 76) := by
  choose c M hc hs using cen
  refine (Div.pair (by norm_num) (part_div .wide hS _ r.1 (fun i => q * e (i.castAdd _)) (fun i => c _ (i.castAdd _))
    (fun i => M _ (i.castAdd _)) (fun i j _ => hc _ _ j) fun i => by rw [hs, Fin.append_left])
    (part_div .narrow hS _ r.2 (fun i => q * e (i.natAdd _)) (fun i => c _ (i.natAdd _)) (fun i => M _ (i.natAdd _))
    (fun i j _ => hc _ _ j) fun i => by rw [hs, Fin.append_right])).mono (by norm_num) ?_
  have a := costs_sum .wide (.inl rfl) hS h fun i : Fin (5 * 256) => q * e (i.castAdd _)
  have b := costs_sum .narrow (.inr rfl) hS h fun i : Fin (6 * 256) => q * e (i.natAdd _)
  have split : ∑ i : Fin (5 * 256), (q * e (i.castAdd _)) ^ 2 + ∑ i : Fin (6 * 256), (q * e (i.natAdd _)) ^ 2 =
      (q : ℝ) ^ 2 * ∑ i, e i ^ 2 := by
    rw [Fin.sum_univ_add (fun i => e i ^ 2), mul_add, mul_sum, mul_sum]; simp only [mul_pow]
  have tiny : ((2 : ℝ) ^ (-121.5 : ℝ)) ^ 2 ≤ 1 / 2 ^ 240 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have qq : ((q : ℕ) : ℝ) ^ 2 ≤ 2 ^ 47 := by norm_num [q]
  have le : (q : ℝ) ^ 2 * ∑ i, e i ^ 2 ≤ 2 ^ 47 * (1 / 2 ^ 240) :=
    mul_le_mul qq (he.trans tiny) (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have n : (5 * 256 : ℕ) / (2 : ℝ) ^ 88 + (6 * 256 : ℕ) / 2 ^ 88 + 2 ^ 47 * (1 / 2 ^ 240) / 2 ^ 7 ≤ 1 / 2 ^ 76 := by norm_num
  have add : (∑ i : Fin (5 * 256), (q * e (i.castAdd _)) ^ 2) / 2 ^ 7 + (∑ i : Fin (6 * 256), (q * e (i.natAdd _)) ^ 2) / 2 ^ 7
      ≤ 2 ^ 47 * (1 / 2 ^ 240) / 2 ^ 7 := by
    rw [← add_div, split]; exact div_le_div_of_nonneg_right le (by norm_num)
  linarith
/-- Both laws lie near one ideal law, so their means differ by at most 2^-36. -/
theorem means {β : Type} [Fintype β] {P P' I : PMF β} (h : Flood.Div 4096 P I (1 / 2 ^ 76)) (h' : Flood.Div 4096 P' I (1 / 2 ^ 76))
    (φ : β → ℝ≥0∞) (hφ : ∀ b, φ b ≤ 1) : avg P φ ≤ avg P' φ + 1 / 2 ^ 36 := by
  have two : (1 : ℝ) < 2 := by norm_num
  have δle : ENNReal.ofReal √(Real.exp (1 / 2 ^ 76) - 1) ≤ ENNReal.ofReal (1 / 2 ^ 37) := by
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 1 / 2 ^ 76) (by rw [abs_of_pos (by positivity)]; norm_num))).2
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 76)] at this
    have s : (2 : ℝ) * (1 / 2 ^ 76) ≤ (1 / 2 ^ 37) ^ 2 := by norm_num
    linarith
  have m1 := (mean_close (Flood.Div.lower two (by norm_num) h) φ hφ).1
  have m2 := (mean_close (Flood.Div.lower two (by norm_num) h') φ hφ).2
  have total : ENNReal.ofReal (1 / 2 ^ 37) + ENNReal.ofReal (1 / 2 ^ 37) = 1 / 2 ^ 36 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (1 : ℝ) / 2 ^ 37 + 1 / 2 ^ 37 = 1 / 2 ^ 36 by norm_num,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  calc avg P φ ≤ avg I φ + ENNReal.ofReal (1 / 2 ^ 37) := m1.trans (add_le_add le_rfl δle)
    _ ≤ avg P' φ + ENNReal.ofReal (1 / 2 ^ 37) + ENNReal.ofReal (1 / 2 ^ 37) :=
      add_le_add (m2.trans (add_le_add le_rfl δle)) le_rfl
    _ = _ := by rw [add_assoc, total]
end Graupel.Luck.Close
