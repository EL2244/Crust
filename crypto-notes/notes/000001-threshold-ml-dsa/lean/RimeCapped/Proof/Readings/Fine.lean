import RimeCapped.Proof.Readings.Coarse
/-! # The refinement: its masses, the ideal refinement, and the completed square -/
noncomputable section
namespace RimeCapped
open Finset hiding image
open Classical Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {e N : ℝ}

theorem Fit.share_mem (S : ρ.Side e N) : e ∈ [0, ρ.η] := by
  simp only [Side, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at S ⊢
  exact S.imp (·.1) (·.1)
theorem Fit.gap_pos (F : Fit ρ κ) : 0 < ρ.VA - ρ.VB := sub_pos.2 F.variances.2.2
theorem Fit.narrow_pos (F : Fit ρ κ) (S : ρ.Side e N) : 0 < (1 - e) * ρ.VB :=
  mul_pos (by linarith [F.eta_lt_one, (F.share S).2]) F.variances.2.1
theorem fineVar_eq (ρ : Row) (e : ℝ) : ρ.fineVar e = (1 - e) * ρ.VB * (ρ.VA - ρ.VB) / ((1 - e) * ρ.VB + (ρ.VA - ρ.VB)) := by
  rw [fineVar]; congr 1; ring
theorem Fit.fineVar_pos (F : Fit ρ κ) (S : ρ.Side e N) : 0 < ρ.fineVar e := by
  have := F.narrow_pos S; have := F.gap_pos
  rw [fineVar_eq]; positivity
/-- One number s bounds the fine normalisers at the variances V'' and V', and leaves room under N_B. -/
theorem Fit.fine_bound (F : Fit ρ κ) (S : ρ.Side e N) : ∃ s, 0 ≤ s ∧ s ≤ ρ.NB ∧ (1 + 1 / 2 ^ 20) * (s / ρ.NB) ^ (6 * ρ.m) = 1 ∧
    (∀ a, normaliser ρ.dB (ρ.fineVar e) a ≤ s) ∧ ∀ a, normaliser ρ.dB (ρ.VA - ρ.VB) a ≤ s := by
  obtain ⟨hB, hf⟩ := F.fine
  replace hf := hf e (Fit.share_mem S)
  have m : 6 * ρ.m ≠ 0 := fun z => by have := hf 0; rw [z] at this; norm_num at this
  have b := pow_pos hB (6 * ρ.m)
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ (6 * ρ.m) = ρ.NB ^ (6 * ρ.m) / (1 + 1 / 2 ^ 20) :=
    ⟨_, by positivity, rpow_inv_natCast_pow (by positivity) m⟩
  have k (a) : normaliser ρ.dB (ρ.fineVar e) a ≤ s :=
    le_of_pow_le_pow_left₀ m s0 (by rw [hs, le_div_iff₀' (by norm_num)]; exact hf a)
  refine ⟨s, s0, le_of_pow_le_pow_left₀ m hB.le (by rw [hs]; exact div_le_self b.le (by norm_num)), ?_, k,
    normaliser_le_of (F.narrow_pos S) F.gap_pos (fineVar_eq ρ e ▸ k)⟩
  rw [div_pow, hs]; field_simp
theorem Fit.fine_le (F : Fit ρ κ) (S : ρ.Side e N) (a : ℝ) : normaliser ρ.dB (ρ.fineVar e) a ≤ ρ.NB := by
  obtain ⟨s, -, h, -, k, -⟩ := F.fine_bound S; exact (k a).trans h
theorem Fit.gap_le (F : Fit ρ κ) (a : ℝ) : normaliser ρ.dB (ρ.VA - ρ.VB) a ≤ ρ.NB := by
  obtain ⟨s, -, h, -, -, k⟩ := F.fine_bound ρ.side_signer; exact (k a).trans h
/-- A product over a set of chances of at most s / N_B is at most 1 - 2^-21. -/
theorem keep_prod_le {s : ℝ} (s0 : 0 ≤ s) (hB : 0 < ρ.NB) (hs : (1 + 1 / 2 ^ 20) * (s / ρ.NB) ^ (6 * ρ.m) = 1) (I : Places ρ.m)
    {f : Place → ℝ≥0∞} (h1 : ∀ p ∈ I.1, f p ≤ .ofReal (s / ρ.NB)) (h2 : ∀ p, f p ≤ 1) : ∏ p, f p ≤ .ofReal (1 - 1 / 2 ^ 21) := by
  calc _ ≤ ∏ p ∈ I.1, f p := prod_le_prod_of_subset_of_le_one' (subset_univ _) fun p _ _ => h2 p
    _ ≤ .ofReal (s / ρ.NB) ^ #I.1 := prod_le_pow_card _ _ _ h1
    _ ≤ _ := by
      rw [card_places, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      generalize (s / ρ.NB) ^ (6 * ρ.m) = x at hs
      linarith
theorem drop_of_keep {β : Type} {p : PMF (Option β)} (h : (Option.isSome <$> p) true ≤ .ofReal (1 - 1 / 2 ^ 21)) :
    .ofReal (1 / 2 ^ 21) ≤ p none := by
  rw [none_eq_sub]
  refine le_trans (le_of_eq ?_) (tsub_le_tsub_left h _)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; congr 1; ring

variable (t : Vec 6 Fq) (h : Centre) (F : Fit ρ κ) (I : Places ρ.m)
/-- The ideal refinement reads the index on I alone. -/
theorem idealFiner_congr {k k' : ρ.Index} (e : ∀ p ∈ I.1, k p = k' p) : idealFiner k I = idealFiner k' I := by
  unfold idealFiner
  congr 2; funext p
  split_ifs with c
  · rw [point, point, e p c]
  · rfl
include F
theorem idealFiner_some (k : ρ.Index) (r : Vec 6 ℤ) : idealFiner k I (some r) = ∏ p, if p ∈ I.1 then
    (if OnGrid ρ.dB (point k p + r p) then .ofReal (dens (ρ.VA - ρ.VB) (r p) / ρ.NB) else 0) else ind (r p = 0) := by
  rw [idealFiner, every_each_some]
  refine prod_congr rfl fun p _ => ?_
  split_ifs with c c' <;> simp [roundTo_some F.gap_pos (F.gap_le _), pure, ind, *]
/-- A refinement that can occur is 0 off I, and leads to the fine grid on I. -/
theorem idealFiner_support {k : ρ.Index} {r : Vec 6 ℤ} (hr : idealFiner k I (some r) ≠ 0) (p : Place) :
    (p ∈ I.1 → OnGrid ρ.dB (point k p + r p)) ∧ (p ∉ I.1 → r p = 0) := by
  have := prod_ne_zero_iff.1 (idealFiner_some F I k r ▸ hr) p (mem_univ p)
  refine ⟨fun c => by_contra fun n => this ?_, fun c => by_contra fun n => this ?_⟩ <;> simp [c, n, ind]
/-- The ideal refinement drops with a chance of at least 2^-21. -/
theorem idealFiner_none (k : ρ.Index) : .ofReal (1 / 2 ^ 21) ≤ idealFiner k I none := by
  obtain ⟨s, s0, -, hs, -, b⟩ := F.fine_bound ρ.side_signer
  refine drop_of_keep ((isSome_every_each _).trans_le (keep_prod_le s0 F.fine.1 hs I (fun p c => ?_) fun _ => PMF.coe_le_one _ _))
  rw [if_pos c, isSome_roundTo F.gap_pos (F.gap_le _)]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (b _) F.fine.1.le)
variable (S : ρ.Side e N)
include S
/-- So does the real refinement, at each vector. -/
theorem finer_none (y : Pair) : .ofReal (1 / 2 ^ 21) ≤ finer e A t h y I none := by
  obtain ⟨s, s0, -, hs, b, -⟩ := F.fine_bound S
  refine drop_of_keep ((isSome_every_each _).trans_le (keep_prod_le s0 F.fine.1 hs I (fun p c => ?_) fun _ => PMF.coe_le_one _ _))
  rw [if_pos c, isSome_map, isSome_roundTo (F.fineVar_pos S) (F.fine_le S _)]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (b _) F.fine.1.le)
theorem finer_some (y : Pair) (r : Vec 6 ℤ) : finer e A t h y I (some r) = ∏ p, if p ∈ I.1 then
    (if OnGrid ρ.dB ((image A y - t) p + r p) then .ofReal (dens (ρ.fineVar e)
      (y.2 p + r p - h.2 p - (y.2 p - h.2 p) * ((1 - e) * ρ.VB) / (ρ.VA - e * ρ.VB)) / ρ.NB) else 0) else ind (r p = 0) := by
  rw [finer, every_each_some]
  refine prod_congr rfl fun p _ => ?_
  by_cases c : p ∈ I.1
  · have g : (A.app (modq y.1) - t) p + ((y.2 p + r p : ℤ) : Fq) = (image A y - t) p + r p := by simp [image, modq]; ring
    rw [if_pos c, if_pos c, ← g]
    conv_lhs => rw [← add_sub_cancel_left (y.2 p) (r p)]
    rw [map_some_apply (f := (· - y.2 p)) sub_left_injective, roundTo_some (F.fineVar_pos S) (F.fine_le S _), sub_sub]
    simp only [Int.cast_add]
  · simp [c, pure, ind]
/-- **The completed square.** A keep with r turns the coarse weight into the weight at the lowered Σ(I), times the ideal mass of r. -/
theorem bell_mul_finer {y : Pair} {k : ρ.Index} (hy : image A y = point k + t) (r : Vec 6 ℤ) :
    .ofReal (bell (ρ.broad e) (cast y - h)) * finer e A t h y I (some r) =
      .ofReal (bell (lowered e I) (cast (y.1, y.2 + r) - h)) * idealFiner k I (some r) := by
  have n1 {n : ℕ} (v x : Fin n → ℝ) : 0 ≤ ∏ i, dens (v i) (x i) := prod_nonneg fun _ _ => dens_nonneg _ _
  rw [finer_some t h F I S, idealFiner_some F I, bell, bell, ENNReal.ofReal_mul (n1 _ _), ENNReal.ofReal_mul (n1 _ _), mul_assoc, mul_assoc,
    ENNReal.ofReal_prod_of_nonneg (s := (univ : Finset Place)) fun _ _ => dens_nonneg _ _,
    ENNReal.ofReal_prod_of_nonneg (s := (univ : Finset Place)) fun _ _ => dens_nonneg _ _, ← prod_mul_distrib, ← prod_mul_distrib,
    hy, add_sub_cancel_right]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun p _ => ?_)
  simp only [broad, lowered, var, cast, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, Int.cast_add]
  split_ifs with c c'
  · have := dens_mul_dens (F.narrow_pos S) F.gap_pos (y.2 p - h.2 p) (y.2 p + r p - h.2 p)
    rw [← fineVar_eq, show (1 - e) * ρ.VB + (ρ.VA - ρ.VB) = ρ.VA - e * ρ.VB by ring] at this
    rw [← ENNReal.ofReal_mul (dens_nonneg _ _), ← ENNReal.ofReal_mul (dens_nonneg _ _), ← mul_div_assoc, ← mul_div_assoc, this]
    congr 4 <;> ring
  · simp
  · by_cases z : r p = 0 <;> simp [z]
end RimeCapped
