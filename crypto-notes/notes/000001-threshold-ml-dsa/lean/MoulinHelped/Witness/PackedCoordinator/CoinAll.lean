import MoulinHelped.Witness.Packed.Lucky2
import MoulinHelped.Witness.PackedCoordinator.CoinTop
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Coin
open Classical Finset MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.Halt
open MoulinHelped.Packed.CoordinatorWitness.Show
variable {G : Setup} {t : Task G}
attribute [local irreducible] instFintypeF4 instFintypeF8

section Spikes
variable (a b a1 a2 : Kp) (q : Kq) (c : Fin 8)
theorem E1_at4 : ((spikeP t 0 a + spikeP t 8 b + spikeQ t q) (top t true + 8 + c)).1 = coords b c := by
  simp only [Pi.add_apply, Prod.fst_add, P_same, P_other 0 8 a c (by norm_num), spikeQ_fst, add_zero, zero_add]
theorem E1_at12 : ((spikeP t 0 a + spikeP t 8 b + spikeQ t q) (top t true + 24 + c)).1 = coords 0 c := by
  simp only [Pi.add_apply, Prod.fst_add, P_other 0 24 a c (by norm_num), P_other 8 24 b c (by norm_num), spikeQ_fst,
    add_zero, vals4_zero]
theorem E2_at4 : (spikeP t 16 a1 (top t true + 8 + c)).1 = coords 0 c := by rw [P_other 16 8 a1 c (by norm_num), vals4_zero]
theorem E2_at12 : (spikeP t 16 a1 (top t true + 24 + c)).1 = coords 0 c := by rw [P_other 16 24 a1 c (by norm_num), vals4_zero]
theorem E3_at4 : (spikeP t 24 a2 (top t true + 8 + c)).1 = coords 0 c := by rw [P_other 24 8 a2 c (by norm_num), vals4_zero]
theorem E23_at8 : ((spikeP t 16 a1 + spikeP t 24 a2) (top t true + 16 + c)).1 = coords a1 c := by
  simp only [Pi.add_apply, Prod.fst_add, P_same, P_other 24 16 a2 c (by norm_num), add_zero]
theorem Eall_at0 : (((spikeP t 0 a + spikeP t 8 b + spikeQ t q) + spikeP t 16 a1 + spikeP t 24 a2) (top t true + 0 + c)).1 =
    coords a c := by
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Prod.fst_add, Prod.fst_add, Prod.fst_add, Prod.fst_add,
    P_same, P_other 8 0 b c (by norm_num), P_other 16 0 a1 c (by norm_num), P_other 24 0 a2 c (by norm_num), spikeQ_fst]
  simp only [add_zero]
theorem Eall_at4 : (((spikeP t 0 a + spikeP t 8 b + spikeQ t q) + spikeP t 16 a1 + spikeP t 24 a2) (top t true + 8 + c)).1 =
    coords b c := by
  simp only [Pi.add_apply, Prod.fst_add, P_same, P_other 0 8 a c (by norm_num), P_other 16 8 a1 c (by norm_num),
    P_other 24 8 a2 c (by norm_num), spikeQ_fst, add_zero, zero_add]
theorem Eall_q (c : Fin 16) : (((spikeP t 0 a + spikeP t 8 b + spikeQ t q) + spikeP t 16 a1 + spikeP t 24 a2)
    (2816 * t.candidates + t.macCount.2 + 16 + c)).2 = coordsq q c := by
  simp only [Pi.add_apply, Prod.snd_add, spikeP_snd, spikeQ_at, zero_add, add_zero]
end Spikes

theorem coinsM_of (F : StopFacts) (pass : PassesM) (holds : HoldsShift) (replies : RepliesShift) : CoinsM := by
  intro G t ht r δ i u hr hi
  obtain ⟨shift, hs⟩ := (stopValues F).1 G t ht
  have hz : Sized t := F.sizes G t ht
  have hk := hz.check.2.2.2
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Vals, Δ = Pi.single (2 * attemptGroups t) ((u, 0) : Twin) := ⟨_, rfl⟩
  have htie : TieMove t Δ := fun j hj => by subst hΔ; simp [show j ≠ 2 * attemptGroups t by omega]
  rw [← hΔ]
  obtain ⟨T₀, hT₀⟩ := Wit.lucky ht hz F.shifts r δ
  change ¬ Unlucky t (values t (xOf t r δ T₀)) at hT₀
  have C := count_at F ht hr δ i Δ
  have V := values_shift F holds ht hs hr δ
  obtain ⟨p, hp, hpσ⟩ := choose_pair _ (C T₀).1
  obtain ⟨q8, hq8⟩ := choose_q _ (C T₀).2.2.2
  obtain ⟨a0, ha0⟩ : ∃ a : Kp, a = p.1 - ch t (values t (xOf t r δ T₀)) true 0 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ a : Kp, a = p.2 - ch t (values t (xOf t r δ T₀)) true 8 := ⟨_, rfl⟩
  obtain ⟨uq, huq⟩ : ∃ a : Kq, a = q8 - coinQ t (xOf t r δ T₀) := ⟨_, rfl⟩
  have he₁ : Hidden t 0 (spikeP t 0 a0 + spikeP t 8 b0 + spikeQ t uq) := hidden_add (hidden_pair (a0, b0)) (Hidden.zero (hidden_q uq))
  obtain ⟨T₁, hT₁⟩ : ∃ T, T = T₀ + shift (spikeP t 0 a0 + spikeP t 8 b0 + spikeQ t uq) := ⟨_, rfl⟩
  have hU₁ : ¬ Unlucky t (values t (xOf t r δ T₁)) := by
    rw [hT₁, V T₀ he₁]
    refine unlucky_step ht hT₀ (E1_at4 a0 b0 uq) (E1_at12 a0 b0 uq) ?_ ?_
    · have e : ch t (values t (xOf t r δ T₀)) true 8 + b0 = p.2 := by rw [hb0]; ring
      rw [e]; exact hpσ
    · intro e he; rw [add_zero]; exact (lucky_parts hT₀).2 e he
  obtain ⟨p1, hp1⟩ := choose_one _ ((C T₁).2.1.trans (by omega))
  obtain ⟨a1, ha1⟩ : ∃ a : Kp, a = p1 - ch t (values t (xOf t r δ T₁)) true 16 := ⟨_, rfl⟩
  have he₂ : Hidden t 1 (spikeP t 16 a1) := (hidden_one a1).1
  obtain ⟨T₂, hT₂⟩ : ∃ T, T = T₁ + shift (spikeP t 16 a1) := ⟨_, rfl⟩
  have hU₂ : ¬ Unlucky t (values t (xOf t r δ T₂)) := by
    rw [hT₂, V T₁ he₂]
    exact unlucky_step ht hU₁ (E2_at4 a1) (E2_at12 a1) (by rw [add_zero]; exact (lucky_parts hU₁).1)
      (fun e he => by rw [add_zero]; exact (lucky_parts hU₁).2 e he)
  obtain ⟨p2, hp2, hp2k⟩ := choose_two _ (plan t).k2 (C T₂).2.2.1 (by omega)
  obtain ⟨a2, ha2⟩ : ∃ a : Kp, a = p2 - ch t (values t (xOf t r δ T₂)) true 24 := ⟨_, rfl⟩
  have he₃ : Hidden t 2 (spikeP t 24 a2) := (hidden_one a2).2
  obtain ⟨T₃, hT₃⟩ : ∃ T, T = T₂ + shift (spikeP t 24 a2) := ⟨_, rfl⟩
  have e2 : ch t (values t (xOf t r δ T₂)) true 24 + a2 = p2 := by rw [ha2]; ring
  have hU₃ : ¬ Unlucky t (values t (xOf t r δ T₃)) := by
    rw [hT₃, V T₂ he₃]
    exact unlucky_step ht hU₂ (E3_at4 a2) (P_same 24 a2) (by rw [add_zero]; exact (lucky_parts hU₂).1)
      (fun e he => by rw [e2]; exact hp2k e he)
  refine ⟨T₃, hU₃, fun v hv => ?_⟩
  change ¬ Halt.Bad t (xOf t r δ T₃) (γM t r T₃ δ i Δ) v
  have h01 : T₃ = T₀ + shift ((spikeP t 0 a0 + spikeP t 8 b0 + spikeQ t uq) + spikeP t 16 a1 + spikeP t 24 a2) := by
    simp only [hT₃, hT₂, hT₁, map_add, add_assoc]
  have h12 : T₃ = T₁ + shift (spikeP t 16 a1 + spikeP t 24 a2) := by simp only [hT₃, hT₂, map_add, add_assoc]
  have heT : Hidden t 0 ((spikeP t 0 a0 + spikeP t 8 b0 + spikeQ t uq) + spikeP t 16 a1 + spikeP t 24 a2) :=
    hidden_add (hidden_add he₁ (Hidden.zero he₂)) (Hidden.zero he₃)
  interval_cases v
  · rw [h01]
    refine coin0_good F holds replies ht hs hr δ i Δ pass hi htie T₀ heT hT₀ (Eall_at0 a0 b0 a1 a2 uq)
      (Eall_at4 a0 b0 a1 a2 uq) ?_
    have e : (ch t (values t (xOf t r δ T₀)) true 0 + a0, ch t (values t (xOf t r δ T₀)) true 8 + b0) = p := by
      rw [ha0, hb0]; ext <;> simp
    rw [e]; exact hp
  · rw [h12]
    refine coin1_good F holds replies ht hs hr δ i Δ pass hi htie T₁ (hidden_add he₂ (Hidden.one_of_two he₃)) hU₁
      (E23_at8 a1 a2) ?_
    have e : ch t (values t (xOf t r δ T₁)) true 16 + a1 = p1 := by rw [ha1]; ring
    rw [e]; exact hp1
  · rw [hT₃]
    refine coin2_good F holds replies ht hs hr δ i Δ pass hi htie T₂ he₃ hU₂ (P_same 24 a2) ?_
    rw [e2]; exact hp2
  · rw [h01]
    refine coinQ_good F holds replies ht hs hr δ i Δ pass hi htie T₀ heT hT₀ (Eall_q a0 b0 a1 a2 uq) ?_
    have e : coinQ t (xOf t r δ T₀) + uq = q8 := by rw [huq]; ring
    rw [e]; exact hq8

theorem coinsM (F : StopFacts) (pass : PassesM) : CoinsM := coinsM_of F pass holdsShift repliesShift
end MoulinHelped.Packed.CoordinatorWitness.Coin
