import MoulinMajority.Witness.Runs.KeyAlgFit1
import MoulinMajority.Witness.Runs.KeyAlgFit2
open Moulin.Engine Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem tz_zero (A : Mat) (hA : ∀ c j k, A c j k = 0) (o : OutputShares) :
    publicVectorShares A o = ofP (nth fun c : Fin (6 * 256) => (o .key (1280 + c)).1 + q * (o .quotient c).1) := by
  simp [publicVectorShares, hA, both, ringMul]

theorem tz_curve {G : Setup} (s : Finset (Party G)) (f : ℕ) (own : Party G → OutputShares) (A : Mat) (hA : ∀ c j k, A c j k = 0)
    {K Qc : ℕ → Vals} (hK : ∀ i ∈ s, own i .key = curve f K (G.point i)) (hQ : ∀ i ∈ s, own i .quotient = curve f Qc (G.point i)) :
    ∃ X : ℕ → Vals, ∀ i ∈ s, publicVectorShares A (own i) = curve f X (G.point i) := by
  refine ⟨fun m => ofP (nth fun c : Fin (6 * 256) => (K m (1280 + c)).1 + q * (Qc m c).1), fun i hi => ?_⟩
  rw [tz_zero A hA, hK i hi, hQ i hi]
  funext n
  by_cases hn : n < 6 * 256
  · apply Prod.ext
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.fst_sum, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
        mul_left_comm]
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.snd_sum]
  · apply Prod.ext
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.fst_sum]
    · simp [ofP, nth, hn, curve, Finset.sum_apply, Prod.snd_sum]

theorem keep_field (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ) (hN : 2 ≤ N) (κ : PrepResult (trio 1))
    (wd : Party (trio 1) → Vals) (i : Party (trio 1)) (x : Output) (hx1 : x ≠ .pad) (hx2 : x ≠ .wideMask) :
    keepK T δ r N (fun _ => κ) wd i x = κ.out i (own' mk0 T δ i) x := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepK, entryAt, hN1, own_ge_two mk0 T δ r rfl hN i, passedAfter]
  simp [hx1, hx2]

theorem key_fit_two (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) {T : Table (trio 1)} {δ : Row → ℕ → Pair}
    {N : ℕ} {κ : PrepResult (trio 1)} (he : KeyEarly T δ keyR N (fun _ => κ)) (wd : Party (trio 1) → Vals) (j : Party (trio 1)) :
    ∃ oa, fit (trio 1).point mk0.parties mk0.f
      (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 2 j).2 = some oa := by
  obtain ⟨i₀⟩ : Nonempty (Party (trio 1)) := ⟨⟨0, by simp [trio]⟩⟩
  obtain ⟨c1, hc1⟩ := key_fit_one g he wd i₀
  have hns : ¬ lateSpread univ (lq g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1) := by
    rintro ⟨j', -, f, k, h, hs⟩
    obtain ⟨m', k', h', hs', -⟩ := lq_one_eq g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (D mk0 T δ keyR N) j'
    rw [h'] at h; obtain ⟨rfl, -⟩ := PartySteps.send.inj h
    rw [hs'] at hs; exact Bool.false_ne_true hs
  have h1 : ∀ i, fit (trio 1).point mk0.parties mk0.f
      (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 i).2 = some c1 := fun i => by
    rw [heard_same g mk0 univ _ _ 1 hns i i₀]; exact hc1
  have hκ : EngineKept mk0 κ := engine_kept mk0 i₀ rfl _ κ (he.done i₀)
  obtain ⟨K, hK⟩ := out_curve mk0 (own' mk0 T δ) (trio_ok 1) mk0_ok rfl (agree_ownOf mk0 T (dithOf mk0 δ)) mk0_seats hκ .key
  obtain ⟨Qc, hQ⟩ := out_curve mk0 (own' mk0 T δ) (trio_ok 1) mk0_ok rfl (agree_ownOf mk0 T (dithOf mk0 δ)) mk0_seats hκ .quotient
  refine fit_two_curve g mk0 univ _ _ (subset_univ _) h1 ?_ j
  exact tz_curve mk0.parties mk0.f _ _ (hA _) (K := K) (Qc := Qc)
    (fun i hi => (keep_field T δ keyR N he.long κ wd i .key (by intro h; cases h) (by intro h; cases h)).trans (hK i hi))
    (fun i hi => (keep_field T δ keyR N he.long κ wd i .quotient (by intro h; cases h) (by intro h; cases h)).trans (hQ i hi))

theorem key_alg_of'' (sg : ℕ → Moulin.Fp) (hsg : ∀ n, sg n ≠ 0) (hgate : ∀ n, 30720 ≤ n → n < 36616 → sg n = sgTail n)
    (δ : Row → ℕ → Pair) (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (hfits : ∀ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)), (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) →
      KeyEarly T δ keyR N (fun _ => κ) → ∃ (g : Oracles) (wd : Party (trio 1) → Vals),
      (∀ rho c j k, g (Ora.a rho) c j k = 0) ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
      (∀ j c1, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1 →
        ∃ c3, fit (trio 1).point mk0.parties mk0.f
          (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 3 j).2 = some c3 ∧
          KeyReq g mk0 (D mk0 T δ keyR N) c1 c3
            (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 0 j).1)) :
    KeyAlg :=
  key_alg_of' sg hsg hgate δ hδ fun T N κ hT hE => by
    obtain ⟨g, wd, hA, hwd, h3⟩ := hfits T N κ hT hE
    exact ⟨g, wd, hwd, key_fit_two g hA hE wd, h3⟩
end MoulinMajority.Witness
