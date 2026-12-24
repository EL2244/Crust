import Nunatak.Band.Proof.SignerStopRates
import Gyre.Band.Proof.Stop
/-! # The bound on a signer's stopped attempts

Split the test by the event that at most 160 coefficients of the commitment are opened whole. On that event the test is
fixed on the classes of the stopped refinement, whose Fourier sum without the frequency 0 takes the bound by moduli in few
slots and the bound by squares, with the cap, in many; off it the chance is the tail. -/
noncomputable section
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity Common.Regularity.Windows
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

theorem stop_split : (univ.erase (0 : Vec 6 Fq)) =
    freqs 1 Mean.stopFew ∪ univ.biUnion fun j => freqs (Mean.stopLo j) (Mean.stopHi j) := by
  ext v
  simp only [mem_erase, mem_univ, and_true, mem_union, mem_biUnion, true_and, freqs, mem_filter]
  constructor
  · intro hv
    have h1 : 1 ≤ #(slots v) := (Slots.slots_nonempty hv).card_pos
    have h2 : #(slots v) ≤ 256 := (card_le_univ _).trans (le_of_eq (Fintype.card_fin 256))
    rcases Mean.stop_cover _ (mem_Icc.2 ⟨h1, h2⟩) with ⟨h, -⟩ | ⟨h, ⟨j, hj⟩, -⟩
    · exact Or.inl ⟨hv, h1, h⟩
    · exact Or.inr ⟨j, hv, hj⟩
  · rintro (⟨hv, -⟩ | ⟨j, hv, -⟩) <;> exact hv

theorem stop_disjoint : Disjoint (freqs 1 Mean.stopFew) (univ.biUnion fun j => freqs (Mean.stopLo j) (Mean.stopHi j)) := by
  rw [disjoint_biUnion_right]
  intro j _
  rw [disjoint_left]
  intro v h1 h2
  simp only [freqs, mem_filter, mem_erase] at h1 h2
  have hs : #(slots v) ∈ Icc 1 256 := mem_Icc.2 ⟨h1.2.1, (card_le_univ _).trans (le_of_eq (Fintype.card_fin 256))⟩
  rcases Mean.stop_cover _ hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact h j h2.2
  · omega

theorem stop_pairwise : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
    fun j => freqs (Mean.stopLo j) (Mean.stopHi j) := by
  intro j _ k _ hjk
  simp only [Function.onFun]
  rw [disjoint_left]
  intro v h1 h2
  simp only [freqs, mem_filter, mem_erase] at h1 h2
  have hs : #(slots v) ∈ Icc 1 256 := mem_Icc.2 ⟨(Slots.slots_nonempty h1.1.1).card_pos,
    (card_le_univ _).trans (le_of_eq (Fintype.card_fin 256))⟩
  rcases Mean.stop_cover _ hs with ⟨-, h⟩ | ⟨-, -, h⟩
  · exact h j h1.2
  · exact hjk (h j k h1.2 h2.2)

section Stop
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)
include hJ hs

/-- **The gap of a test fixed on the stopped classes, with at most 160 coefficients opened whole.** -/
theorem stopGap (T : Draw n × Offsets → ℝ) (hT1 : ∀ ω, |T ω| ≤ 1)
    (hTc : ∀ ω ω', stopKey H mu A s n ω' = stopKey H mu A s n ω → T ω' = T ω)
    (hT0 : ∀ ω, 160 < crossCount H mu A s n ω → T ω = 0) :
    |𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) * T ω| ≤ Mean.etaStop A := by
  have hY : ∀ ω i, ((stoppedRun H mu A s n).Y ω i).Nonempty := fun ω i => by
    rw [stopY_eq]; exact ⟨_, offZ_mem (hidZs_lt H mu A s n ω i)⟩
  have hW : ∀ ω k, ((stoppedRun H mu A s n).W ω k).Nonempty := fun ω k => by
    rw [stopW_eq]; exact ⟨_, natCast_mem_span (hidRs_lt ω k)⟩
  have wave := class_wave (stopClassed hJ hs) A hY hW T fun ω ω' h => hTc ω ω' h
  have hgap : |𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) * T ω| =
      (stoppedRun H mu A s n).gap A (univ.erase 0) T := by
    unfold Run.gap
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_expect]
    simp only [Fintype.expect_eq_sum_div_card]
    push_cast
    rw [wave]
    rfl
  rw [hgap, stop_split]
  refine (gap_union_le _ A _ _ _ stop_disjoint stop_pairwise T).trans ?_
  unfold Mean.etaStop
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · refine (moduli _ _ _ (stoppedRun H mu A s n) A (freqs 1 Mean.stopFew) T hT1).trans ?_
    unfold Windows.part
    exact sum_le_sum fun f _ => stopR1 H mu A s n hJ hs f
  · obtain ⟨w1, w2, w3, w4, w5⟩ := Mean.stopW_ok j
    have ha : ∀ τ, 0 < aZS τ ∧ 0 < a'S (Mean.stopTh j) τ := fun τ => by
      fin_cases τ <;> simp [aZS, a'S] <;> linarith
    refine (squares _ _ _ (stoppedRun H mu A s n) A _ T aZS (a'S (Mean.stopTh j))
      (Env.capS (Mean.stopTh j) (Mean.stopTau j)) (stopFlat H mu A s n hJ hs) hT1 ha
      (stopR3 H mu A s n hJ hs _ _ ⟨w1, w2, w3, w4, w5⟩ T hT0)).trans ?_
    refine Real.sqrt_le_sqrt ?_
    have hC : 0 ≤ Env.capS (Mean.stopTh j) (Mean.stopTau j) := by
      obtain ⟨-, c2, c3⟩ := cross_bounds
      have : 0 < 1 - Mean.stopTh j := by linarith
      have : 0 ≤ 1 - Env.crossR := by linarith
      unfold Env.capS; positivity
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [expect_sum_comm]
    unfold Windows.part
    exact sum_le_sum fun f _ => stopR2 H mu A s n hJ hs _ w1.le w2.le f

end Stop

/-- The density of the ideal run has mean one. -/
theorem mean_relDensity (A : Mat) (n : Named) :
    𝔼 ω : Draw n × Offsets, relDensity A (drawY n ω.1) (drawW A n ω.1) = 1 := by
  have s1 : 𝔼 ω : Draw n × Offsets, relDensity A (drawY n ω.1) (drawW A n ω.1) =
      𝔼 p : Draw n, (if p.2.1 = 0 then (q : ℝ) ^ 1536 else 0) := by
    rw [expect_prod]
    refine expect_congr rfl fun p _ => ?_
    simp only [relDensity_draw, Fintype.expect_const]
  have s2 : ∀ x : {x // x ∈ fib17 n.J n.X n.g}, 𝔼 eu : Vec 6 Fq × Dither,
      (if eu.1 = 0 then (q : ℝ) ^ 1536 else 0) = 1 := fun x => by
    rw [expect_prod]
    have e2 : ∀ e : Vec 6 Fq, 𝔼 u : Dither, ((if ((e, u) : Vec 6 Fq × Dither).1 = 0 then (q : ℝ) ^ 1536 else 0)) =
        (if e = 0 then (q : ℝ) ^ 1536 else 0) * 1 := fun e => by dsimp only; rw [mul_one]; exact Finset.expect_const univ_nonempty _
    simp only [e2]
    exact expect_shift fun _ => (1 : ℝ)
  rw [s1, expect_prod]
  have e3 : ∀ x : {x // x ∈ fib17 n.J n.X n.g}, 𝔼 eu : Vec 6 Fq × Dither,
      (if ((x, eu) : Draw n).2.1 = 0 then (q : ℝ) ^ 1536 else 0) = 1 := s2
  simp only [e3, Fintype.expect_const]

theorem relDensity_nonneg (A : Mat) (n : Named) (ω : Draw n × Offsets) :
    0 ≤ relDensity A (drawY n ω.1) (drawW A n ω.1) := by
  rw [relDensity_draw]; split_ifs <;> positivity

/-- **The bound on a signer's stopped attempts.** -/
theorem stopBound' : StopBound := by
  intro H mu A s n hJ hs D hD1 hD0
  set D' : Draw n × Offsets → ℝ := fun ω => D (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2) with hD'
  have h := Gyre.Band.split_tail (fun ω : Draw n × Offsets => relDensity A (drawY n ω.1) (drawW A n ω.1)) D'
    (fun ω => crossCount H mu A s n ω ≤ 160) (relDensity_nonneg A n) (mean_relDensity A n) (fun ω => hD1 _)
  have cc : ∀ ω ω', stopKey H mu A s n ω' = stopKey H mu A s n ω →
      crossCount H mu A s n ω' = crossCount H mu A s n ω := fun ω ω' hk => by
    obtain ⟨-, -, -, hR⟩ := stopKey_eq hk
    have hT : ∀ k, typeS H mu A s n ω' k = typeS H mu A s n ω k := fun k => (hR k).1
    simp only [crossCount, hT]
  have t1 := stopGap H mu A s n hJ hs (fun ω => if crossCount H mu A s n ω ≤ 160 then D' ω else 0)
    (fun ω => by split_ifs; exacts [hD1 _, by simp]) (fun ω ω' hk => by
      simp only [cc ω ω' hk, hD', test_congr_s hJ D hD0 hk])
    (fun ω hc => by simp only [if_neg (not_le.2 hc)])
  have t2 := stopGap H mu A s n hJ hs (fun ω => if crossCount H mu A s n ω ≤ 160 then (1 : ℝ) else 0)
    (fun ω => by split_ifs <;> simp) (fun ω ω' hk => by simp only [cc ω ω' hk])
    (fun ω hc => by simp only [if_neg (not_le.2 hc)])
  have t3 := stopTail H mu A s n hJ hs Mean.tailLa (Nunatak.Band.Mean.tailSmall.1)
  linarith

end Nunatak.Band
