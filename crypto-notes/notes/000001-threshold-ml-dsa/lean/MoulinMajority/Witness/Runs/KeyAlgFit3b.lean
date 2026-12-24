import MoulinMajority.Witness.Runs.KeyAlgLin
import MoulinMajority.Witness.Runs.KeyAlgTz
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem key_fit_three (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) {T : Table (trio 1)} {δ : Row → ℕ → Pair}
    {N : ℕ} {κ : PrepResult (trio 1)} (he : KeyEarly T δ keyR N (fun _ => κ)) (wd : Party (trio 1) → Vals) (j : Party (trio 1)) :
    ∃ c3, fit (trio 1).point mk0.parties mk0.f
      (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 3 j).2 = some c3 := by
  set own := keepK T δ keyR N (fun _ => κ) wd
  obtain ⟨i₀⟩ : Nonempty (Party (trio 1)) := ⟨⟨0, by simp [trio]⟩⟩
  obtain ⟨c1, hc1⟩ := key_fit_one g he wd i₀
  have hns : ¬ lateSpread univ (lq g mk0 univ own (keyQ mk0 (D mk0 T δ keyR N)) 1) := by
    rintro ⟨j', -, f, k, h, hs⟩
    obtain ⟨m', k', h', hs', -⟩ := lq_one_eq g mk0 univ own (D mk0 T δ keyR N) j'
    rw [h'] at h; obtain ⟨rfl, -⟩ := PartySteps.send.inj h
    rw [hs'] at hs; exact Bool.false_ne_true hs
  have h1 : ∀ i, fit (trio 1).point mk0.parties mk0.f (heardAt g mk0 univ own (keyQ mk0 (D mk0 T δ keyR N)) 1 i).2 = some c1 :=
    fun i => by rw [heard_same g mk0 univ _ _ 1 hns i i₀]; exact hc1
  have hκ : EngineKept mk0 κ := engine_kept mk0 i₀ rfl _ κ (he.done i₀)
  have hAg := agree_ownOf mk0 T (dithOf mk0 δ)
  have hcv : ∀ x : Output, x ≠ .pad → x ≠ .wideMask → ∃ C : ℕ → Vals, ∀ i ∈ mk0.parties, own i x = curve mk0.f C ((trio 1).point i) :=
    fun x h1x h2x => by
      obtain ⟨C, hC⟩ := out_curve mk0 (own' mk0 T δ) (trio_ok 1) mk0_ok rfl hAg mk0_seats hκ x
      exact ⟨C, fun i hi => (keep_field T δ keyR N he.long κ wd i x h1x h2x).trans (hC i hi)⟩
  obtain ⟨K, hK⟩ := hcv .key (by intro h; cases h) (by intro h; cases h)
  obtain ⟨Qc, hQ⟩ := hcv .quotient (by intro h; cases h) (by intro h; cases h)
  obtain ⟨Bc, hB⟩ := hcv .testBits (by intro h; cases h) (by intro h; cases h)
  obtain ⟨Mb, hMb⟩ := hcv .tieMask (by intro h; cases h) (by intro h; cases h)
  obtain ⟨X, hX⟩ := tz_curve mk0.parties mk0.f own _ (hA _) hK hQ
  choose oa hoa using fun i => key_fit_two g hA he wd i
  have hinj : Set.InjOn (trio 1).point (mk0.parties : Set (Party (trio 1))) := ((trio_ok 1).2 0).1.injOn
  have h128 : ∀ a ∈ mk0.parties, (trio 1).point a ≤ 128 := fun a _ => ((trio_ok 1).1 a).2
  have hcard : mk0.f + 1 ≤ #mk0.parties := by rw [show mk0.parties = univ from trio_on_zero, Finset.card_univ]; decide
  have hY : ∀ i ∈ mk0.parties, oa i 0 = curve mk0.f (fun k g' => cut (1536, 0) (X 0) ((mk0.f + 1) * g' + k)) ((trio 1).point i) := by
    intro i _
    have hu := fit_unique hinj h128 hcard (hoa i) (c' := fun m => codeword mk0.f (cut (1536, 0) (X m)) ((trio 1).point i))
      (fun k hk => by
        rw [heard_two g mk0 univ own _ (subset_univ _) h1 i k hk, hX k hk, ← cutL_apply, ← symbolsL_apply, lin_curve, lin_curve]
        rfl)
    exact (hu 0 (Nat.zero_le _)).trans rfl
  exact fit_three_curve g mk0 _ univ own h1 hoa hY hB hK hMb j

theorem key_alg_req (sg : ℕ → Moulin.Fp) (hsg : ∀ n, sg n ≠ 0) (hgate : ∀ n, 30720 ≤ n → n < 36616 → sg n = sgTail n)
    (δ : Row → ℕ → Pair) (hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support)
    (hreq : ∀ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)), (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) →
      KeyEarly T δ keyR N (fun _ => κ) → ∃ (g : Oracles) (wd : Party (trio 1) → Vals),
      (∀ rho c j k, g (Ora.a rho) c j k = 0) ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
      ∀ j c1 c3, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1 →
        fit (trio 1).point mk0.parties mk0.f
          (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 3 j).2 = some c3 →
        KeyReq g mk0 (D mk0 T δ keyR N) c1 c3
          (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 0 j).1) :
    KeyAlg :=
  key_alg_of'' sg hsg hgate δ hδ fun T N κ hT hE => by
    obtain ⟨g, wd, hA, hwd, hr⟩ := hreq T N κ hT hE
    refine ⟨g, wd, hA, hwd, fun j c1 h1 => ?_⟩
    obtain ⟨c3, h3⟩ := key_fit_three g hA hE wd j
    exact ⟨c3, h3, hr j c1 c3 h1 h3⟩
end MoulinMajority.Witness
