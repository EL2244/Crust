import MoulinMajority.Witness.Runs.KeyAlgFit
import MoulinMajority.Witness.Runs.KeyAlgLined
import MoulinMajority.Witness.Runs.KeyAlgVal
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem mk0_seats : ∀ b, ∀ j ∈ mk0.parties, j ∈ mk0.holders b := by
  intro b j _
  have hold : mk0.parties = univ := trio_on_zero
  cases b
  · show j ∈ mk0.dealers
    simp only [Task.dealers, hold, Fin.sort_univ]
    rw [List.take_of_length_le (by simp [Task.f, Setup.f, trio])]
    exact List.mem_finRange j
  · show j ∈ (if mk0.receivers = ∅ then mk0.parties else mk0.receivers).sort (· ≤ ·)
    rw [if_pos (show mk0.receivers = ∅ from rfl), hold, Fin.sort_univ]; exact List.mem_finRange j

theorem keep_om (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ) (hN : 2 ≤ N) (κ : PrepResult (trio 1))
    (wd : Party (trio 1) → Vals) (i : Party (trio 1)) :
    keepK T δ r N (fun _ => κ) wd i .seedCoin = κ.out i (own' mk0 T δ i) .seedCoin := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepK, entryAt, hN1, own_ge_two mk0 T δ r rfl hN i, passedAfter]
  simp

theorem key_fit_one (g : Oracles) {T : Table (trio 1)} {δ : Row → ℕ → Pair} {N : ℕ} {κ : PrepResult (trio 1)}
    (he : KeyEarly T δ keyR N (fun _ => κ)) (wd : Party (trio 1) → Vals) (j : Party (trio 1)) :
    ∃ c1, fit (trio 1).point mk0.parties mk0.f
      (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1 := by
  obtain ⟨i₀⟩ : Nonempty (Party (trio 1)) := ⟨⟨0, by simp [trio]⟩⟩
  have hκ : EngineKept mk0 κ := engine_kept mk0 i₀ rfl _ κ (he.done i₀)
  obtain ⟨C, hC⟩ := out_curve mk0 (own' mk0 T δ) (trio_ok 1) mk0_ok rfl (agree_ownOf mk0 T (dithOf mk0 δ)) mk0_seats hκ .seedCoin
  exact fit_one_curve g mk0 univ _ _ ⟨C, fun i hi => (keep_om T δ keyR N he.long κ wd i).trans (hC i hi)⟩ j

theorem key_alg_of' (sg : ℕ → Moulin.Fp) (hsg : ∀ n, sg n ≠ 0) (hgate : ∀ n, 30720 ≤ n → n < 36616 → sg n = sgTail n)
    (δ : Row → ℕ → Pair) (hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support)
    (hfits : ∀ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)), (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) →
      KeyEarly T δ keyR N (fun _ => κ) → ∃ (g : Oracles) (wd : Party (trio 1) → Vals), (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
      (∀ j, ∃ oa, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 2 j).2 = some oa) ∧
      (∀ j c1, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1 →
        ∃ c3, fit (trio 1).point mk0.parties mk0.f
          (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 3 j).2 = some c3 ∧
          KeyReq g mk0 (D mk0 T δ keyR N) c1 c3
            (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 0 j).1)) :
    KeyAlg :=
  key_alg_of sg hsg hgate δ hδ fun T N κ hT hE => by
    obtain ⟨g, wd, hwd, h2, h3⟩ := hfits T N κ hT hE
    exact ⟨g, wd, hwd, key_fit_one g hE wd, h2, h3⟩
end MoulinMajority.Witness
