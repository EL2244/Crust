import MoulinMajority.Witness.PackedCoordinator.RunLock2
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}
variable (xs : List (Move G))

theorem early_rest (ht : Ok t) (hold : t.parties = univ) (hC : G.corrupt = ∅) (ha : t.audits ≤ 64)
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (hg : Goes t (γH t (rF g t key L T δ) T δ) 17) (hun : ¬ Unlucky t (values t (pointsOf t (oH t (rF g t key L T δ) T δ))))
    (hci : Set.InjOn (More.slot t L) (hon t)) (hne : (hon t).Nonempty) {i : Party G} (hi : i ∈ t.signers)
    (s : State G) : ∀ (k n : ℕ), n + k = 17 → 1 ≤ n → ∀ (h : RoundLog G) (v : View G) (w₀ : World G) (m : CoordRuns G),
    Stage t (rF g t key L T δ) T δ n h v → HalfK t T δ (hv t (rF g t key L T δ) T δ) (More.slot t L) (n - 1) ∅ w₀ →
    (n = 1 → ∀ j ∈ hon t, (hv t (rF g t key L T δ) T δ 0).broadcast.nonces j = .inl (More.slot t L j) ∧
      ∀ j' i, (hv t (rF g t key L T δ) T δ 0).broadcast.nonces j' = .inl i → i < w₀.runs.length) →
    ∃ h' v' m' w', More.Goes g (More.listed xs fun _ => quietAct key)
      (coordBeforeCommit t key (Witness.after t i (LK (hv t (rF g t key L T δ) T δ) n)) h v (More.slot t L)) m
      ((n + 1 + 1 : ℕ), (w₀, s)) (.inr (ended t (DK t (hv t (rF g t key L T δ) T δ) 18).reply, h', More.slot t L)) m'
      ((20 : ℕ), (w', s)) ∧ Stage t (rF g t key L T δ) T δ 18 h' v' ∧
      HalfK t T δ (hv t (rF g t key L T δ) T δ) (More.slot t L) 17 ∅ w' ∧ w'.committed = w₀.committed ∧
      w'.runs.length = w₀.runs.length
  | 0, n, hk, hn1, h, v, w₀, m, hs, hw, hnon => by
    obtain rfl : n = 17 := by omega
    have hh := fieldsH_ok t L T δ (g (Ora.a key.rho))
    obtain ⟨kk, hkk⟩ := after_runK ht hh (show 17 < 18 by omega) hg i
    rw [← afterA hv_alike] at hkk
    obtain ⟨h', v', w', m', hs', hw', hpa, hl, hgo⟩ := early_step xs ht hold hC ha hδ hg hun hci hne hn1 le_rfl hs hw hnon s m hkk
    rw [hkk]
    refine ⟨h', v', m', w', hgo _ _ _ ?_, hs', hw', hpa, hl⟩
    rw [afterA hv_alike, after_lock ht hh hg i, if_pos hi, ← Alike.dk hv_alike, coordBeforeCommit]
    exact More.Goes.pure _ _ _
  | k + 1, n, hk, hn1, h, v, w₀, m, hs, hw, hnon => by
    have hh := fieldsH_ok t L T δ (g (Ora.a key.rho))
    obtain ⟨kk, hkk⟩ := after_runK ht hh (show n < 18 by omega) (hg.mono (by omega)) i
    rw [← afterA hv_alike] at hkk
    obtain ⟨h', v', w', m', hs', hw', hpa, hl, hgo⟩ := early_step xs ht hold hC ha hδ hg hun hci hne hn1 (by omega) hs hw hnon s m hkk
    obtain ⟨h'', v'', m'', w'', hgo', hs'', hw'', hpa', hl'⟩ := early_rest ht hold hC ha hδ hg hun hci hne hi s k (n + 1)
      (by omega) (by omega) h' v' w' m' hs' (by simpa using hw') (fun h1 => absurd h1 (by omega))
    rw [hkk]
    exact ⟨h'', v'', m'', w'', hgo _ _ _ hgo', hs'', hw'', hpa'.trans hpa, hl'.trans hl⟩
end MoulinMajority.Packed.CoordinatorWitness.Run
