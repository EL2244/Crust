import MoulinHelped.Witness.PackedCoordinator.ShowWsix
open Moulin.Engine MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G}
  {Δ : Vals}

theorem goes_map {B : Cheaters G} {β γ : Type} {f : β → γ} {p : Coordinator G β} {m m' : CoordRuns G} {σ σ' : B.σ × GameState G} {a : β}
    (hg : More.Goes g B p m σ a m' σ') : More.Goes g B (f <$> p) m σ (f a) m' σ' := by
  rw [map_eq_bind_pure_comp]
  exact hg.bind (More.Goes.pure _ _ _)

def ActsW (t : Task G) (rH : ℕ → Broadcast G) (T : Table G) (δ : Row → ℕ → Pair) (i : Party G) (Δ : Vals) (A : ℕ → CorruptReply G) : Prop :=
  ∀ e, 2 ≤ e → e ≤ 18 → (A e).mute = ∅ ∧ (A e).streams = 0 ∧ (∀ j, (A e).spoil j = ∅) ∧
    ∀ j ∈ G.corrupt, (A e).said j = .sent (sW t rH T δ i Δ (e - 1) j)

theorem after_fail (ht : Ok t) {rH : ℕ → Broadcast G} (hh : Wit.HubOk rH) (hnot : ¬ Test t (γW t rH T δ i Δ) 17) (j : Party G) :
    Witness.after t j (LK (hvW t rH T δ i Δ) 17) = .fail := by
  have h0 : γW t rH T δ i Δ 0 = γW t rH T δ i Δ 1 := by
    show γM t rH T (dithOf t δ) i Δ 0 = γM t rH T (dithOf t δ) i Δ 1
    rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
  have hs := stages G t ht t.plan j (DK t (hvW t rH T δ i Δ) 17) rfl
  have hlen : (DK t (hvW t rH T δ i Δ) 17).past.length = 17 := by simp [DK, LK_length]
  simp only [hlen] at hs
  have hfail := hs.2.2
  rw [show min 17 17 = 17 from rfl] at hfail
  rw [Witness.after, ← gots_DK]
  apply hfail
  intro hgo
  apply hnot
  have h17 : Test t (DK t (hvW t rH T δ i Δ) 17).reply 17 := hgo 17 (le_refl 17)
  exact (test_congr fun e he => DK_replyG (hvW_alike (t := t) (rH := rH) (T := T) (δ := δ) (i := i) (Δ := Δ)).r h0
    (show 1 ≤ 17 by omega) he).1 h17

variable (xs : List (Move G)) (A : ℕ → CorruptReply G)

theorem early_restW (hb : t.Batch) (ht : Ok t) (hold : t.parties = univ) (hiC : i ∈ G.corrupt) (ha : t.audits ≤ 64)
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hR : ∀ j ∈ G.corrupt, j ∉ t.rounders)
    (hg : Goes t (γW t (Run.rF g t key L T δ) T δ i Δ) 16) (hnot : ¬ Test t (γW t (Run.rF g t key L T δ) T δ i Δ) 17)
    (hsq : (pastM t (γW t (Run.rF g t key L T δ) T δ i Δ) (oW t (Run.rF g t key L T δ) T δ i Δ) i 11 Δ).SquaresOk t
      (saidM t (γW t (Run.rF g t key L T δ) T δ i Δ) (oW t (Run.rF g t key L T δ) T δ i Δ) i 11 Δ 3))
    (hA : ActsW t (Run.rF g t key L T δ) T δ i Δ A)
    {c : Party G → ℕ} (hcW : ∀ j ∈ t.parties \ G.corrupt, c j = More.slot t L j)
    (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty) (ik : Party G) (s : State G)
    (d0 : Fin 64 → Pair) (hd0 : d0 ∈ (each 64 fun _ => dither t.roundingRow).support) :
    ∀ (k n : ℕ), n + k = 16 → 1 ≤ n → ∀ (h : RoundLog G) (v : View G) (w₀ : World G) (m : CoordRuns G),
    StageW t (Run.rF g t key L T δ) T δ i Δ n h v → (2 ≤ n → h.streams = 0 ∧ h.dither = fun _ => nth d0) →
    HalfK t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) (c) (n - 1) ∅ w₀ → w₀.Sane Task.plan →
    (n = 1 → ∀ j ∈ hon t, (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast.nonces j = .inl (c j) ∧
      ∀ j' k, (hvW t (Run.rF g t key L T δ) T δ i Δ 0).broadcast.nonces j' = .inl k → k < w₀.runs.length) →
    ∃ h' v' m' w', StageW t (Run.rF g t key L T δ) T δ i Δ 17 h' v' ∧ h'.streams = 0 ∧ h'.dither = (fun _ => nth d0) ∧
      HalfK t T δ (hvW t (Run.rF g t key L T δ) T δ i Δ) (c) 16 ∅ w' ∧ w'.committed = w₀.committed ∧
      w'.runs.length = w₀.runs.length ∧ w'.Sane Task.plan ∧ ∀ (F : Finding G) (m₂ : CoordRuns G) (σ₂ : ℕ × GameState G),
        More.Goes g (More.listed xs A) (h'.discloseAndReplay t (c)) m' ((19 : ℕ), (w', s)) F m₂ σ₂ →
        More.Goes g (More.listed xs A)
          (coordBeforeCommit t key (Witness.after t ik (LK (hvW t (Run.rF g t key L T δ) T δ i Δ) n)) h v (c)) m
          ((n + 1 + 1 : ℕ), (w₀, s)) (.inl F) m₂ σ₂
  | 0, n, hk, hn1, h, v, w₀, m, hs, hkd, hw, hsane, hnon => by
    obtain rfl : n = 16 := by omega
    have hh := Run.fieldsH_ok t L T δ (g (Ora.a key.rho))
    have h0 : γW t (Run.rF g t key L T δ) T δ i Δ 0 = γW t (Run.rF g t key L T δ) T δ i Δ 1 := by
      show γM t _ T (dithOf t δ) i Δ 0 = γM t _ T (dithOf t δ) i Δ 1
      rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
    obtain ⟨kk, hkk⟩ := after_runG ht (hvW_alike (t := t) (rH := Run.rF g t key L T δ) (T := T) (δ := δ) (i := i) (Δ := Δ)).r
      h0 (show 16 < 18 by omega) hg ik
    obtain ⟨hAm, hAk, hAs, hAC⟩ := hA (16 + 1 + 1) (by omega) (by omega)
    obtain ⟨h', v', w', m', hs', hk1, hd1, hw', hpa, hl, hsn, hgo⟩ := early_stepW xs A hb ht hold hiC ha hδ hR hg hsq hcW hci hne
      (by omega) le_rfl hAm (fun j hj => by rw [hAC j hj]) hAk hAs hs hw hsane hnon s m hkk d0 hd0
    obtain ⟨hk0, hd00⟩ := hkd (by omega)
    refine ⟨h', v', m', w', hs', by rw [hk1, if_neg (by omega), hk0], by rw [hd1, if_neg (by omega), hd00], hw', hpa, hl, hsn,
      fun F m₂ σ₂ hE => ?_⟩
    rw [hkk]
    refine hgo _ _ _ ?_
    rw [after_fail ht hh hnot ik, coordBeforeCommit]
    · exact goes_map hE
    · intro _ _ e; cases e
    · intro _ e; cases e
  | k + 1, n, hk, hn1, h, v, w₀, m, hs, hkd, hw, hsane, hnon => by
    have hh := Run.fieldsH_ok t L T δ (g (Ora.a key.rho))
    have h0 : γW t (Run.rF g t key L T δ) T δ i Δ 0 = γW t (Run.rF g t key L T δ) T δ i Δ 1 := by
      show γM t _ T (dithOf t δ) i Δ 0 = γM t _ T (dithOf t δ) i Δ 1
      rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
    obtain ⟨kk, hkk⟩ := after_runG ht (hvW_alike (t := t) (rH := Run.rF g t key L T δ) (T := T) (δ := δ) (i := i) (Δ := Δ)).r
      h0 (show n < 18 by omega) (hg.mono (by omega)) ik
    obtain ⟨hAm, hAk, hAs, hAC⟩ := hA (n + 1 + 1) (by omega) (by omega)
    obtain ⟨h', v', w', m', hs', hk1, hd1, hw', hpa, hl, hsn, hgo⟩ := early_stepW xs A hb ht hold hiC ha hδ hR hg hsq hcW hci hne
      hn1 (by omega) hAm (fun j hj => by rw [hAC j hj, Nat.add_sub_cancel]) hAk hAs hs hw hsane hnon s m hkk d0 hd0
    have hkd' : 2 ≤ n + 1 → h'.streams = 0 ∧ h'.dither = fun _ => nth d0 := fun _ => by
      by_cases e1 : n = 1
      · rw [hk1, hd1, if_pos e1, if_pos e1]; exact ⟨rfl, rfl⟩
      · rw [hk1, hd1, if_neg e1, if_neg e1]; exact hkd (by omega)
    obtain ⟨h'', v'', m'', w'', hs'', hk'', hd'', hw'', hpa', hl', hsn', hgo'⟩ := early_restW hb ht hold hiC ha hδ hR hg hnot hsq hA hcW
      hci hne ik s d0 hd0 k (n + 1) (by omega) (by omega) h' v' w' m' hs' hkd' (by simpa using hw') hsn
      (fun h1 => absurd h1 (by omega))
    refine ⟨h'', v'', m'', w'', hs'', hk'', hd'', hw'', hpa'.trans hpa, hl'.trans hl, hsn', fun F m₂ σ₂ hE => ?_⟩
    rw [hkk]
    exact hgo _ _ _ (hgo' F m₂ σ₂ hE)
end MoulinHelped.Packed.CoordinatorWitness.Show
