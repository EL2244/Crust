import MoulinMajority.Witness.Packed.Calm
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}

theorem gots_DK (Vw : ℕ → View G) (n : ℕ) : (DK t Vw n).gots = (LK Vw n).map fun r => (r, r.list) := by
  simp [Transcript.gots, DK]

theorem after_runK (ht : Ok t) (h : HubOk rH) {n : ℕ} (hn : n < 18) (hg : Goes t (γOf t rH T (dithOf t δ)) n)
    (j : Party G) : ∃ k, Witness.after t j (LK (viewK t rH T (dithOf t δ)) n) =
      .send (sentAt t (γOf t rH T (dithOf t δ)) j (n + 1)) k := by
  have hs := stages G t ht t.plan j (DK t (viewK t rH T (dithOf t δ)) n) rfl
  have hlen : (DK t (viewK t rH T (dithOf t δ)) n).past.length = n := by simp [DK, LK_length]
  simp only [hlen] at hs
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain ⟨k, hk⟩ := (hs.1 hn (goes_low _ (by omega))).1
    refine ⟨k, ?_⟩
    rw [Witness.after, ← gots_DK, hk, sentAt_one le_rfl, sentAt_one le_rfl]
  · have hgd : Goes t (DK t (viewK t rH T (dithOf t δ)) n).reply n :=
      (goes_congr fun e he => DK_reply h hn0 he).2 hg
    obtain ⟨k, hk⟩ := (hs.1 hn hgd).1
    refine ⟨k, ?_⟩
    rw [Witness.after, ← gots_DK, hk, sentAt_congr j (fun e he => DK_reply h hn0 (by omega))]

theorem after_lock (ht : Ok t) (h : HubOk rH) (hg : Goes t (γOf t rH T (dithOf t δ)) 17) (j : Party G) :
    Witness.after t j (LK (viewK t rH T (dithOf t δ)) 18) =
      if j ∈ t.signers then .done (ended t (DK t (viewK t rH T (dithOf t δ)) 18).reply) else .fail := by
  have hs := stages G t ht t.plan j (DK t (viewK t rH T (dithOf t δ)) 18) rfl
  have hlen : (DK t (viewK t rH T (dithOf t δ)) 18).past.length = 18 := by simp [DK, LK_length]
  simp only [hlen] at hs
  have hgd : Goes t (DK t (viewK t rH T (dithOf t δ)) 18).reply 17 :=
    (goes_congr fun e he => DK_reply h (by omega) (by omega)).2 hg
  rw [Witness.after, ← gots_DK]
  exact (hs.2.1 le_rfl hgd).1

theorem body_runK (ht : Ok t) {n : ℕ} (hn : n + 1 ≤ 17) (hg : Goes t (γOf t rH T (dithOf t δ)) n) {j : Party G}
    (hj : j ∉ G.corrupt) : (sentAt t (γOf t rH T (dithOf t δ)) j (n + 1)).body
      (ownT T (runK t T δ (viewK t rH T (dithOf t δ)) n j)) =
      said t (build t rH T (dithOf t δ) n).1 (build t rH T (dithOf t δ) n).2 (n + 1) j := by
  have hγ : ∀ e < n + 1, γOf t rH T (dithOf t δ) e = (build t rH T (dithOf t δ) n).1 e :=
    fun e he => build_fst_le t rH T _ (by omega) (by omega)
  unfold said
  rw [sentAt_congr j hγ]
  refine causal G t ht _ j (n + 1) _ _ ?_ ?_ (fun h3 => ?_) (fun b x hx => ?_)
  · exact (goes_congr fun e he => hγ e (by omega)).1 (by simpa using hg)
  · rw [ownT_keys hj, build_keys]
  · show (runK t T δ _ n j).own.2 = _
    rw [runK_dith (by omega), build_dith]
  · show (runK t T δ _ n j).own.1.received b j x = _
    rw [runK_handed ht (by omega) (hg.mono (by omega))]

variable (t rH T δ) in
abbrev vw : ℕ → View G := viewK t rH T (dithOf t δ)

theorem calmK (ht : Ok t) (h : HubOk rH) (hg : Goes t (γOf t rH T (dithOf t δ)) 17) : CalmK t T δ (vw t rH T δ) 18 := by
  have hfl : ∀ n < 18, ∀ j m k, Witness.after t j (LK (vw t rH T δ) n) = .send m k → m = sentAt t (γOf t rH T (dithOf t δ)) j (n + 1) :=
    fun n hn j m k hm => by
      obtain ⟨k', hk'⟩ := after_runK ht h hn (hg.mono (by omega)) j
      rw [hm] at hk'; exact (PartySteps.send.inj hk').1
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj mi ki mj kj hmi hmj hie => ?_, fun n hn i hi m k hm _ j' => ?_⟩
  · obtain ⟨k, hk⟩ := after_runK ht h hn (hg.mono (by omega)) j
    exact ⟨_, k, hk, sentAt_spread _ _ _, sentAt_echo_sub _ (mem_sdiff.1 hj).1 _⟩
  · rw [hfl n hn i mi ki hmi]; rw [hfl n hn j mj kj hmj, sentAt_echo] at hie
    rw [sentAt_echo]
    split_ifs at hie ⊢ with hc
    · exact mem_echo i (mem_sdiff.1 hi).1
    · exact absurd hie (notMem_empty _)
  · rw [hfl n hn i m k hm]
    rcases (show n + 1 ≤ 17 ∨ n = 17 by omega) with hn' | rfl
    · rw [sentAt_entry _ i _ _ j' i, body_runK ht hn' (hg.mono (by omega)) (mem_sdiff.1 hi).2]
      show _ = (γOf t rH T (dithOf t δ) (n + 1)).list i
      rw [γOf, build_fst_le t rH T _ (m := n + 1) (n := n + 1) le_rfl (by omega), build_fst_new]
      rfl
    · rw [sentAt_lock le_rfl]
      show 0 = (γOf t rH T (dithOf t δ) 18).list i
      rw [γOf, build_other 17 18 (by omega), h.late]; rfl
end MoulinMajority.Packed.Wit
