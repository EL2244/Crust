import MoulinMajority.Witness.PackedCoordinator.RunCalm
import MoulinMajority.Witness.PackedCoordinator.ShowBuildTwo
import MoulinMajority.Witness.PackedCoordinator.ShowWone
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G} {Δ : Vals}
variable {Vw : ℕ → View G}

theorem DK_replyG {γ : ℕ → Broadcast G} (hr : ∀ n, (Vw n).broadcast = γ (n + 1)) (h0 : γ 0 = γ 1) {n e : ℕ} (hn : 1 ≤ n) (he : e ≤ n) :
    (DK t Vw n).reply e = γ e := by
  simp only [Transcript.reply, DK, List.reverse_reverse, List.getD_eq_getElem?_getD, LK]
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.getD_some, hr, h0]
  · rw [List.getElem?_map, List.getElem?_range (show e - 1 < n by omega), Option.map_some, Option.getD_some, hr,
      Nat.sub_add_cancel he0]

theorem after_runG (ht : Ok t) {γ : ℕ → Broadcast G} (hr : ∀ n, (Vw n).broadcast = γ (n + 1)) (h0 : γ 0 = γ 1) {n : ℕ} (hn : n < 18)
    (hg : Goes t γ n) (j : Party G) : ∃ k, Witness.after t j (LK Vw n) = .send (sentAt t γ j (n + 1)) k := by
  have hs := stages G t ht t.plan j (DK t Vw n) rfl
  have hlen : (DK t Vw n).past.length = n := by simp [DK, LK_length]
  simp only [hlen] at hs
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain ⟨k, hk⟩ := (hs.1 hn (Wit.goes_low _ (by omega))).1
    refine ⟨k, ?_⟩
    rw [Witness.after, ← gots_DK, hk, sentAt_one le_rfl, sentAt_one le_rfl]
  · have hgd : Goes t (DK t Vw n).reply n := (goes_congr fun e he => DK_replyG hr h0 hn0 he).2 hg
    obtain ⟨k, hk⟩ := (hs.1 hn hgd).1
    refine ⟨k, ?_⟩
    rw [Witness.after, ← gots_DK, hk, sentAt_congr j (fun e he => DK_replyG hr h0 hn0 (by omega))]

theorem runM_named (hb : t.Batch) (hA : MAlike t rH T δ i Δ Vw) (n : ℕ) (j : Party G) :
    (runK t T δ Vw n j).own.1.named = if n = 0 then fun _ => none else namedC := by
  induction n with
  | zero => simp only [runK, if_true]; split <;> rfl
  | succ n ih =>
    rw [runK_own_succ, if_neg (by omega)]
    simp only [Witness.heard]
    have hd := runK_dg t T δ Vw n j
    have hl : (runK t T δ Vw n j).transcript.past.length = n := by rw [hd]; simp [DK, LK_length]
    rw [hl]
    split_ifs with h0
    · subst h0
      obtain ⟨-, S, key, K, rfl⟩ := hb
      funext k
      rw [hA.named, hd]
      simp only [namedC, DK, Task.receivers]
      by_cases hk : k ∈ G.corrupt <;> simp [hk]
    · rw [ih, if_neg h0]

theorem ownM_keys (hb : t.Batch) (hA : MAlike t rH T δ i Δ Vw) {n : ℕ} {j : Party G} (hj : j ∉ G.corrupt) :
    (ownT T (runK t T δ Vw n j)).streams = (own₀ T (dithOf t δ) j).streams := by
  funext k
  simp only [ownT, runM_named hb hA, runK_seat, own₀, honestT]
  by_cases hk : k ∈ G.corrupt <;> by_cases hn : n = 0 <;> simp [namedC, hk, hj, hn, Prod.mk_zero_zero]
theorem runM_handed (hA : MAlike t rH T δ i Δ Vw) (ht : Ok t) (hg : Goes t (Wit.γOf t rH T (dithOf t δ)) 9)
    {n : ℕ} (hn : n ≤ 17) (j : Party G) (b : Bool) :
    (runK t T δ Vw n j).own.1.received b j = ((build t rH T (dithOf t δ) n).2 j).received b j := by
  induction n with
  | zero => simp only [runK]; split <;> rfl
  | succ n ih =>
    have e1 : (runK t T δ Vw (n + 1) j).own.1.received = t.receives n (runK t T δ Vw n j).own.1.received ((Vw n).priv j).received := by
      rw [runK_own_succ]
      have hd := runK_dg t T δ Vw n j
      have hl : (runK t T δ Vw n j).transcript.past.length = n := by rw [hd]; simp [DK, LK_length]
      show (runK t T δ Vw n j).transcript.task.receives _ _ _ = _
      rw [hl, hd]; rfl
    have ih' := ih (by omega)
    rw [e1]
    show _ = t.receives (n + 1 - 1) _ _ b j
    rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Task.hands_zero, Task.hands_zero]; exact ih'
    · funext x
      simp only [Task.receives, if_neg ht.packed]
      split_ifs with hx
      · by_cases h10 : n + 1 ≤ 10
        · rw [hA.handed n (by omega), dueM_low ht.packed h10 (by omega) b j,
            due_stage ht causal (by omega) (by omega) (by simpa using hg.mono (show n ≤ 9 by omega)) b j, Nat.add_sub_cancel]
          rfl
        · exfalso
          rw [place_high (show 11 ≤ n + 1 by omega), place_high (show 11 ≤ n + 1 + 1 by omega)] at hx
          omega
      · exact congrFun ih' x

theorem bodyM_runK (hb : t.Batch) (hA : MAlike t rH T δ i Δ Vw) (ht : Ok t) {n : ℕ} (hn : n + 1 ≤ 17)
    (hg : Goes t (γW t rH T δ i Δ) (max n 10)) {j : Party G} (hj : j ∉ G.corrupt) :
    (sentAt t (γW t rH T δ i Δ) j (n + 1)).body (ownT T (runK t T δ Vw n j)) =
      said t (buildM t rH T (dithOf t δ) i Δ n).1 (buildM t rH T (dithOf t δ) i Δ n).2 (n + 1) j := by
  have hγ : ∀ e < n + 1, γW t rH T δ i Δ e = (buildM t rH T (dithOf t δ) i Δ n).1 e :=
    fun e he => buildM_fst_le t rH T _ i Δ (by omega) (by omega)
  have hg9 : Goes t (Wit.γOf t rH T (dithOf t δ)) 9 :=
    (goes_congr fun e he => (γM_low (by omega))).1 (hg.mono (by omega))
  unfold said
  rw [sentAt_congr j hγ]
  refine causal G t ht _ j (n + 1) _ _ ?_ ?_ (fun h3 => ?_) (fun b x hx => ?_)
  · exact (goes_congr fun e he => hγ e (by omega)).1 (hg.mono (by omega))
  · rw [ownM_keys hb hA hj, buildM_keys ht.packed]
  · show (runK t T δ _ n j).own.2 = _
    rw [Run.runA_dith (by omega), buildM_dith ht.packed]
  · show (runK t T δ _ n j).own.1.received b j x = _
    rw [runM_handed hA ht hg9 (by omega), buildM_snd ht.packed]
theorem calmM (hb : t.Batch) (hA : MAlike t rH T δ i Δ Vw) (ht : Ok t) (hh : HubOk rH) (hiC : i ∈ G.corrupt)
    (hg : Goes t (γW t rH T δ i Δ) 16) : CalmK t T δ Vw 17 := by
  have h0 : γW t rH T δ i Δ 0 = γW t rH T δ i Δ 1 := by
    show γM t rH T (dithOf t δ) i Δ 0 = γM t rH T (dithOf t δ) i Δ 1
    rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
  have hfl : ∀ n < 17, ∀ j m k, Witness.after t j (LK Vw n) = .send m k → m = sentAt t (γW t rH T δ i Δ) j (n + 1) :=
    fun n hn j m k hm => by
      obtain ⟨k', hk'⟩ := after_runG ht hA.r h0 (show n < 18 by omega) (hg.mono (by omega)) j
      rw [hk'] at hm; exact (PartySteps.send.inj hm).1.symm
  refine ⟨fun n hn j hj => ?_, fun n hn i' hi' j hj mi ki mj kj hmi hmj hie => ?_, fun n hn i' hi' m k hm _ j' => ?_⟩
  · obtain ⟨k, hk⟩ := after_runG ht hA.r h0 (show n < 18 by omega) (hg.mono (by omega)) j
    exact ⟨_, k, hk, Wit.sentAt_spread _ _ _, Wit.sentAt_echo_sub _ (mem_sdiff.1 hj).1 _⟩
  · rw [hfl n hn i' mi ki hmi]; rw [hfl n hn j mj kj hmj, sentAt_echo] at hie
    rw [sentAt_echo]
    split_ifs at hie ⊢ with hc
    · exact mem_echo i' (mem_sdiff.1 hi').1
    · exact absurd hie (notMem_empty _)
  · rw [hfl n hn i' m k hm]
    have hi'C : i' ≠ i := fun e => (mem_sdiff.1 hi').2 (e ▸ hiC)
    rw [Wit.sentAt_entry _ i' _ _ j' i', bodyM_runK hb hA ht (by omega) (hg.mono (by omega)) (mem_sdiff.1 hi').2,
      hA.r]
    show _ = (γM t rH T (dithOf t δ) i Δ (n + 1)).list i'
    rw [γM_fin (show 1 ≤ n + 1 by omega) (show n + 1 ≤ 17 by omega), Nat.add_sub_cancel]
    simp only [replyM, saidM, hi'C, and_false, if_false]
end MoulinMajority.Packed.CoordinatorWitness.Show
