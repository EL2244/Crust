import MoulinMajority.Witness.PackedCoordinator.RunGather
import MoulinMajority.Witness.PackedCoordinator.RunStage
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}

theorem Stage.of_flights {n : ℕ} {h h' : RoundLog G} {v : View G} (hs : Stage t rH T δ n h v) (e : h'.rounds = h.rounds) :
    Stage t rH T δ n h' v := ⟨e ▸ hs.len, fun m hm => e ▸ hs.get m hm, hs.view, e ▸ hs.last⟩

theorem Stage.snoc {n : ℕ} {h : RoundLog G} (hlen : h.rounds.length = n)
    (hget : ∀ m < n, ∃ y : View G, h.rounds[m]? = some (sd t rH T δ (m + 1), y) ∧ y.broadcast = γH t rH T δ (m + 1)) {v' : View G}
    (hvr : v'.broadcast = (hv t rH T δ n).broadcast) (hvp : v'.priv = (hv t rH T δ n).priv) {h' : RoundLog G}
    (hh' : h'.rounds = h.rounds ++ [(sd t rH T δ (n + 1), v')]) : Stage t rH T δ (n + 1) h' v' := by
  refine ⟨by rw [hh', List.length_append, hlen]; rfl, fun m hm => ?_, ⟨hvr, hvp⟩, by rw [hh']; simp⟩
  rcases (show m < n ∨ m = n by omega) with hm' | rfl
  · obtain ⟨y, hy, hyr⟩ := hget m hm'
    exact ⟨y, by rw [hh', List.getElem?_append_left (by omega)]; exact hy, hyr⟩
  · exact ⟨v', by rw [hh', List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl, hvr⟩

theorem body_hv (ht : Ok t) (hh : HubOk rH) (hg : Goes t (γH t rH T δ) 17) {n : ℕ} (hn : n ≤ 17) {j : Party G} (hj : j ∉ G.corrupt)
    {mm : Outgoing G (PartyState G)} {kk : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (hm : Witness.after t j (LK (hv t rH T δ) n) = .send mm kk) :
    mm.body (ownT T (runK t T δ (hv t rH T δ) n j)) = sd t rH T δ (n + 1) j := by
  obtain ⟨k', hk'⟩ := after_runK ht hh (show n < 18 by omega) (hg.mono (by omega)) j
  rw [afterA hv_alike, hk'] at hm
  obtain ⟨rfl, -⟩ := PartySteps.send.inj hm
  rcases (show n + 1 ≤ 17 ∨ n = 17 by omega) with hn' | rfl
  · rw [bodyA_runK hv_alike ht hn' (hg.mono (by omega)) hj]
    exact (said_stage ht causal (by omega) (by omega) (by omega) (hg.mono (by omega)) j).symm
  · simp only [sd, said, sentAt_lock (show 18 ≤ 17 + 1 by omega)]

variable (xs : List (Move G)) (A : ℕ → CorruptReply G)

theorem gather_step (ht : Ok t) (hold : t.parties = univ) (hC : G.corrupt = ∅)
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) (hh : HubOk rH)
    (hg : Goes t (γH t rH T δ) 17) (c : Party G → ℕ) (hci : Set.InjOn c (Witness.hon t)) (hne : (Witness.hon t).Nonempty)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 17) (hA : (A (n + 1 + 1)).mute = ∅) {h : RoundLog G} {v : View G} (hs : Stage t rH T δ n h v)
    {w₀ : World G} (hw : HalfK t T δ (hv t rH T δ) c (n - 1) ∅ w₀)
    (hnon : n = 1 → ∀ j ∈ Witness.hon t, (hv t rH T δ 0).broadcast.nonces j = .inl (c j) ∧
      ∀ j' i, (hv t rH T δ 0).broadcast.nonces j' = .inl i → i < w₀.runs.length) (s : State G) (m : CoordRuns G) :
    ∃ w at' m' w', More.Goes g (More.listed xs A) (gather t v (decide (n = 0)) fun j =>
        if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))) m ((n + 1 + 1 : ℕ), (w₀, s))
      (A (n + 1 + 1), w, at') m' ((n + 1 + 2 : ℕ), (w', s)) ∧ (fun j => (w j).body) = sd t rH T δ (n + 1) ∧
      (∀ j ∈ t.parties, ∃ b, w j = .sent b) ∧ HalfK t T δ (hv t rH T δ) c n ∅ w' ∧ w'.committed = w₀.committed ∧
      w'.runs.length = w₀.runs.length := by
  have hon : ∀ j, j ∈ Witness.hon t := fun j => by simp [Witness.hon, hold, hC]
  have e : (fun j => if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j)) : Party G → Coordinator G (Response G)) =
      fun j => move (.reply (c j) v.broadcast (v.priv j)) := funext fun j => if_neg (by omega)
  rw [e]
  obtain ⟨w, at', m', w', hgo, -, hH, hw', hl, hpa⟩ := gather_replyA g t T δ (hv t rH T δ) xs A (n + 1) hA hδ hv_alike.honest c hci hne
    (N := 18) (n := n - 1) (by omega) (calmA hv_alike ht hh hg) hw (fun h0 j hj => by obtain rfl : n = 1 := (by omega); exact hnon rfl j hj)
    (fun j _ => by
      obtain ⟨k, hk⟩ := after_runK ht hh (show n - 1 + 1 < 18 by omega) (hg.mono (by omega)) j
      exact ⟨_, k, by rw [afterA hv_alike]; exact hk⟩) s v hs.view (decide (n = 0)) m
  have hn' : n - 1 + 1 = n := by omega
  have hb : ∀ j, w j = .sent (sd t rH T δ (n + 1) j) := fun j => by
    obtain ⟨mm, kk, hmk, hwj⟩ := hH j (hon j)
    rw [hn'] at hmk hwj
    rw [hwj, body_hv ht hh hg hn (by simp [hC]) hmk]
  refine ⟨w, at', m', w', hgo, funext fun j => by rw [hb j]; rfl, fun j _ => ⟨_, hb j⟩, by rwa [hn'] at hw', hpa, hl⟩
end MoulinMajority.Packed.CoordinatorWitness.Run
