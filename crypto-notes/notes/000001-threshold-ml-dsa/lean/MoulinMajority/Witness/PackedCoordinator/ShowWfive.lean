import MoulinMajority.Witness.PackedCoordinator.ShowSane
import MoulinMajority.Witness.PackedCoordinator.ShowWthree
import MoulinMajority.Witness.PackedCoordinator.ShowWtwo
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair} {i : Party G}
  {Δ : Vals}

theorem body_hvW (hb : t.Batch) (ht : Ok t) (hh : Wit.HubOk rH) (hiC : i ∈ G.corrupt) (hg : Goes t (γW t rH T δ i Δ) 16)
    {n : ℕ} (hn : n ≤ 16) {j : Party G} (hj : j ∉ G.corrupt) {mm : Outgoing G (PartyState G)} {kk : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (hm : Witness.after t j (LK (hvW t rH T δ i Δ) n) = .send mm kk) :
    mm.body (ownT T (runK t T δ (hvW t rH T δ i Δ) n j)) = sW t rH T δ i Δ (n + 1) j := by
  have h0 : γW t rH T δ i Δ 0 = γW t rH T δ i Δ 1 := by
    show γM t rH T (dithOf t δ) i Δ 0 = γM t rH T (dithOf t δ) i Δ 1
    rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
  obtain ⟨k', hk'⟩ := after_runG ht (hvW_alike (t := t) (rH := rH) (T := T) (δ := δ) (i := i) (Δ := Δ)).r h0
    (show n < 18 by omega) (hg.mono hn) j
  rw [hk'] at hm
  obtain ⟨rfl, -⟩ := PartySteps.send.inj hm
  have hji : j ≠ i := fun e => hj (e ▸ hiC)
  rw [bodyM_runK hb hvW_alike ht (by omega) (hg.mono (by omega)) hj]
  have := saidM_stage (r := rH) (T := T) (δ := dithOf t δ) (i := i) (Δ := Δ) ht causal (show 1 ≤ n + 1 by omega)
    (by omega) (by simpa using hg.mono hn) j
  simp only [saidM, hji, and_false, if_false, Nat.add_sub_cancel] at this
  show _ = saidM t (γM t rH T (dithOf t δ) i Δ) (oM t rH T (dithOf t δ) i Δ) i 11 Δ (n + 1) j
  simp only [saidM, hji, and_false, if_false]
  exact this.symm

variable (xs : List (Move G)) (A : ℕ → CorruptReply G)

theorem gather_stepW (hb : t.Batch) (ht : Ok t) (hold : t.parties = univ) (hiC : i ∈ G.corrupt)
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) (hh : Wit.HubOk rH)
    (hg : Goes t (γW t rH T δ i Δ) 16) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 16) (hA : (A (n + 1 + 1)).mute = ∅)
    (hAC : ∀ j ∈ G.corrupt, (A (n + 1 + 1)).said j = .sent (sW t rH T δ i Δ (n + 1) j)) {h : RoundLog G} {v : View G}
    (hs : StageW t rH T δ i Δ n h v) {w₀ : World G} (hw : HalfK t T δ (hvW t rH T δ i Δ) c (n - 1) ∅ w₀)
    (hsane : w₀.Sane Task.plan)
    (hnon : n = 1 → ∀ j ∈ hon t, (hvW t rH T δ i Δ 0).broadcast.nonces j = .inl (c j) ∧
      ∀ j' k, (hvW t rH T δ i Δ 0).broadcast.nonces j' = .inl k → k < w₀.runs.length) (s : State G) (m : CoordRuns G) :
    ∃ w at' m' w', More.Goes g (More.listed xs A) (gather t v (decide (n = 0)) fun j =>
        if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))) m ((n + 1 + 1 : ℕ), (w₀, s))
      (A (n + 1 + 1), w, at') m' ((n + 1 + 2 : ℕ), (w', s)) ∧ (fun j => (w j).body) = sW t rH T δ i Δ (n + 1) ∧
      (∀ j ∈ t.parties, ∃ b, w j = .sent b) ∧ HalfK t T δ (hvW t rH T δ i Δ) c n ∅ w' ∧ w'.committed = w₀.committed ∧
      w'.runs.length = w₀.runs.length ∧ w'.Sane Task.plan := by
  have h0 : γW t rH T δ i Δ 0 = γW t rH T δ i Δ 1 := by
    show γM t rH T (dithOf t δ) i Δ 0 = γM t rH T (dithOf t δ) i Δ 1
    rw [γM_low (show 0 ≤ 10 by omega), γM_low (show 1 ≤ 10 by omega), Wit.γOf_zero t _ T _ hh]
  have e : (fun j => if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j)) : Party G → Coordinator G (Response G)) =
      fun j => move (.reply (c j) v.broadcast (v.priv j)) := funext fun j => if_neg (by omega)
  rw [e]
  obtain ⟨w, at', m', w', hgo, hC, hH, hw', hl, hpa, hsn⟩ := gather_replyS g t T δ (hvW t rH T δ i Δ) xs A (n + 1) hA hδ ht.setup
    hvW_alike.honest c hci hne (N := 17) (n := n - 1) (by omega) (calmM hb hvW_alike ht hh hiC hg) hw hsane
    (fun h0' j hj => by obtain rfl : n = 1 := (by omega); exact hnon rfl j hj)
    (fun j _ => by
      obtain ⟨k, hk⟩ := after_runG ht (hvW_alike (t := t) (rH := rH) (T := T) (δ := δ) (i := i) (Δ := Δ)).r h0
        (show n - 1 + 1 < 18 by omega) (hg.mono (by omega)) j
      exact ⟨_, k, hk⟩) s v hs.view (decide (n = 0)) m
  have hn' : n - 1 + 1 = n := by omega
  have hbw : ∀ j, w j = .sent (sW t rH T δ i Δ (n + 1) j) := fun j => by
    by_cases hjC : j ∈ G.corrupt
    · rw [hC j hjC, hAC j hjC]
    · have hj : j ∈ hon t := by simp [hon, hold, hjC]
      obtain ⟨mm, kk, hmk, hwj⟩ := hH j hj
      rw [hn'] at hmk hwj
      rw [hwj, body_hvW hb ht hh hiC hg hn hjC hmk]
  refine ⟨w, at', m', w', hgo, funext fun j => by rw [hbw j]; rfl, fun j _ => ⟨_, hbw j⟩, by rwa [hn'] at hw', hpa, hl, hsn⟩
end MoulinMajority.Packed.CoordinatorWitness.Show
