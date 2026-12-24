import MoulinMajority.Witness.Packed.Rounds
import MoulinMajority.Witness.PackedCoordinator.RunStep
import MoulinMajority.Witness.Runs.MoreJudgeTurns
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit MoulinMajority.Witness.More Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (Vw : ℕ → View G)
  (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅)
  (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
include hA

include hδ in
theorem gather_replyA (hv : HonestViews Vw) (c : Party G → ℕ) (hci : Set.InjOn c (hon t)) (hne : (hon t).Nonempty)
    {N n : ℕ} (hn : n < N) (hcalm : CalmK t T δ Vw N) {w₀ : World G} (hw : HalfK t T δ Vw c n ∅ w₀)
    (h0 : n = 0 → ∀ j ∈ hon t, (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w₀.runs.length)
    (hf : ∀ j ∈ hon t, ∃ m k, Witness.after t j (LK Vw (n + 1)) = .send m k) (s : State G) (v : View G)
    (hvr : v.broadcast = (Vw n).broadcast ∧ v.priv = (Vw n).priv) (opens : Bool) (m : CoordRuns G) :
    ∃ w at' m' w', More.Goes g (More.listed xs A) (gather t v opens fun j => move (.reply (c j) v.broadcast (v.priv j))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, ∃ mm kk, Witness.after t j (LK Vw (n + 1)) = .send mm kk ∧ w j = .sent (mm.body (ownT T (runK t T δ Vw (n + 1) j)))) ∧
      HalfK t T δ Vw c (n + 1) ∅ w' ∧ w'.runs.length = w₀.runs.length ∧ w'.committed = w₀.committed := by
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, rfl, hw', hl, hpa⟩ := More.Goes.gather (g := g) xs A e hA t v opens
    (fun j => move (.reply (c j) v.broadcast (v.priv j)))
    (fun k z => z.2 = s ∧ HalfK t T δ Vw c n (More.below t k) z.1 ∧ z.1.runs.length = w₀.runs.length ∧ z.1.committed = w₀.committed)
    (fun j y _ => ∃ mm kk, Witness.after t j (LK Vw (n + 1)) = .send mm kk ∧ y = .sent (mm.body (ownT T (runK t T δ Vw (n + 1) j))))
    (fun j hj ⟨w, s'⟩ ⟨h1, hw₁, hlen, hpa⟩ => by
      obtain rfl : s' = s := h1
      obtain ⟨mm, kk, hmk⟩ := hf j hj
      obtain ⟨b, w', hst, ⟨hw', hb⟩, hl, hp, -⟩ := stepA t T δ Vw (U := later G g) false World.ideal 0 (s', false) hv c hci hn hcalm
        hw₁ hj (More.not_below t j) (fun h => by
          obtain ⟨h1, h2⟩ := h0 h j hj
          exact ⟨h1, fun j' i hi => by rw [hlen]; exact h2 j' i hi⟩) hmk
      refine ⟨.sent b, (w', s'), fun m σ => More.Goes.move _ m σ ?_, ⟨mm, kk, hmk, by rw [hb]⟩, rfl, by rwa [More.below_in t hj], hl.trans hlen,
        hp.trans hpa⟩
      rw [hvr.1, hvr.2]
      exact walk_of_pinned pins hδ hst)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [More.below_out t hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [More.below_zero], rfl, rfl⟩
  rw [More.below_all] at hw'
  exact ⟨w, a, m', w', hg, hC, hQ, hw'.next t T δ Vw hne, hl, hpa⟩

omit hA in
theorem rid_eq : rid₀ t T δ (fun _ => (Vw 0).broadcast) = ridK t Vw := by
  simp [rid₀, ridK, V, honest, formReply]

include hδ in
theorem gather_startA (ht : t.Ok) (w₀ : World G) (s : State G) (hs : ∀ j ∈ hon t, (later G g).takes t j (s, false) = true)
    (hnb : w₀.runs.length + G.n ≤ G.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (ridK t Vw) = none)
    (v : View G) (opens : Bool) (m : CoordRuns G) :
    ∃ w at' m' w', More.Goes g (More.listed xs A) (gather t v opens fun j => move (.start j t)) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, w j = .sent {} ∧ (at' j).1 = More.slot t w₀.runs.length j) ∧
      HalfK t T δ Vw (More.slot t w₀.runs.length) 0 ∅ w' ∧ w'.committed = w₀.committed := by
  obtain ⟨w, at', m', w', hg, hC, hH, hw, hpa⟩ := gather_start g t T δ (fun _ => (Vw 0).broadcast) xs A e hA hδ ht w₀ s hs hnb hcap hnamed
    (by rw [rid_eq]; exact hun) v opens m
  refine ⟨w, at', m', w', hg, hC, hH, ⟨fun j hj => ?_, hw.named, fun h => by simp at h, fun _ => ?_, fun i hi m hm sk k hs hie => ?_⟩, hpa⟩
  · have := hw.runs j hj
    simp only [notMem_empty, if_false] at this ⊢
    rw [this]
    obtain ⟨k, hk, hr⟩ := runAt_zero t T δ (fun _ => (Vw 0).broadcast) j
    obtain ⟨k', hk', hr'⟩ := runK_zero t T δ Vw j
    rw [hk] at hk'; obtain ⟨-, rfl⟩ := PartySteps.send.inj hk'
    rw [hr, hr']
  · have := hw.unseen (by simp)
    rwa [rid_eq] at this
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨k', hk', -⟩ := runK_zero t T δ Vw i
    simp only [Witness.after, LK, List.range_zero, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at hs
    rw [← hs.1] at hie; simp at hie
end MoulinMajority.Packed.CoordinatorWitness.Run
