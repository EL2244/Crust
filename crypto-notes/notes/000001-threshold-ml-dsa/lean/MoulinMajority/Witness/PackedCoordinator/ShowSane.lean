import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Packed.Rounds
import MoulinMajority.Witness.PackedCoordinator.RunStep
import MoulinMajority.Witness.Runs.MoreJudgeGather
import MoulinMajority.Witness.Runs.MoreJudgeRound
import MoulinMajority.Witness.Runs.MoreSigEarly
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit MoulinMajority.Witness.More Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (Vw : ℕ → View G)
  (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ) (hA : (A (e + 1)).mute = ∅)
  (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
include hA hδ

theorem gather_replyS (hG : G.Ok) (hv : HonestViews Vw) (c : Party G → ℕ) (hci : Set.InjOn c (hon t))
    (hne : (hon t).Nonempty) {N n : ℕ} (hn : n < N) (hcalm : CalmK t T δ Vw N) {w₀ : World G}
    (hw : HalfK t T δ Vw c n ∅ w₀) (hsane : w₀.Sane Task.plan)
    (h0 : n = 0 → ∀ j ∈ hon t, (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w₀.runs.length)
    (hf : ∀ j ∈ hon t, ∃ m k, Witness.after t j (LK Vw (n + 1)) = .send m k) (s : State G) (v : View G)
    (hvr : v.broadcast = (Vw n).broadcast ∧ v.priv = (Vw n).priv) (opens : Bool) (m : CoordRuns G) :
    ∃ w at' m' w', More.Goes g (More.listed xs A) (gather t v opens fun j => move (.reply (c j) v.broadcast (v.priv j))) m
      ((e + 1 : ℕ), (w₀, s)) (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, ∃ mm kk, Witness.after t j (LK Vw (n + 1)) = .send mm kk ∧
        w j = .sent (mm.body (ownT T (runK t T δ Vw (n + 1) j)))) ∧
      HalfK t T δ Vw c (n + 1) ∅ w' ∧ w'.runs.length = w₀.runs.length ∧ w'.committed = w₀.committed ∧ w'.Sane Task.plan := by
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, rfl, hw', hl, hpa, hs'⟩ := More.Goes.gather (g := g) xs A e hA t v opens
    (fun j => move (.reply (c j) v.broadcast (v.priv j)))
    (fun k z => z.2 = s ∧ HalfK t T δ Vw c n (More.below t k) z.1 ∧ z.1.runs.length = w₀.runs.length ∧
      z.1.committed = w₀.committed ∧ z.1.Sane Task.plan)
    (fun j y _ => ∃ mm kk, Witness.after t j (LK Vw (n + 1)) = .send mm kk ∧ y = .sent (mm.body (ownT T (runK t T δ Vw (n + 1) j))))
    (fun j hj ⟨w, s'⟩ ⟨h1, hw₁, hlen, hpa, hsn⟩ => by
      obtain rfl : s' = s := h1
      obtain ⟨mm, kk, hmk⟩ := hf j hj
      obtain ⟨b, w', hst, ⟨hw', hb⟩, hl, hp, -⟩ := Run.stepA t T δ Vw (ρ := Task.plan) (U := later G g) false World.ideal 0 (s', false) hv c hci hn
        hcalm hw₁ hj (More.not_below t j) (fun h => by
          obtain ⟨h1, h2⟩ := h0 h j hj
          exact ⟨h1, fun j' i hi => by rw [hlen]; exact h2 j' i hi⟩) hmk
      have hsn' : w'.Sane Task.plan :=
        More.sane_path (g := g) hG (z := (w, (s', false))) (z' := (w', (s', false)))
          (Path.pinned g T δ hδ pins hst) hsn
      refine ⟨.sent b, (w', s'), fun m σ => More.Goes.move _ m σ ?_, ⟨mm, kk, hmk, by rw [hb]⟩, rfl,
        by rwa [More.below_in t hj], hl.trans hlen, hp.trans hpa, hsn'⟩
      rw [hvr.1, hvr.2]
      exact walk_of_pinned pins hδ hst)
    (fun j hj z ⟨h1, h2, h3, h4⟩ => ⟨h1, by rwa [More.below_out t hj], h3, h4⟩) m (w₀, s)
    ⟨rfl, by rwa [More.below_zero], rfl, rfl, hsane⟩
  rw [More.below_all] at hw'
  exact ⟨w, a, m', w', hg, hC, hQ, hw'.next t T δ Vw hne, hl, hpa, hs'⟩
theorem gather_startS (hG : G.Ok) (ht : t.Ok) (w₀ : World G) (s : State G) (hs : ∀ j ∈ hon t, (later G g).takes t j (s, false) = true)
    (hnb : w₀.runs.length + G.n ≤ G.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (ridK t Vw) = none)
    (hsane : w₀.Sane Task.plan) (v : View G) (opens : Bool) (m : CoordRuns G) :
    ∃ w at' m' w', More.Goes g (More.listed xs A) (gather t v opens fun j => move (.start j t)) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s)) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, w j = .sent {} ∧ (at' j).1 = More.slot t w₀.runs.length j) ∧
      HalfK t T δ Vw (More.slot t w₀.runs.length) 0 ∅ w' ∧ w'.committed = w₀.committed ∧ w'.Sane Task.plan := by
  obtain ⟨w, c, m', ⟨w', s'⟩, hg, hC, hQ, rfl, -, hruns, hnm, htb, hpa, -, hsn⟩ := More.Goes.gather (g := g) xs A e hA t v opens
    (fun j => move (.start j t))
    (fun k z => z.2 = s ∧ z.1.runs.length = w₀.runs.length + #(More.below t k) ∧
      (∀ j ∈ More.below t k, z.1.runs[More.slot t w₀.runs.length j]? = some (runAt t T δ (fun _ => (Vw 0).broadcast) 0 j)) ∧
      (∀ b ∈ z.1.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) ∧ z.1.tables = w₀.tables ∧ z.1.committed = w₀.committed ∧
      (∀ i : Party G, k ≤ i → t.IsLeader i →
        z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) ∧ z.1.Sane Task.plan)
    (fun j y c => y = .sent {} ∧ c = More.slot t w₀.runs.length j)
    (fun j hj ⟨w, s'⟩ ⟨h1, hlen, hruns, hnm, htb, hpa, hc, hsn⟩ => by
      obtain rfl : s' = s := h1
      obtain ⟨k, hk, hr⟩ := runAt_zero t T δ (fun _ => (Vw 0).broadcast) j
      have hlt : #(More.below t j) < G.n := by
        simpa using card_lt_univ_of_notMem (More.not_below t j)
      dsimp only at hlen hruns hnm htb hpa hc hsn ⊢
      have hst := start_eq (T := T) (δ := δ) (ρ := Task.plan) (U := later G g) false World.ideal 0 w (s', false) j t ht
        (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) (by omega) (hs j hj) (hc j le_rfl) hk
      have hsn' : ({ w with runs := w.runs ++ [fresh t j k] } : World G).Sane Task.plan :=
        More.sane_path (g := g) hG (z := (w, (s', false))) (Path.pinned g T δ hδ pins hst) hsn
      refine ⟨_, _, fun m σ => More.Goes.move _ m σ (walk_start pins (T := T) hδ w s' j t ht
        (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) (by omega) (hs j hj) (hc j le_rfl) hk),
        ⟨rfl, hlen⟩, rfl, ?_, fun i hi => ?_, fun b hb => ?_, htb, hpa, fun i hi hL => ?_, hsn'⟩
      · simp [More.below_in t hj, More.not_below, hlen, add_assoc]
      · rw [More.below_in t hj, mem_insert] at hi
        rcases hi with rfl | hi
        · simp [More.slot, ← hlen, hr]
        · have := hruns i hi
          dsimp only
          rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]
      · rcases List.mem_append.1 hb with hb | hb
        · exact hnm b hb
        · rw [List.mem_singleton.1 hb]; exact fun _ _ => rfl
      · have hjL : ¬ t.IsLeader j := fun h => by have := Leads_unique t hL h; subst this; omega
        simpa [List.countP_append, fresh, hjL] using hc i (by omega) hL)
    (fun j hj z ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      ⟨h1, by rwa [More.below_out t hj], by rwa [More.below_out t hj], h4, h5, h6, fun i hi => h7 i (by omega), h8⟩)
    m (w₀, s) ⟨rfl, by simp [More.below_zero], by simp [More.below_zero], hnamed, rfl, rfl, fun _ _ _ => hcap, hsane⟩
  rw [More.below_all] at hruns
  refine ⟨w, c, m', w', hg, hC, hQ, ⟨fun j hj => ?_, hnm, fun h => by simp at h, fun _ => ?_, fun i hi m hm sk k hs hie => ?_⟩,
    hpa, hsn⟩
  · have := hruns j hj
    simp only [notMem_empty, if_false] at this ⊢
    rw [this]
    obtain ⟨k, hk, hr⟩ := runAt_zero t T δ (fun _ => (Vw 0).broadcast) j
    obtain ⟨k', hk', hr'⟩ := runK_zero t T δ Vw j
    rw [hk] at hk'; obtain ⟨-, rfl⟩ := PartySteps.send.inj hk'
    rw [hr, hr']
  · rw [htb]
    exact hun
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨k', hk', -⟩ := runK_zero t T δ Vw i
    simp only [Witness.after, LK, List.range_zero, List.map_nil, PartySteps.after_nil, hk', PartySteps.send.injEq] at hs
    rw [← hs.1] at hie; simp at hie
end MoulinMajority.Packed.CoordinatorWitness.Show
