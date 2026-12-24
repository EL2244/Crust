import MoulinMajority.Witness.Packed.Rounds
import MoulinMajority.Witness.PackedCoordinator.PairLiars
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit MoulinMajority.Witness MoulinMajority.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Base.Four.Wit.Walk (Walk)
variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem gather_startK (T : Table nine) (δ : Row → ℕ → Pair)
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) (Vw : ℕ → View nine)
    (t : Task nine) (ht : t.Ok) (w₀ : World nine) (s : State nine)
    (hs : ∀ j ∈ hon t, (later nine g).takes t j (s, false) = true) (hnb : w₀.runs.length + nine.n ≤ nine.maxRuns)
    (hcap : w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ nine.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (ridK t Vw) = none)
    (n : ℕ) (prev : Party nine → Response nine) (v : View nine) (opens : Bool) (m : CoordRuns nine) :
    ∃ (w : Party nine → Response nine) (at' : Party nine → ℕ × ℕ) (m' : CoordRuns nine) (w' : World nine) (said : Party nine → Response nine),
      said = (fun j => if j ∈ hon t then w j else .quiet) ∧
      More.Goes g (pairLiars xs key) (gather t v opens fun j => move (.start j t)) m ((n + 1, prev), (w₀, s))
        (actAt key (n + 1) prev said, w, at') m' ((n + 1 + 1, said), (w', s)) ∧
      (∀ j ∈ nine.corrupt, w j = (actAt key (n + 1) prev said).said j) ∧
      (∀ j ∈ hon t, w j = .sent {} ∧ (at' j).1 = More.slot t w₀.runs.length j) ∧
      HalfK t T δ Vw (More.slot t w₀.runs.length) 0 ∅ w' ∧ w'.committed = w₀.committed ∧
      w'.runs.length = w₀.runs.length + #(hon t) ∧ (∀ i < w₀.runs.length, w'.runs[i]? = w₀.runs[i]?) ∧
      w'.tables = w₀.tables := by
  obtain ⟨w, c, m', ⟨w', s'⟩, said, hsaid, hg, hC, hQ, rfl, hlen, hruns, hnm, htb, hpa, -, -, hkeep⟩ :=
    Goes.gatherP (g := g) (xs := xs) (key := key) n prev t v opens (fun j => move (.start j t))
    (fun k z => z.2 = s ∧ z.1.runs.length = w₀.runs.length + #(More.below t k) ∧
      (∀ j ∈ More.below t k, z.1.runs[More.slot t w₀.runs.length j]? = some (runK t T δ Vw 0 j)) ∧
      (∀ b ∈ z.1.runs, ∀ i ∉ nine.corrupt, b.own.1.named i = none) ∧ z.1.tables = w₀.tables ∧ z.1.committed = w₀.committed ∧
      z.1.tags = w₀.tags ∧
      (∀ i : Party nine, k ≤ i → t.IsLeader i →
        z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) ∧
      ∀ i < w₀.runs.length, z.1.runs[i]? = w₀.runs[i]?)
    (fun j y c => y = .sent {} ∧ c = More.slot t w₀.runs.length j)
    (fun j hj ⟨w, s'⟩ ⟨h1, hlen, hruns, hnm, htb, hpa, htg, hc, hkeep⟩ => by
      obtain rfl : s' = s := h1
      obtain ⟨k, hk, hr⟩ := runK_zero t T δ Vw j
      have hlt : #(More.below t j) < nine.n := by
        simpa using card_lt_univ_of_notMem (More.not_below t j)
      dsimp only at hlen hruns hnm htb hpa hc htg hkeep ⊢
      refine ⟨_, _, fun m σ => More.Goes.move _ m σ (walk_start pins (T := T) hδ w s' j t ht
        (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) (by omega) (hs j hj) (hc j le_rfl) hk),
        ⟨rfl, hlen⟩, rfl, ?_, fun i hi => ?_, fun b hb => ?_, htb, hpa, htg, fun i hi hL => ?_, fun i hi => ?_⟩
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
        simpa [List.countP_append, fresh, hjL] using hc i (by omega) hL
      · dsimp only; rw [List.getElem?_append_left (by omega)]; exact hkeep i hi)
    (fun j hj z ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨h1, by rwa [More.below_out t hj], by rwa [More.below_out t hj], h4, h5, h6, h7, fun i hi => h8 i (by omega), h9⟩)
    m (w₀, s) ⟨rfl, by simp [More.below_zero], by simp [More.below_zero], hnamed, rfl, rfl, rfl, fun _ _ _ => hcap, fun _ _ => rfl⟩
  rw [More.below_all] at hlen hruns
  refine ⟨w, c, m', w', said, hsaid, hg, hC, hQ, ⟨fun j hj => ?_, hnm, fun h => by simp at h, fun _ => htb ▸ hun,
    fun i hi m hm s k hs hie => ?_⟩, hpa, hlen, hkeep, htb⟩
  · simp only [notMem_empty, if_false]; exact hruns j hj
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    rw [first_flightK t Vw hs] at hie; simp at hie
end MoulinMajority.Packed.CoordinatorWitness.Pair
