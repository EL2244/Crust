import MoulinMajority.Witness.Packed.Rounds
import MoulinMajority.Witness.PackedCoordinator.PairLiars
import MoulinMajority.Witness.PackedCoordinator.PairRuns
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit MoulinMajority.Witness MoulinMajority.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Base.Four.Wit.Walk (Walk)
variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem gather_replyK (T : Table nine) (δ : Row → ℕ → Pair)
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) (Vw : ℕ → View nine)
    (hv : HonestViews Vw) (t : Task nine) (ht : Ok t) (c : Party nine → ℕ) (hci : Set.InjOn c (hon t)) {N e : ℕ}
    (he : e < N) (he1 : e ≤ 1) (hcalm : CalmK t T δ Vw N) (w₀ : World nine) (s : State nine)
    (hw : HalfK t T δ Vw c e ∅ w₀)
    (hne : (hon t).Nonempty) (h0 : e = 0 → ∀ j ∈ hon t, (Vw 0).broadcast.nonces j = .inl (c j) ∧ ∀ j' i, (Vw 0).broadcast.nonces j' = .inl i → i < w₀.runs.length)
    (n : ℕ) (prev : Party nine → Response nine) (opens : Bool) (m : CoordRuns nine) :
    ∃ (w : Party nine → Response nine) (at' : Party nine → ℕ × ℕ) (m' : CoordRuns nine) (w' : World nine) (said : Party nine → Response nine),
      said = (fun j => if j ∈ hon t then w j else .quiet) ∧
      More.Goes g (pairLiars xs key) (gather t (Vw e) opens fun j => move (.reply (c j) (Vw e).broadcast ((Vw e).priv j))) m
        ((n + 1, prev), (w₀, s)) (actAt key (n + 1) prev said, w, at') m' ((n + 1 + 1, said), (w', s)) ∧
      (∀ j ∈ nine.corrupt, w j = (actAt key (n + 1) prev said).said j) ∧
      (∀ j ∈ hon t, ∃ o, w j = .sent ((sentAt t (DK t Vw (e + 1)).reply j (e + 2)).body o)) ∧
      HalfK t T δ Vw c (e + 1) ∅ w' ∧ w'.committed = w₀.committed ∧ w'.runs.length = w₀.runs.length ∧
      ∀ i, (∀ j ∈ hon t, i ≠ c j) → w'.runs[i]? = w₀.runs[i]? := by
  obtain ⟨w, c', m', ⟨w', s'⟩, said, hsaid, hg, hC, hQ, rfl, hw', hlen, hpa, hkeep⟩ :=
    Goes.gatherP (g := g) (xs := xs) (key := key) n prev t (Vw e) opens (fun j => move (.reply (c j) (Vw e).broadcast ((Vw e).priv j)))
    (fun k z => z.2 = s ∧ HalfK t T δ Vw c e (More.below t k) z.1 ∧ z.1.runs.length = w₀.runs.length ∧
      z.1.committed = w₀.committed ∧ ∀ i, (∀ j ∈ hon t, i ≠ c j) → z.1.runs[i]? = w₀.runs[i]?)
    (fun j y _ => ∃ o, y = .sent ((sentAt t (DK t Vw (e + 1)).reply j (e + 2)).body o))
    (fun j hj ⟨w, s'⟩ ⟨h1, hK, hlen, hpa, hkeep⟩ => by
      obtain ⟨k, hk⟩ := after_low t ht Vw (n := e + 1) (by omega) j
      obtain ⟨b, w₁, hst, hK₁, hlen₁, hpa₁, hkeep₁, o, hb⟩ := step_body t T δ (ρ := Task.plan) (U := later nine g) false
        World.ideal 0 (s', false) hv c hci he hcalm hK hj (More.not_below t j)
        (fun h => ⟨(h0 h j hj).1, fun j' i hi => by rw [hlen]; exact (h0 h j hj).2 j' i hi⟩) hk
      refine ⟨.sent b, (w₁, s'), fun m σ => More.Goes.move _ m σ (walk_of_pinned pins hδ hst), ⟨o, by rw [hb]⟩,
        h1, by rw [More.below_in t hj]; exact hK₁, hlen₁.trans hlen, hpa₁.trans hpa, fun i hi => ?_⟩
      rw [hkeep₁ i (hi j hj)]
      exact hkeep i hi)
    (fun j hj z ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by rwa [More.below_out t hj], h3, h4, h5⟩)
    m (w₀, s) ⟨rfl, by rw [More.below_zero]; exact hw, rfl, rfl, fun _ _ => rfl⟩
  rw [More.below_all] at hw'
  exact ⟨w, c', m', w', said, hsaid, hg, hC, hQ, HalfK.next t T δ Vw hne hw', hpa, hlen, hkeep⟩
end MoulinMajority.Packed.CoordinatorWitness.Pair
