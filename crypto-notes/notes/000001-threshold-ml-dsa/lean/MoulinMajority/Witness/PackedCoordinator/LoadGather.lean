import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.MoreJudgeGather
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority MoulinMajority.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup} {g : Oracles}

theorem Goes.gather2 (xs : List (Move G)) (A : ℕ → CorruptReply G) (n : ℕ) (hA : (A (n + 1)).mute = ∅) (t : Task G) (v : View G)
    (opens : Bool) (x : Party G → Coordinator G (Response G)) (I : ℕ → GameState G → Prop) (Q : Party G → Response G → ℕ × ℕ → Prop)
    (hx : ∀ j ∈ hon t, ∀ z, I j z → ∃ w z', (∀ m σ, Goes g (listed xs A) (x j) m (σ, z) w m (σ, z')) ∧
      Q j w (z.1.runs.length, z.2.runs.length) ∧ I (j + 1) z')
    (hskip : ∀ j ∉ hon t, ∀ z, I j z → I (j + 1) z) (m : CoordRuns G) (z : GameState G) (hz : I 0 z) :
    ∃ w c m' z', Goes g (listed xs A) (MoulinMajority.gather t v opens x) m ((n + 1 : ℕ), z) (A (n + 1), w, c) m' ((n + 2 : ℕ), z') ∧
      (∀ j ∈ G.corrupt, w j = (A (n + 1)).said j) ∧ (∀ j ∈ hon t, Q j (w j) (c j)) ∧ (∀ j ∉ hon t, j ∉ G.corrupt → w j = .quiet) ∧
      I G.n z' := by
  obtain ⟨y, m₁, z₁, h₁, hy, hI⟩ := Goes.each (g := g) (B := listed xs A) (n + 1 : ℕ) G.n
    (fun j => if j ∈ t.parties \ G.corrupt then do
      let c := ((← MoulinMajority.move .look).2, (← MoulinMajority.move (.online .look)).2.1.length); let w ← x j
      let c' := ((← MoulinMajority.move .look).2, (← MoulinMajority.move (.online .look)).2.1.length)
      modify fun s => { s with prep := s.prep ++ List.Ico c.1 c'.1, online := s.online ++ List.Ico c.2 c'.2 }
      Pure.pure (w, c)
    else Pure.pure (.quiet, 0)) I (fun j a => (j ∈ hon t → Q j a.1 a.2) ∧ (j ∉ hon t → a.1 = .quiet)) (fun j m z hz => by
      by_cases hj : j ∈ hon t
      · obtain ⟨w, z', hw, hQ, hI⟩ := hx j hj z hz
        rw [if_pos (show j ∈ t.parties \ G.corrupt from hj)]
        refine ⟨_, _, z', (Goes.move _ _ _ (walk_look g _)).bind ((Goes.move _ _ _ (walk_after_look g _)).bind ((hw _ _).bind
            ((Goes.move _ _ _ (walk_look g _)).bind ((Goes.move _ _ _ (walk_after_look g _)).bind
              (Goes.bind (hub_modify _ _ _) (Goes.pure _ _ _)))))), ⟨fun _ => ?_, fun h => absurd hj h⟩, hI⟩
        simpa only [List.length_map] using hQ
      · rw [if_neg (show ¬ j ∈ t.parties \ G.corrupt from hj)]
        exact ⟨_, m, z, Goes.pure _ _ _, ⟨fun h => absurd h hj, fun _ => rfl⟩, hskip j hj z hz⟩) m z hz
  refine ⟨_, _, _, z₁, h₁.bind ((Goes.hear xs A _ _ n _).bind (Goes.bind (hub_modify _ _ _) (Goes.pure _ _ _))),
    fun j hj => ?_, fun j hj => ?_, fun j hj hjC => ?_, hI⟩
  · simp only [hA, notMem_empty, if_false, hj, if_true]
  · simp only [hA, notMem_empty, if_false, (mem_sdiff.1 hj).2]
    exact (hy j).1 hj
  · simp only [hA, notMem_empty, if_false, hjC]
    exact (hy j).2 hj
end MoulinMajority.Witness.More
