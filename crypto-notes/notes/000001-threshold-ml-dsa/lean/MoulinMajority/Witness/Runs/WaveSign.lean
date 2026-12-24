import MoulinMajority.Witness.Runs.SignsWave
import MoulinMajority.Witness.Runs.WaveCalm
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
variable (t : Task G) (i : Party G)

theorem everyL_signing (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : EveryL (Calm1L t) AnyAsk (signing t i p ts m) := by
  unfold signing
  refine EveryL.bind (EveryL.ask trivial) fun mu => ?_
  try dsimp only
  refine EveryL.bind (EveryL.flight ⟨subset_rfl, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩) fun _ => ?_
  refine EveryL.bind (everyL_spread t i _ _ _ _) fun y => ?_
  obtain ⟨w, _⟩ := y
  refine EveryL.bind (EveryL.ask trivial) fun pick => ?_
  try dsimp only
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  refine EveryL.bind (everyL_opened t i _ _) fun v => ?_
  try dsimp only
  refine EveryL.bind (everyL_opened t i _ _) fun acc => ?_
  try dsimp only
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  exact ⟨⟨empty_subset _, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩, fun _ _ => trivial⟩

def waveKinds : List (Finset (Party G) × Bool) :=
  [(t.parties, false), (t.parties, true), (t.parties, false), (t.parties, false), (t.parties, false), (∅, false)]

theorem kinds_signing (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : Kinds (waveKinds t) (signing t i p ts m) := by
  unfold signing
  refine Kinds.bind_eq (Kinds.ask _) (ks' := waveKinds t) (fun mu => ?_) rfl
  try dsimp only
  refine Kinds.bind_eq (Kinds.flight' rfl rfl)
    (ks' := [(t.parties, true), (t.parties, false), (t.parties, false), (t.parties, false), (∅, false)]) (fun _ => ?_) rfl
  refine Kinds.bind_eq (kinds_spread t i _ _ _ _) (ks' := [(t.parties, false), (t.parties, false), (∅, false)]) (fun y => ?_) rfl
  obtain ⟨w, _⟩ := y
  refine Kinds.bind_eq (Kinds.ask _) (ks' := [(t.parties, false), (t.parties, false), (∅, false)]) (fun pick => ?_) rfl
  try dsimp only
  refine Kinds.bind_eq (Kinds.require _) (ks' := [(t.parties, false), (t.parties, false), (∅, false)]) (fun _ => ?_) rfl
  refine Kinds.bind_eq (kinds_opened t i _ _) (ks' := [(t.parties, false), (∅, false)]) (fun v => ?_) rfl
  try dsimp only
  refine Kinds.bind_eq (kinds_opened t i _ _) (ks' := [(∅, false)]) (fun acc => ?_) rfl
  try dsimp only
  refine Kinds.bind_eq (Kinds.require _) (ks' := [(∅, false)]) (fun _ => ?_) rfl
  exact ⟨_, _, [], rfl, rfl, rfl, fun _ _ => trivial⟩

theorem waveQ_facts (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) :
    EveryL (Calm1L t) AnyAsk (waveQ t i p ts m mu) ∧ Kinds (waveKinds t) (waveQ t i p ts m mu) := by
  obtain ⟨k, hq, -⟩ := signing_start t i p ts m
  have he := EveryL.map (fun _ => (none : Option ReadyBatch)) (everyL_signing t i p ts m)
  have hk := Kinds.map (fun _ => (none : Option ReadyBatch)) (kinds_signing t i p ts m)
  rw [hq] at he hk
  unfold waveQ; rw [hq]
  exact ⟨he.2 mu, hk mu⟩

end MoulinMajority.Witness
