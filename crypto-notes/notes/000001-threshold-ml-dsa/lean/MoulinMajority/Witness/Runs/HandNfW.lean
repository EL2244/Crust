import MoulinMajority.Witness.Runs.HandsLate
import MoulinMajority.Witness.Runs.KeyLate
open MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares)

def heardAtS (q₀ : Party G → PostCommit G (Option ReadyBatch)) (m : ℕ) (j : Party G) : Broadcast G × (Party G → Vals) :=
  ((lateViewS t S own (lqS g t S own q₀ m)).broadcast, lateGotS t S own (lqS g t S own q₀ m) j)

theorem lateAtS_walk (q₀ : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) : ∀ n,
    lateAtS g t S own q₀ n j = walkLog g (q₀ j) ((List.range n).map fun m => heardAtS g t S own q₀ m j)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, walkLog_append, ← lateAtS_walk q₀ j n]
    simp only [lateAtS, heardAtS]
    cases (lateAtS g t S own q₀ n j).2 <;> rfl

def heldH (j : Party G) (o : OutputShares) : Vals := if j ∈ t.parties then cat (2944, 1280) (o .key) (o .blind) else o .keyMask

theorem walk_h1 (key : KeyInfo) (ρ no : ℕ) (j : Party G) (γ0 : Broadcast G × (Party G → Vals)) :
    ∃ k, (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0]).2 =
      .send { body := fun o => { entry := fun _ => if j ∈ t.parties then o .checkCoin else 0 }, echo := t.parties, lists := decide (j ∈ t.parties) } k := by
  simp only [walkLog, resharing, listing, exchange, PartySteps.bind, Functor.map, Function.comp]
  exact ⟨_, rfl⟩

def sent2 (j : Party G) (r : KP × ResharingField.Kq) : Outgoing G OutputShares where
  body o := { entry := fun _ => if j ∈ t.parties ∪ t.receivers then ResharingField.fitSum (2944, 1280) r (heldH t j o) else 0 }
  echo := t.parties ∪ t.receivers
  lists := decide (j ∈ t.parties ∪ t.receivers)

theorem walk_h2 (key : KeyInfo) (ρ no : ℕ) (j : Party G) (γ0 γ1 : Broadcast G × (Party G → Vals)) {c1 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) :
    ∃ k, (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1]).2 =
      .send (sent2 t j (ResharingField.wide (c1 0))) k := by
  simp only [walkLog, servedLog, resharing, listing, exchange, fitted, PartySteps.bind_eq, h1, Option.elim, PartySteps.bind,
    Functor.map, Function.comp, keyLate_pure]
  exact ⟨_, rfl⟩

theorem walk_h3 (key : KeyInfo) (ρ no : ℕ) (j : Party G) (hj : j ∈ t.receivers) (γ0 γ1 γ2 : Broadcast G × (Party G → Vals)) {c1 cx cy : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (hx : fit G.point t.parties t.f γ2.2 = some cx)
    (hy : fit G.point t.receivers (G.f ρ) γ2.2 = some cy)
    (hchk : ResharingField.wide (cx 0 - cy 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) (ResharingField.wide (c1 0)) γ0.1.sum)) :
    (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2]).2 ≠ .fail := by
  simp [walkLog, servedLog, resharing, listing, storing, exchange, fitted, require, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, h1, hx, hy, keyLate_pure, hj, hchk]
end MoulinMajority.Witness
