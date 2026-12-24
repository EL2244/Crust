import MoulinHelped.Witness.Runs.HandsLate
import MoulinHelped.Witness.Runs.KeyLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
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

def listH (j : Party G) (k of : ℕ) (x : OutputShares → Vals) (s : Vals) (y : OutputShares → Vals) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if j ∈ t.testers then y o else 0 }, echo := t.testers, lists := decide (j ∈ t.testers),
    step := .tag k of x s }
def heldH (d : Vals) (o : OutputShares) : Vals := cut (5912, 2608) (o .keyMask + d)
def restH (d : Vals) : Vals := skip (5912, 2608) d
def moreH (r : Check.Kp × Kq) (o : OutputShares) : Vals := fitSum (5960, 2704) r (cat (5912, 2608) (o .keyMask) (o .tagTest))

theorem late_pure_bind {α β : Type} (a : α) (f : α → PostCommit G β) : PartySteps.bind (pure a : PostCommit G α) f = f a := rfl

variable (key : KeyInfo) (ρ no : ℕ) (j : Party G) (hj : j ∈ t.receivers)
include hj

theorem walk_h1 (γ0 : Broadcast G × (Party G → Vals)) :
    ∃ k, (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0]).2 =
      .send (listH t j 2 key.keyNo (heldH γ0.1.sum) (restH γ0.1.sum) (entryCoin 7)) k := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, PartySteps.bind_eq, PartySteps.bind, Functor.map]
  exact ⟨_, rfl⟩

theorem walk_h2 (γ0 γ1 : Broadcast G × (Party G → Vals)) {c1 : ℕ → Vals} (h1 : fit G.point t.testers (t.degree true) γ1.2 = some c1) :
    ∃ k, (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1]).2 =
      .send (listH t j 3 key.keyNo (heldH γ0.1.sum) (restH γ0.1.sum) (entryKey (heldH γ0.1.sum) moreH (wide (c1 0)))) k := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, tagList, listing,
    fitted, h1, Option.elim, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, late_pure_bind]
  exact ⟨_, rfl⟩

theorem walk_h3 (γ0 γ1 γ2 : Broadcast G × (Party G → Vals)) {c1 c2 : ℕ → Vals}
    (h1 : fit G.point t.testers (t.degree true) γ1.2 = some c1) (h2 : fit G.point t.testers (t.degree true) γ2.2 = some c2) :
    ∃ k, (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2]).2 =
      .send (listH t j 4 key.keyNo (heldH γ0.1.sum) (restH γ0.1.sum)
        (entryGap (heldH γ0.1.sum) (restH γ0.1.sum) (wide (c1 0)) (c2 0))) k := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, testedGap, tagList,
    listing, fitted, h1, h2, Option.elim, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, late_pure_bind]
  exact ⟨_, rfl⟩

theorem walk_h4 (γ0 γ1 γ2 γ3 : Broadcast G × (Party G → Vals)) {c1 c2 c3 : ℕ → Vals}
    (h1 : fit G.point t.testers (t.degree true) γ1.2 = some c1) (h2 : fit G.point t.testers (t.degree true) γ2.2 = some c2)
    (h3 : fit G.point t.testers (t.degree true) γ3.2 = some c3) :
    ∃ k, (walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2, γ3]).2 =
      .send (listH t j 5 key.keyNo (heldH γ0.1.sum) (restH γ0.1.sum) (entryTest (restH γ0.1.sum) (wide (c3 0)))) k := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, testedGap,
    testedTest, tagList, listing, fitted, h1, h2, h3, Option.elim, PartySteps.bind_eq, PartySteps.bind, Functor.map,
    Function.comp_apply, late_pure_bind]
  exact ⟨_, rfl⟩

theorem walk_h5 (γ0 γ1 γ2 γ3 γ4 : Broadcast G × (Party G → Vals)) {c1 c2 c3 c4 : ℕ → Vals}
    (h1 : fit G.point t.testers (t.degree true) γ1.2 = some c1) (h2 : fit G.point t.testers (t.degree true) γ2.2 = some c2)
    (h3 : fit G.point t.testers (t.degree true) γ3.2 = some c3) (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4)
    (hz : wide (c4 0) = 0) :
    ∃ k, walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2, γ3, γ4] =
      ([.store { key with runNo := no, committee := ρ } (heldH γ0.1.sum)], .send { echo := t.receivers } k) := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, testedGap,
    testedTest, tagList, listing, storing, ask, fitted, h1, h2, h3, h4, hz, Option.elim, PartySteps.bind_eq, PartySteps.bind,
    Functor.map, Function.comp_apply, late_pure_bind, if_true]
  exact ⟨_, rfl⟩

theorem walk_h6 (γ0 γ1 γ2 γ3 γ4 γ5 : Broadcast G × (Party G → Vals)) {c1 c2 c3 c4 : ℕ → Vals}
    (h1 : fit G.point t.testers (t.degree true) γ1.2 = some c1) (h2 : fit G.point t.testers (t.degree true) γ2.2 = some c2)
    (h3 : fit G.point t.testers (t.degree true) γ3.2 = some c3) (h4 : fit G.point t.testers (t.degree true) γ4.2 = some c4)
    (hz : wide (c4 0) = 0) :
    walkLog g ((fun _ => none) <$> resharing t j key ρ no : PostCommit G (Option ReadyBatch)) [γ0, γ1, γ2, γ3, γ4, γ5] =
      ([.report { key with runNo := no, committee := ρ }], .done none) := by
  simp only [walkLog, servedLog, resharing, exchange, require, if_pos hj, tested_eq, testedKey, testedGap,
    testedTest, tagList, listing, storing, ask, fitted, h1, h2, h3, h4, hz, Option.elim, PartySteps.bind_eq, PartySteps.bind,
    Functor.map, Function.comp_apply, late_pure_bind, if_true]

end MoulinHelped.Witness
