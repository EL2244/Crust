import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.PostPut
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Runs.SignsAll
import MoulinHelped.Witness.Runs.WaveLock
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def SignsTied : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (S : Finset (Party G)) (K : ℕ), G.Ok ∧ G.n = 3 ∧
  Reached g z ∧ Stored z key.committee key ∧ (Task.batch S key K).Ok ∧ (∃ j, (j, key) ∈ z.2.1.reports) ∧
  ∃ y ∈ z.2.1.sessions, y.1 = key.keyNo ∧ y.2.1.task = .batch S key K ∧ z.2.1.Signed y.2.1 ∧
    ∀ j ∈ S \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧ a.log.length = 6

theorem DlW_suffix {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) : ∀ n, D₀.past <:+ (DlW g t S own D₀ q₀ n).past
  | 0 => List.suffix_refl _
  | n + 1 => (DlW_suffix g t S own D₀ q₀ n).trans (List.suffix_cons _ _)

def WaveEndsT (g : Oracles) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1))
    (ts : List ℕ) (m : Bytes) : Prop :=
  ∀ (z₃ : Play (trio 1)) (base : ℕ), Reached g z₃ →
    (∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      z₃.2.1.runs[base + j.val]? = some (waveRun a (p j) ts m (muAt g (p j) m))) →
    (∀ j : Party (trio 1), (j, waveDg D₀ ts m, (0 : Party (trio 1) → MoulinMajority.Vals)) ∈ z₃.2.1.tags) →
    ∃ xs z', Path Task.plan g z₃ xs z' ∧ (∀ j : Party (trio 1), ∃ a ∈ z'.2.1.runs, a.party = j ∧ a.transcript.task = D₀.task ∧
        (waveDg D₀ ts m).past <:+ a.transcript.past ∧ a.log.length = 6) ∧
      (∀ x ∈ z₃.2.1.tags, x ∈ z'.2.1.tags) ∧ (∀ x ∈ z₃.2.1.sessions, x ∈ z'.2.1.sessions) ∧
      (∀ x ∈ z₃.2.1.stored, x ∈ z'.2.1.stored) ∧ (∀ x ∈ z₃.2.1.reports, x ∈ z'.2.1.reports)
end MoulinHelped.Witness
