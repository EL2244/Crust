import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Witness.Runs.LateLock
open Common.Hop
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (noDraw_bind noDraw_call noDraw_pure)
variable {G : Setup} (g : Oracles)

theorem noDraw_digest (k : PK) (m : Bytes) : NoDraw (digest hash k m) := by
  unfold digest
  exact noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_pure _

def muAt (p : ReadyBatch) (m : Bytes) : Bytes := Hop.eval g (digest hash (p.key.pk p.A) m)

theorem signing_start (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    ∃ k, ((fun _ => none) <$> signing t i p ts m : PostCommit G (Option ReadyBatch)) = .ask (.spend p.key p.A m) k ∧
      ∀ mu, ∃ f k', k mu = .send f k' ∧ f.echo = t.parties ∧ ∀ o, (f.body o).entry = 0 :=
  ⟨_, rfl, fun _ => ⟨_, _, rfl, rfl, fun _ => rfl⟩⟩

theorem serve_spend (s : State G) (a : OnlineRun G) (key : KeyInfo) (A : Mat) (m : Bytes) :
    fixed g (s.serve a (.spend key A m)) =
      PMF.pure (Hop.eval g (digest hash (key.pk A) m), { s with sessions := (key.keyNo, a.transcript, m,
        Hop.eval g (digest hash (key.pk A) m)) :: s.sessions }) := by
  simp only [State.serve, fixed_map, fixed_eval g (noDraw_digest _ _), PMF.pure_map]

def waveQ (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) : PostCommit G (Option ReadyBatch) :=
  match ((fun _ => none) <$> signing t i p ts m : PostCommit G (Option ReadyBatch)) with
  | .ask (.spend _ _ _) k => k mu
  | _ => .fail

def waveRun (a : OnlineRun G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) : OnlineRun G :=
  settleRun ⟨a.party, ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩, a.own, [], none, none⟩ (waveQ a.transcript.task a.party p ts m mu)

theorem wave_step (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (pool : ReadyBatch)
    (hk : a.result = some (some pool)) (ts : List ℕ) (msg : Bytes)
    (hts : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧
      s.attemptsSpent + (if a.transcript.task.IsLeader a.party then ts.length else 0) ≤ G.maxAttempts) :
    ∃ y s', fixed g (State.answer realHooks (.sign c ts msg) s) = PMF.pure (y, s') ∧
      s'.runs.length = s.runs.length + 1 ∧ (∀ x ∈ s.tags, x ∈ s'.tags) ∧ (∀ x ∈ s.sessions, x ∈ s'.sessions) ∧
      s'.stored = s.stored ∧ s'.reports = s.reports ∧
      (pool.key.keyNo, (⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩ : Transcript G), msg, muAt g pool msg) ∈ s'.sessions ∧
      (a.party ∈ a.transcript.task.parties → (a.party, (⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩ : Transcript G), (0 : Party G → Vals)) ∈ s'.tags) ∧
      s'.attemptsSpent = s.attemptsSpent + (if a.transcript.task.IsLeader a.party then ts.length else 0) ∧
      (∀ i, i ≠ c → i < s.runs.length → s'.runs[i]? = s.runs[i]?) ∧
      s'.runs[s.runs.length]? = some (waveRun a pool ts msg (muAt g pool msg)) := by
  obtain ⟨k, hq, hk1⟩ := signing_start a.transcript.task a.party pool ts msg
  obtain ⟨f, k', hf, hecho, hent0⟩ := hk1 (muAt g pool msg)
  have hlt : c < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
  simp only [State.answer, hc, hk]
  rw [if_pos hts, hq]
  rw [late_ask g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
    (by simp)]
  rw [serve_spend, PMF.pure_bind]
  dsimp only
  rw [show Hop.eval g (digest hash (pool.key.pk pool.A) msg) = muAt g pool msg from rfl, hf]
  rw [late_fly g _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
    (by simp)]
  refine ⟨_, _, rfl, by simp, fun x hx => ?_, fun x hx => by simp [hx], rfl, rfl, by simp, fun h => ?_, rfl, fun i hi hil => ?_, ?_⟩
  · simp only [Run.send]; split_ifs <;> simp [hx]
  · simp only [Run.send, hecho, if_pos h, hent0]; exact List.mem_cons_self
  · simp only [List.getElem?_set]
    rw [if_neg (by omega), List.getElem?_append_left (by simpa using hil), List.getElem?_set_ne (Ne.symm hi)]
  · have hw : waveQ a.transcript.task a.party pool ts msg (muAt g pool msg) = .send f k' := by
      unfold waveQ; rw [hq]; exact hf
    simp only [waveRun, hw, settleRun, List.getElem?_set, Run.send]
    simp
end MoulinMajority.Witness
