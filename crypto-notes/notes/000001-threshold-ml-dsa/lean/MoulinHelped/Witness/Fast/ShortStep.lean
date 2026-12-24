import Common.Hops.Proof.LawVia
import MoulinHelped.Model.Steps
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

def padsAt (s : State G) (d : Transcript G) : Party G → Vals :=
  (s.fast.pads.lookup d).getD fun j => padOver j (d.task.signers \ G.corrupt) (fun i => ((0 : Table G) j i, (0 : Table G) i j)) .online

def formedAt (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) : Vals :=
  (f.body (additiveShares a.transcript.task a.party a.own.2)).sum + padsAt s a.transcript a.party + x

def briefed (s : State G) (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G Unit)
    (x : Vals) : State G :=
  let y := formedAt s a f x
  let b : Message G := { sum := f.shown y }
  let side : FastState G := { s.fast with
    pads := (a.transcript, padsAt s a.transcript) :: s.fast.pads
    marks := ((a.party, a.transcript), y) :: s.fast.marks
    waits := (c, k) :: s.fast.waits }
  { s with runs := s.runs.set c { a with log := (f, b) :: a.log }, fast := side }

theorem brief_fly (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (f : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → Vals) → PostCommit G Unit) (x : Vals) (hf : f.holds (s.last a)) :
    ((.sent { sum := f.shown (formedAt s a f x) } : Response G), briefed s c a f k x) ∈
      (fixed g (State.fastSettle realHooks c x (.send f k) s)).support := by
  simp only [State.fastSettle, hc, Option.elim]
  rw [fixed_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨(f.shown (formedAt s a f x), { s with fast := { s.fast with
    pads := (a.transcript, padsAt s a.transcript) :: s.fast.pads
    marks := ((a.party, a.transcript), formedAt s a f x) :: s.fast.marks } }), ?_, rfl⟩
  show _ ∈ (fixed g (State.padded a f x s)).support
  unfold State.padded
  rw [if_pos hf, fixed_bind]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨padsAt s a.transcript, ?_, ?_⟩
  · unfold padsAt
    cases h : s.fast.pads.lookup a.transcript with
    | none =>
      simp only [Option.elim, Option.getD_none]
      rw [fixed_map]
      refine (PMF.mem_support_map_iff _ _ _).2 ⟨0, ?_, rfl⟩
      rw [show fixed g (sample (unif (Table G)) : X (Table G)) = unif (Table G) from PMF.bind_pure _]
      exact PMF.mem_support_uniformOfFintype _
    | some v => exact (PMF.mem_support_pure_iff _ _).2 rfl
  · exact (PMF.mem_support_pure_iff _ _).2 rfl
end MoulinHelped.Fast.Witness
