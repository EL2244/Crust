import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreAnswer
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinMajority.Linking.Core (hooks leaves_mono leaves_map')
variable {G : Setup}

def EarlyOpen (s : State G) (dd : Transcript G) (s' : State G) : Prop :=
  WaitsClean s' ∧ s'.sessions = s.sessions ∧ ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.2.1 = dd

theorem worldSettle_open (wide : Bool → X Vals) (first : World G → PrepRun G → PrepResult G → X (Party G → OutputShares)) (w : World G)
    (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : State G) (hc : WaitsClean s) :
    Leaves (fun r : (Response G × World G) × State G => EarlyOpen s a.transcript.afterCommit r.2)
      ((World.settle w (mode (hooks wide) first) c a p).run s) := by
  cases p with
  | send m k => exact ⟨hc, rfl, fun τ h => .inl h⟩
  | fail => exact ⟨hc, rfl, fun τ h => .inl h⟩
  | ask x k => exact x.elim
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => exact ⟨hc, rfl, fun τ h => .inl h⟩
    | some I =>
      simp only [Option.elim]
      have en : ∀ (e : Entry G) (w' : World G), e.transcript = a.transcript.afterCommit →
          Leaves (fun r : (Response G × World G) × State G => EarlyOpen s a.transcript.afterCommit r.2)
            (((fun x => (x, w')) <$> (mode (hooks wide) first).enter e : StateT (State G) X _).run s) := by
        intro e w' he
        rw [StateT.run_map]
        exact leaves_map' (enter_open wide e s hc) fun r v => ⟨v.1, v.2.1, fun τ hτ => he ▸ v.2.2 τ hτ⟩
      split_ifs
      · rw [StateT.run_bind, StateT.run_pure]
        exact en _ _ rfl
      · rw [StateT.run_bind, StateT.run_map]
        refine leaves_bind (P := fun p => p.2 = s) (leaves_map' (p := ((mode (hooks wide) first).firstCommit _ _ κ).run s)
          (P := fun p => p.2 = s) (leaves_map' (leaves_true _) fun _ _ => rfl) fun _ h => h) fun p hp => ?_
        obtain ⟨w1, s1⟩ := p
        simp only at hp
        subst hp
        exact en _ _ rfl
end Refine.MoulinMajorityFull
