-- Counterpart under static corruption: `MoulinMajority.Proof.TopEngineAll`.
import Common.Hops.Proof.LawSim
import MoulinMajority.Adaptive.Static.Proof.TopEngineStep
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val_le_rel avg_le_avg)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem worth_redraw_le (programs : ProgramLaws) (keeps : Keeps) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (U : Above G)
    (k : ℕ) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) pay A s ≤
      worth Task.plan (mode' Task.plan U true World.ideal k) pay A s := by
  obtain ⟨h0, h1, h2⟩ := keeps G Task.plan hG hρ
  set μR := mode' Task.plan U true (·.redraw Task.plan) k
  set μI := mode' Task.plan U true World.ideal k
  have same (x : Move G) (z : World G × U.σ) (hz : z.1.Sane Task.plan) : step Task.plan μI x z = step Task.plan μR x z := by
    have e : μI = { μR with firstCommit := μI.firstCommit } := rfl
    unfold step
    rw [e, answer_eq h1 μR μI.firstCommit (fun w a κ g => (first_eq programs hG U k g).symm) hz x]
  unfold worth
  refine val_le_rel (fun (z z' : World G × U.σ) => z = z' ∧ z.1.Sane Task.plan) (fun a z z' e => by rw [e.1]) (fun x z z' F F' e hF => ?_) A
    (World.empty, s) (World.empty, s) ⟨rfl, h0⟩
  obtain ⟨rfl, hz⟩ := e
  rw [same x z hz]
  refine avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, ?_⟩
  exact h1 x z.1 (r.1, r.2.1) hz (h2 U μR x z r hr)

theorem engine_of (opens : EarlyOpenings) (planned : Planned) (programs : ProgramLaws) (keeps : Keeps) : EarlyOpeningsForPrograms := by
  intro G α U pay A s hG hU
  have hρ : Fitting (G := G) Task.plan := planned G hG
  have o := opens G α Task.plan U pay A s hG hρ hU
  rw [mode'_zero Task.plan U World.ideal (·.redraw Task.plan)]
  exact o.trans (add_le_add (worth_redraw_le programs keeps hG hρ U G.maxRuns pay A s) le_rfl)
end MoulinMajority.Adaptive
