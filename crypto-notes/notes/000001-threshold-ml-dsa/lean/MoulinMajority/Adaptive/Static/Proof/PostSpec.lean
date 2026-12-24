-- Counterpart under static corruption: `MoulinMajority.Proof.PostSpec`.
import MoulinMajority.Adaptive.Static.Model.Steps
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α : Type} (ρ : Task G → Plan) {U : Above G}

abbrev First (U : Above G) := World G → PrepRun G → PrepResult G → Laws U (Party G → OutputShares)
def withFirst (f : First U) : Mode G (Laws U) := { mode' ρ U false (fun _ _ _ => PMF.pure 0) 0 with firstCommit := f }
def First.Local (k : ℕ) (f : First U) : Prop := ∀ (w : World G) a κ (ω : Draw G),
  (w.tables.map (·.1)).Nodup → w.index a.transcript ≠ some k → f (w.put k ω) a κ = f w a κ
def AtPass (k : ℕ) (x : Move G) (w : World G) : Prop := ∃ c r p a κ, x = .reply c r p ∧ w.runs[c]? = some a ∧
  w.index a.transcript = some k ∧ (∀ I ∈ a.transcript.sid, w.committed.lookup I = none) ∧
  a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (.done κ))
variable (k : ℕ) (pay : Pay U α)
def valOn (f : First U) (ω : Draw G) (A : Prog (Move G) Move.Reply α) (z : World G × U.σ) : ℝ≥0∞ :=
  Hop.val (step ρ ((withFirst ρ f).given k ω)) (fun a z => pay a z.2) A z
def atPass (f : First U) (x : Move G) (g : x.Reply → Prog (Move G) Move.Reply α) (w : World G) (s : U.σ) : ℝ≥0∞ :=
  ∑' ω, drawLaw ω * if w.Explains ρ k ω then
    avg (step ρ ((withFirst ρ f).given k ω) x (w.put k ω, s)) fun r => valOn ρ k pay f ω (g r.1) r.2 else 0
def Posterior : Prop := ∀ (G : Setup) (α : Type) (ρ : Task G → Plan) (U : Above G) (pay : Pay U α) (k : ℕ) (f₁ f₂ : First U),
  G.Ok → Fitting ρ → U.Ok pay → f₁.Local k → f₂.Local k → (∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ) →
  (∀ ω (w : World G) s A, w.Explains ρ k ω → w.Dead k →
    valOn ρ k pay f₁ ω A (w.put k ω, s) ≤ valOn ρ k pay f₂ ω A (w.put k ω, s)) →
  (∀ x g (w : World G) s, AtPass k x w → ¬ w.Dead k → atPass ρ k pay f₁ x g w s ≤ atPass ρ k pay f₂ x g w s) →
  ∀ A s, avg drawLaw (fun ω => worth ρ ((withFirst ρ f₁).given k ω) pay A s) ≤
    avg drawLaw fun ω => worth ρ ((withFirst ρ f₂).given k ω) pay A s
end MoulinMajority.Adaptive
