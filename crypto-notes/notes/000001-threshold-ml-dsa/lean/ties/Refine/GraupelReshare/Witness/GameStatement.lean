import Refine.GraupelReshare.Statement.Game
import Refine.GraupelReshare.Statement.Hash
import Graupel.Statement.Resharing.FromCca
/-! # The game on the crates' calls has a deployment, its machines move a key, and it can be won -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function

/-- The hash and the PRF are the standard ones, the dealt key's two names agree, and on a table of the standard oracles
the hashes of signing are the crate's own. -/
def Deployment.Standard (D : Deployment) : Prop :=
  Refine.Graupel.Hash.StandardHash D.F.base.hash ∧ Hash.StandardPrf D.F.prf ∧
  (∃ τ, Hash.StandardHash τ (fun x => D.F.hash (.inr x)) ∧ (∀ t, dig (D.load t).hash = τ t.toPublished) ∧
    ∀ pub T N, T < 256 → N < 256 → D.F.hash (.inl (.sharing pub T N)) = D.F.hash (.inr (.group pub T N (τ pub)))) ∧
  ∀ W, Refine.Graupel.Oracles Refine.Graupel.Hash.own D.σ W.signing → (D.X W).toExt = Refine.Graupel.Hash.own
/-- A deployment with two committees of 2 of 3 meets the premises of Unforgeable at a small error, with one corrupt
machine in each committee. ML-KEM is a stand-in that never fails, has the least spread and hides nothing, each table has the
hash 0, and the circuit is written in Lean and returns the ciphertexts of the model's witness. -/
def Deploys : Prop := ∃ D : Deployment, D.L.last = 1 ∧ (∀ r, D.L.t r = 2 ∧ D.L.n r = 3) ∧ D.Standard ∧
  (∃ (C B A : Type) (J : graupel.assembled.Circuit C B A), HEq D.I (graupel.assembled.Assembled.Insts.GraupelEngineEngine J)) ∧
  D.E.Correct (2 ^ (-130.91 : ℝ)) ∧ (∀ T, ∃ α, D.E.passes (D.E.eval T α)) ∧ Fits {s : Seat D.L | s.2 = 2} ∧
  ∃ ρ : Rates D.M.kem, ρ.δ = 0 ∧ ρ.δ' = 0 ∧ ρ.γ = 1 / 2 ^ 256
/-- The replies and notes of the machine at seat s on these steps in turn. -/
def Deployment.outputs (D : Deployment) (W : Tables) (s : Seat D.L) (seed : Seed) :
    List (ℕ × (Command D.τ ⊕ Deployment.Sent)) → D.Machine → List (Option Bytes × List (Note D.τ))
  | [], _ => []
  | x :: l, m => let y := D.step W s x.1 x.2 seed m; y.1 :: D.outputs W s seed l y.2
/-- From first states of the model, an old signer's machine replies in rounds 1 to 3 of a move. A new party's machine
takes an offer, replies in its six rounds, notes the key in the last, and then replies to a task of signing. The messages
are made to pass the tests, not by other machines. -/
def Moves : Prop := ∃ (D : Deployment) (W : Tables) (ek : Seat D.L → Capsule) (table : Table) (y : Party → RQ)
    (ring : Seat D.L → Reshare.Ring D.M.kem) (a b : Seat D.L) (c : Command D.τ) (seed : Seed), D.Standard ∧
  let first (s : Seat D.L) := D.machine (cores (kem := D.M.kem) D.F ek table y s, ring s, ek)
  (∃ x₂ x₃ m₁ m₂ m₃, D.outputs W a seed [(0, .inl c), (0, .inr (.bytes x₂)), (0, .inr (.bytes x₃))] (first a) =
    [(some m₁, []), (some m₂, []), (some m₃, [])]) ∧
  ∃ h x₂ x₄ x₅ x₆ x₇ t m₁ m₂ m₄ m₅ m₆ m₇ m, D.outputs W b seed [(0, .inr (.offer h)), (0, .inl c), (0, .inr (.bytes x₂)),
      (0, .inr (.bytes x₄)), (0, .inr (.bytes x₅)), (0, .inr (.bytes x₆)), (0, .inr (.bytes x₇)),
      (1, .inl (.other (.inl (.inl t))))] (first b) =
    [(none, []), (some m₁, []), (some m₂, []), (some m₄, []), (some m₅, []), (some m₆, []), (some m₇, [.key table.pk]), (some m, [])]
/-- The game can be won: with no machine corrupt, one adversary with four oracle calls and unbounded time forges for
certain at every table. -/
def Winnable : Prop := ∀ (D : Deployment) (moment : Moment), ∃ A : D.Attacker,
  (∀ v, (A v).Calls (fun _ => true) 4) ∧ ∀ W, D.forgeAt moment ∅ A W = 1
end Refine.GraupelReshare
