import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.TablesBase
/-! # The levels of ChosenMoves/Proof/TablesBase, for these laws -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} [Data]

def wideLaw (G : Setup) : (z : WideAt G) → PMF (Wide G z) := laws (belowLaw G) Name.law
def primed (G : Setup) (k : ℕ) : Game Unit (Prim.Ans (G := G)) Bool :=
  .on (wideLaw G) (pure ((), ())) (fun x s => (·, s) <$> direct k x) fun b _ => pure b
def learner (G : Setup) : Common.Layer Unit (Prim.Ans (G := G)) Bool Unit (Prim.Ans (G := G)) Bool := { ChosenMoves.learner G with first := fun _ => pure ((), known G) }

def DrawsHidden : Prop := ∀ (G : Setup) (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ), v.Bounds Prim.marked B → Law.Calls Prim.draws (B ()) m →
  ∀ k < 3, Near ((primed G k).chance B) ((primed G (k + 1)).chance B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513)
def KeysHidden : Prop := ∀ (G : Setup) (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ), v.Bounds Prim.marked' B → Law.Calls Prim.evals (B ()) m →
  Near ((primed G 6).chance B) ((primed G 7).chance B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513)
def Echoes : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) (n : ℕ), Law.Calls (· matches .wish _ (.old _ (.check ..))) (B ()) n →
  Law.Calls Svc.bad (B ()) 0 → (primed G 7).chance ((learner G).run ((thin G).run B)) ≤ (tables G).chance B + n / 2 ^ 256
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
