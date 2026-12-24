import MoulinUnaided.Carries.Statement.RefusedActive
import MoulinUnaided.Refused.Solvers.Statement
/-! # `MoulinUnaided.Refused.Solvers.Statement`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
noncomputable section
section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Moulin _root_.Quantum
open Moulin.Engine (Crs Trapdoor World Tossed Mid)
open IdealSigner (Oracle)
variable (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)
variable {Q Z C R} (𝒜 : Forger Q Z C R)
namespace Refused
/-- **Each solver in the engine's terms is a quantum program with the adversary's counts.** The claim counts calls alone. The solvers' own work is that of the written
layers, on which `Joined` and `Engine` remark. -/
def SolversC : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) q d h M, Counts 𝒜 q d h M → let K := Refused.drawn Q Z C R
  (∀ r, Runs 𝒜 (K.forTrapdoorC (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solvingC (rules n) i back Engine.forCkC) q d h M ∧
    (∀ j, Runs 𝒜 (K.solvingC (rules n) i back (Engine.forRkC j)) q d h M) ∧ Runs 𝒜 (K.solvingC (rules n) i back Engine.forUkC) q d h M ∧
    Runs 𝒜 (K.solvingC (rules n) i back Engine.forSkC) q d h M
end Refused
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Early Late Stream Hashed PairKey keyFor seat closedC AtCaps isWhole isSmall)
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Read naming compileParts)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}
variable (κ : Capsule K₀) (σ : Slots)
variable {Q T L n κ σ}
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
variable (A : PlayerC Q T L n κ σ X (Forgery τ))
namespace Refused
/-- **Calls of the solvers for the KEM, the PRF and the hash.** They run the real game, in which a step calls the oracles 39 times, the last
test 5 times, and a step or a message in the engine reads 1,280 streams, at most. A solver against the KEM asks for `d` decapsulations. -/
def SolversC : Prop := AlwaysC fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ d =>
  Crossed.Counted party F₀ Ψ.prf (flat T) (gameC ((boardC Q T L n).bearing.unanswered 4) A) (.random Oracle.law) (k + 39 * s + 5) (1280 * (s + m)) d ∧
  (toHashC party F₀ A).Calls (fun _ => true) (k + 39 * s + 5)
end Refused
end MoulinUnaided.Active
end
