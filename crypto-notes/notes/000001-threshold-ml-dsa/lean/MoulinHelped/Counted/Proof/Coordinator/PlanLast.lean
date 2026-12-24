import MoulinHelped.Counted.Proof.Coordinator.Plan
import MoulinHelped.Counted.Proof.Programs.GameRel
open Cost MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (X)
open MoulinHelped.OnBytes (Play Question Aim End tested)
variable {G : Setup} (z : ℕ → Search G) (k : Kit G)

def LastCert (K : ℕ → ℕ → _root_.Cost.Rep (Approvals.Hosts G)) (last : ℕ → LayerOutput G (End G) → State G → X Bool) (c : ℕ) (a b : Price) : Prop :=
  ∀ level, Made c fun g => ∀ E β π [Lends E G k β π] δ φ (z : ℕ → Search G) b₀ ψ [Searches E z b₀ ψ] N N' j o (s : State G) wo ws, j + N + N' < 2 ^ 299 →
    b₀ + 2 ^ 30 ≤ β → told K b₀ β N N' o wo → state β j s ws →
    _root_.Cost.Ex E δ (oraPort β φ.ora) (pair wo ws) (last level o s) (sized 2) g (a.at π φ + 2 ^ 9 * ψ + (j + N + N') * b.at π φ)
end MoulinHelped.Counted.Cheaters
