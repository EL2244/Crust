import Sylvanite.Spec.Lemmas.Math.Quantum.Window
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
/-! Lemmas on `Mean`: a bound from a pointwise bound by another function plus a constant, and from a constant bound. -/
open ENNReal Filter Topology
namespace Sylvanite
open Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β : Type}

namespace Mean
variable {f f' : (∀ q, R q) → ℝ≥0∞} {v v' ε : ℝ≥0∞}

theorem le_add (h : Mean f v) (h' : Mean f' v') (le : ∀ H, f H ≤ f' H + ε) : v ≤ v' + ε :=
  le_of_tendsto_of_tendsto' h (h'.add_const ε) fun _ => ex_le_add _ fun H _ => le H

theorem le_const (h : Mean f v) (le : ∀ H, f H ≤ ε) : v ≤ ε :=
  le_of_tendsto' h fun _ => ex_le_of_le _ fun H _ => le H

end Mean

end Sylvanite
