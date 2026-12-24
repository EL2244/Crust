import Sylvanite.Spec.Sponge.Model
import Sylvanite.Spec.Sponge.Emul
import Sylvanite.Spec.Final.QuantumSim
/-!
The quantum random-permutation model for the sponge: the adversary queries a uniform permutation and its inverse in
superposition, and classical hash queries are answered by the sponge.
-/
namespace Sylvanite.Sponge
open Final Quantum
variable {M R C : Type} (S : Sponge M R C) [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
  [DecidableEq R] [DecidableEq C] [DecidableEq M]

/-- Answers of the permutation. -/
abbrev PR (R C : Type) : PermQ (R × C) → Type := fun _ => R × C

noncomputable instance : DecidableEq (PermQ (R × C)) := Classical.decEq _

/-- The quantum random-permutation model. The adversary holds the register `W` and queries a uniform
permutation and its inverse in superposition. Classical hash queries are answered by the sponge. -/
noncomputable def qrpm (W : Reg (PermQ (R × C))) : Model M fun _ => R where
  E := Op (PR R C) W
  RE := OpR
  σ := Ket W.W × Equiv.Perm (R × C)
  init := (PMF.uniformOfFintype _).map (W.init, ·)
  step
    | .inl o, s => ((step Comp.ask (.inl o) s.1).eval (R := PR R C) (PermQ.ans s.2)).map
        fun r => (r.1, r.2, s.2)
    | .inr m, s => PMF.pure (S.hash s.2 m, s)
  cost | .act _ => 0 | .query _ => 1

end Sylvanite.Sponge
