import Common.Hops.Statement.Growing
/-! # The circuit of a solver, and a classical layer below it

`Common.Hop.Growing` names a circuit for the run of a layer around a quantum adversary. `Circuit` says that a program is the run of that
circuit, so that a bound can be stated at it. A solver against a KEM makes classical calls alone in its game. A layer with no oracle of
its own that translates these calls may then stand below it, and the counts of the circuit do not change.

The folder serves the step from a game on a KEM in two phases to the usual game, which each family states in its folder `StandardKem`.
The second clause needs a solver with no marked call below, so it reaches no game in which the hashes of the KEM are quantum oracles.
The codes of answers are only shown to exist. Calls of oracles are counted. Work and the calls in the game below are not, and the limits in the header of
`Common/Hops/Statement/Reduction` hold here. -/
noncomputable section
namespace Moulin.TwoPhase
open Common
variable {I Q α I' Q' β : Type} {R : Q → Type} {R' : Q' → Type}

/-- D is the run of the circuit `Hop.general` of L around A, on some one-to-one codes of answers. It makes 2 k q calls in superposition in
2 k d layers and n classical calls, and it stops with b before a classical call that would pass n. -/
def Circuit (L : Layer I R α I' R' β) (o' : Q' → Bool) (A : Quantum.Attacker I Q R α) (k q d n : ℕ) (b : β) (D : I' → Prog Q' R' β) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (code : (γ : Type) → γ → V) (side : (z : L.Z) → L.V z → V),
    let C := Hop.general L o' A b n k (Hop.codes (fun y => code (R' y)) side)
    D = (fun i => aside L.ν (C.shadow i)) ∧ Hop.Algorithm L.ν o' code side (2 * k * q) (2 * k * d) n D C
/-- The solver F acts as the run of its circuit. If F marks no call below, the same holds, with the same counts, for the run of a
layer L' around F, where L' has no private oracle. -/
def Below : Prop := ∀ (I Q α I' Q' β T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' β) o o' F (data : L.σ → T) fits ans kinds k own c,
  Hop.Growing L o o' F data fits ans kinds k own c → ∀ (A : Quantum.Attacker I Q R α) q d h N, A.Caps o 1 q d h → Sends o A.shadow N →
    (∀ b, ∃ D, Circuit L o' A k q d (own N + k * h) b D ∧ ∀ i, Quantum.SameOnTables o' (F A.shadow i) (D i)) ∧
    ∀ (I'' Q'' γ : Type) (R'' : Q'' → Type) (L' : Layer I' R' β I'' R'' γ), (o' = fun _ => false) → IsEmpty L'.Z →
      ∀ b, ∃ D, Circuit (L.comp L') (fun _ => false) A k q d (own N + k * h) b D ∧ ∀ i, Quantum.Same (L'.run (F A.shadow) i) (D i)
end Moulin.TwoPhase
