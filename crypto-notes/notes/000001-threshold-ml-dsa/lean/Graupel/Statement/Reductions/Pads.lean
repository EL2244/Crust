import Graupel.Statement.Reductions.Messages
/-! # Graupel's reductions: pads and handles

The file gives the pads between honest signers, as the game on single attempts adds them, and the numbering of honest
commitments. -/
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Engine Top Caps Output Name raised)
variable {Q : Type} {R : Q → Type} {E : Engine} {C : Caps}

/-- The sign of the pad that party `j` shares with party `k`: plus if `j < k`, and minus otherwise. The proofs use it,
and the layer imitate under adaptive corruption runs it. -/
def signed {V : Type} [Neg V] (j k : Party) (x : V) : V := if j < k then x else -x
/-- The sum of the signed pads of party `j` with each other party of `P`, read at the name and the pair. It is 0 if `j` is
not in `P`. The proofs use it, and the layer imitate under adaptive corruption runs it. -/
def among {V M : Type} [AddCommGroup V] (read : M × Party × Party → Prog Q R V) (name : M) (P : Finset Party) (j : Party) :
    Prog Q R V :=
  (fun v => ∑ k, signed j k (v k)) <$> each 128 fun k => if j ∈ P ∧ k ∈ P.erase j then read (name, min j k, max j k) else pure 0

/-- The handle of kind `k` with the number `r`, if `r` is below the cap on blocks. -/
def handle (k : Option (Fin 7)) (r : ℕ) : Option (Commit.Handle (seals C E)) := if h : r < C.blocks then some (k, ⟨r, h⟩) else none

end Graupel.Proof.Up
