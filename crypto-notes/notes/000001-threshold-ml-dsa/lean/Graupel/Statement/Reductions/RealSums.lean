import Graupel.Statement.Reductions.PhaseShares
import Graupel.Statement.Reductions.Sums
/-! # Graupel's reductions: the sums on the parties' shares

The file gives the values of the lock for an attempt, which the layer `toSign` reads on offsets that do not depend on
the key, and the code `real` that forms the sums from the honest signers' shares of the opening key, which only the
games of the proof run. -/
open Common
namespace Graupel.Proof.Two.Up
export Graupel (ZQ Party encodeString EqModOne)
export Graupel.Proof.Up (Table Keys Code Draws Moment Tries Told Closed total multipliers masking hashing streams steer spread fine halves modulus below Below)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up
open Classical Finset Function Common
open Graupel.Proof.Sign (Public Top raised)
open Graupel.Proof.Two.Sign (Engine)
variable {Q Y : Type} {R : Q → Type} {E : Engine} (S : Setup E) (T : Table E)

/-- What an attempt keeps once a challenge is picked. -/
abbrev Kept (Y : Type) := Proof.Up.Kept Y
/-- The signers' shares of the lock for the matrices `a` and the reported value `l'`, on the ciphertexts of the least honest
signer. It runs the evaluator on the block's streams for the encryptions of v and of 1 - b. -/
def Kept.lock (h : Kept Y) (sh : Party → S.Share) (a : Fin 5 → LockMatrix) (l' : Fin P4) :=
  S.ofLock h.x.set sh a (S.switched (S.lead h.x.set) T (S.ctD (h.ctL S T) l') (S.ctB (S.lead h.x.set) T (S.eval T h.α) h.x.k (rangeOf l')))
variable (sh : Party → S.Share) (up : (z : Sign.Top) → Prog Q R (z.Ans E)) (draw : (c : Draws) → Prog Q R c.Ans)
/-- The sums on the shares `sh`: A y₁ + y₂ for the summed noisy nonce y, the noisy v, the noisy lock with the encodings of
all honest unlock strings, and the noisy z under all honest masks. The piece of a coin is uniform. Used in the proof
alone. -/
def real : Code R E (Vec 5 Fq) where
  up := up
  piece _ := sample (unif Dig)
  shown x α := (fun y => (Common.image T.A (halves y), modq (halves y).1)) <$>
    total S draw x .nonce (S.ofX x.set sh (S.eval T α) x.k)
  told h := (fun y => y 0) <$> total S draw h.x .value (S.ofL h.x.set sh (h.ctL S T))
  closed h l' := do
    let a ← multipliers up h.x.τ h.name l'
    let sd ← each _ fun i => draw (h.x.who (S.hon h.x.set i), h.x.τ.2, .sd)
    let f ← total S draw h.x .lock (Kept.lock S T h sh a l')
    let z ← total S draw h.x .response (S.ofZ h.x.set sh (S.ctZ T h.c))
    let s ← each _ fun i => masking up h.x.τ (S.hon h.x.set i) (sd i)
    pure (fun π => spread (f ·) π + ∑ i, encodeString h.x.set (S.hon h.x.set i) (sd i) π, raised h.y + fine z + ∑ i, s i)
/-- What a caller gets at the start: the published values and a value for each party, which is its share if it is corrupt.
The layer `toHeldWith` gives 0 for the others. -/
abbrev Given := Public E × (Party → S.Share)
end Graupel.Proof.Two.Up
