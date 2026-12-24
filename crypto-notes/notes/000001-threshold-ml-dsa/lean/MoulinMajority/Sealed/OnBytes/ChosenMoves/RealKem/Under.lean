import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.OwnKey.Statement
import Common.Hops.Statement.Back
/-! # Key runs with a KEM that all can run: the quantum claims behind a relay

The claims of `RealKem/Statement` and `RealKem/OwnKey` for each program that the gains of a quantum adversary bound, behind a layer that adds three private calls
to each call and makes m calls of its own. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Common Common.Threshold Finset

/-- Forgeries. -/
def UnforgeableUnder : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) n d h m M S A, Sized K → Fits G (4 * (n + d + h) + m) M →
  let v := (Gains.quantum n d h).under (· + 3) m
  v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
  Near (forgery K W A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W forged M S A)
/-- Keys and shares. -/
def SecretUnder : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) n d h m M S pre A, Sized K → Fits G (4 * (n + d + h) + m) M →
  let v := (Gains.quantum n d h).under (· + 3) m
  v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
  Near (exposure K W A) (loss G fun κ => resigned G ((exposing K W).run A) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W (exposed W) M S A)
/-- Forgeries, where approvals excuse a message under their own public key alone. -/
def UnforgeableHereUnder : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (W : Wire G) n d h m M S A, Sized K → Fits G (4 * (n + d + h) + m) M →
  let v := (Gains.quantum n d h).under (· + 3) m
  v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
  Near (forgeryHere K W A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c M)
    (addedTerm' v G c M + kemTerm K W forgedHere M S A)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
