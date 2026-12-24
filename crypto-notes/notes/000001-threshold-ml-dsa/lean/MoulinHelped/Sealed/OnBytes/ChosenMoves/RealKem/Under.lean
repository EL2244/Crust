import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Statement
import Common.Hops.Statement.Back
/-! # Key runs with a KEM that all can run: the quantum claims behind a relay

The claims of `RealKem/Statement` for each program that the gains of a quantum adversary bound, behind a layer that adds three private calls
to each call and makes m calls of its own. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open MoulinMajority Classical Common Common.Threshold Finset

/-- Forgeries. -/
def UnforgeableUnder : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n d h m M S A, Sized K → Fits G (4 * (n + d + h) + m) M →
  let v := (Gains.quantum n d h).under (· + 3) m
  v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
  Near (forgery K W A) (M / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W forged M S A)
/-- Keys and shares. -/
def SecretUnder : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n d h m M S pre A, Sized K → Fits G (4 * (n + d + h) + m) M →
  let v := (Gains.quantum n d h).under (· + 3) m
  v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
  Near (exposure K W A) (M / 2 ^ 183 + loss G fun κ => resigned G ((exposing K W).run A) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W (exposed W) M S A)
/-- Keys and shares, from recovery of the key by the finder alone. -/
def SecretByFinderUnder : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n d h m M S A, Sized K → Fits G (4 * (n + d + h) + m) M →
  let v := (Gains.quantum n d h).under (· + 3) m
  v.Bounds Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle A → Paced A M S → let N := moves M + 2; let c := own G M
  Near (exposure K W A) (M / 2 ^ 183 + loss G fun κ => KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((exposing K W).run A))) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W (exposed W) M S A)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
