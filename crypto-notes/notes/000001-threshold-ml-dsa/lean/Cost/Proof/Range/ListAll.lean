import Cost.Proof.Range.ListTop
import Cost.Proof.Range.ListLate
import Cost.Proof.Range.ListForger
import Cost.Proof.Range.TurnTop
import Cost.Proof.Range.FullMoves
import Cost.Proof.Range.NameClaims
import Cost.Proof.Range.NameQuery
/-! # The parts joined -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
theorem unforgeable : Unforgeable := unforgeable_of (fun P _ => lateCode P (turnCode P (routeCode _) (fullCode _)) (nameCode P)) (fun _ _ => lateLaw)
  (fun P _ => forgerCert P (fullCode _)) fun P _ => queryCode P
end Cost.Range.Lists
