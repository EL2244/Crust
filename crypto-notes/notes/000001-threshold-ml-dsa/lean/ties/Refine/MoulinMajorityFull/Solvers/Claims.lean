import Refine.MoulinMajorityFull.KeyOnly.Stock.Statement
import Refine.MoulinMajorityFull.Proof.HeldClaims
/-! # The claims at circuits, on the translated Signer

The premises on words and on the outside class are those of Main.Signer, and Main.Held says what the class heldExt is. -/
namespace Refine.MoulinMajorityFull
open MoulinMajority moulin_majority_full.ring
/-- The bounds at circuits and over the light simulator, and those over key-only forgery and EUF-CMA, for the four verdicts. The last
part is the bound over key-only forgery and EUF-CMA for a forgery on bytes that the standard's verifier accepts. -/
def CircuitClaims (E : Tables → Rust.Ext) (N : ℕ) : Prop := let P (G : Setup) := signerProgram (G := G) E
  (ForEachVerdict fun win => BoundAtCircuits win N P) ∧ (ForEachVerdict fun win => BoundOverLight win N P) ∧
  (ForEachVerdict fun win => KeyOnlyOnCode win N P) ∧ (ForEachVerdict fun win => KeyOnlyAtCircuits win N P) ∧ StockFromStock N P
/-- With 64-bit words they hold at each outside class with the game's tables and lawful reductions mod P, and at heldExt. -/
def OnSigner : Prop := System.Platform.numBits = 64 →
  (∀ E, (∀ g, (E g).toTables = g) → (∀ g, HeldLaws (E g)) → ∀ N, CircuitClaims E N) ∧ ∀ (C : ∀ g, Calls g) N, CircuitClaims (heldExt C) N
end Refine.MoulinMajorityFull
