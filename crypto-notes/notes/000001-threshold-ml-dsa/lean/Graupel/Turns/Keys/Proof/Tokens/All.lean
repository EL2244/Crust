import Graupel.Turns.Keys.Proof.Box
import Graupel.Turns.Keys.Proof.Clear
import Graupel.Turns.Keys.Proof.Tokens.Agrees
import Graupel.Turns.Keys.Proof.Tokens.Avoids
import Graupel.Turns.Keys.Proof.Tokens.BarredMasks
import Graupel.Turns.Keys.Proof.Tokens.BarredNamed
import Graupel.Turns.Keys.Proof.Tokens.BarredNever
import Graupel.Turns.Keys.Proof.Tokens.BarredOpeners
import Graupel.Turns.Keys.Proof.Tokens.BarredRandom
import Graupel.Turns.Keys.Proof.Tokens.Carried
import Graupel.Turns.Keys.Proof.Tokens.Ending
import Graupel.Turns.Keys.Proof.Tokens.Five
import Graupel.Turns.Keys.Proof.Tokens.Fresh
import Graupel.Turns.Keys.Proof.Tokens.Hidden
import Graupel.Turns.Keys.Proof.Tokens.Known
import Graupel.Turns.Keys.Proof.Tokens.Label
import Graupel.Turns.Keys.Proof.Tokens.Lock
import Graupel.Turns.Keys.Proof.Tokens.Masked
import Graupel.Turns.Keys.Proof.Tokens.Mirror
import Graupel.Turns.Keys.Proof.Tokens.Mus
import Graupel.Turns.Keys.Proof.Tokens.Outer
import Graupel.Turns.Keys.Proof.Tokens.PrfCosts
import Graupel.Turns.Keys.Proof.Tokens.Raised
import Graupel.Turns.Keys.Proof.Tokens.Relayed
import Graupel.Turns.Keys.Proof.Tokens.Rows
import Graupel.Turns.Keys.Proof.Tokens.Split
import Graupel.Turns.Keys.Proof.Tokens.Waits
/-! # After key generation, Graupel with tokens: all hops -/
namespace Graupel.Turns.Keys.WithTokens
theorem hops : Hops := ⟨split, outer_le, mus, mirrors, waits_holds, agrees_holds, fresh_holds, avoids, relays, ranged, hop5, known,
  masked, carries, rows, hop12, hop7, hop8, hop9, raised, hidden, ending⟩
theorem approvals : Approvals := Barred.approvals_of Box.near Barred.random Barred.by_name Barred.masks Barred.openers Barred.never
  Barred.unread
end Graupel.Turns.Keys.WithTokens
