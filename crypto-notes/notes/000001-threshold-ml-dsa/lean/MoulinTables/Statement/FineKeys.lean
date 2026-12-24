import MoulinTables.Statement.Two.Fine
import MoulinTables.Statement.Keys

/-! # Frazil, many keys: the calls of the key-only forger, counted by signing moves

A signing move costs the forger for one key at most 544 calls of the hash, whether it names this key or another one, which the forger runs itself. No other move costs a call. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly

/-- Commit, List and the later steps. -/
def Setup.signs : (s : Setup) → s.Call → Bool | .three .. => Call.signs | .two .. => Two.Call.signs
/-- **For many keys,** where `n` counts the signing moves under all keys. -/
def FineKeyed : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (A : Keyed s) (h n : ℕ), Law.Calls Sum.isLeft A h →
  Law.Calls (Sum.elim (fun _ => false) fun x => (s x.1).signs x.2) A n → ∀ g, Asks ((s g).forger (atKey s g A)) (h + 544 * n)

end MoulinTables
