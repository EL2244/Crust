import Refine.OgiveGame.Statement.Pairs
import Refine.OgiveGame.Statement.Programs
import Refine.OgiveGame.Statement.Three
/-! # The games of Ogive, played with the text of the keeper's steps

The honest parties of these games run the Lean text of Refine.Ogive.Statement, which Refine.Ogive.Main ties to the calls of the crate ogive. The adversary
sends them bytes. The claims say that it forges no more often than a reduction does in the games of Ogive, so that the bounds of Theorems 1 and 2 of proofs/ogive.md hold in numbers for
the text, for both wins of the model: no list on the message has a reply from each honest party of its set, or fewer than T parties are corrupt or approved the message.
A reply is that to List or help, so a list counts with or without a release, and also after it is closed.
The code is this text on SHAKE256 and KMACXOF256, which read no table, so no bound speaks of the code itself.

To read: Bytes writes the model's values as bytes and says when functions read a table. Keepers has the requests and the shared part of the reduction, Three and
Pairs have the games and the claims, and Programs joins the samplers, the score and the circuit of a kit. Witness/Statement has runs of one keeper.

The idealizations are the model's, with the additions below.
* **Oracles** are independent random tables on the model's typed points. The adversary calls them as they are, with classical calls, and the text reads them through
  functions that give these values on their byte forms (Reads). Calls has such functions for each table and for a number, so the claims are on typed tables with a hash for each step. No single
  function on bytes is an instance, and no claim leads from one to the tables. The name of the list in a request is not hashed here. The matrix is uniform and apart from its seed.
* **Keys.** The key is ideal: the adversary names the pieces that the corrupt party holds, and key generation, Recover and Check are not played. Names stand for the keys
  of parties and pairs and for seeds, and the values under them are tables that the adversary reads only if the corrupt party holds the key. So the PRF, ML-KEM-1024,
  ML-DSA-87 and guesses of these keys are outside.
* **Pools.** Among three signers pid, the second toss and the kits are ideal, and the making of pools with its check is not played. No claim leads from Kits to them. Two
  pairs run the text of Toss and Keep on fresh bytes.
* **The host** keeps one keeper for each honest party and the cap on attempts, runs each call whole, and restores no state. One party is corrupt from the start. A call of
  list with a reply approves its message for the party, on each list. A keeper is never renewed and keeps at most 2^16 pools, so it serves at most 2^28 attempts, and
  restarts and several processes are not played. The host alone ends the pool of a Commit whose pads run out (rows 15 and 16). The adversary sees each reply and
  that a call was refused, but not the reason or the time. Signatures are read decoded.
  The coordinator is the adversary's, so its text is not played, and no claim says that an honest run signs.
* **The reduction** reads public values alone and parses them by choice. The claims count calls and not time, and no claim bounds the number of signatures for one approval. -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Common
/-- Witness: such functions exist. -/
def Readable : Prop := ∀ f (Y : Setup f), Y.Fit → Nonempty (Calls Y)
/-- Witness: each row of the text is the row of a setup that fits, in each form that it serves. -/
def Fitting : Prop := ∀ ρ ∈ rows, ∀ f, (f = .three ↔ ρ.n ≠ 0) → ∀ Qa, ∃ Y : Setup f, Y.Fit ∧ Y.ρ = ρ ∧ Y.Qa = Qa
/-- Control: both games can be won on some table, for both wins. A player that deals and forges meets it. -/
def CanWin : Prop := (∀ (Y : Three.Setup) (K : Calls Y) G, Y.Fit → ∃ g A, Drawn g ∧ 0 < Three.wins K g G A) ∧
  ∀ slots (Y : Pairs.Setup slots) (K : Calls Y) G, Y.Fit → ∃ g A, Drawn g ∧ 0 < Pairs.wins K g G A
end Refine.Ogive.Play
