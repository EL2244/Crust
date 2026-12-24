import Sylvanite.Spec.Forms.PasswordsCode
import Sylvanite.Spec.Math.Passwords.Yard.Defs
import Sylvanite.Spec.Math.Passwords.WebDefs
import Sylvanite.Spec.Code.Pw.YardCode
/-!
The bound `slipErr` of binding, for an adversary that also plays the service.

The claims that use it. Guessing and forging on the web server's machine (Spec/Passwords/Yard.lean):
code/pw/src/porter.rs runs every call, with faults of the ledger, the store, the generator and Argon2id, and its actions
are shown. This is a search for one password, not a game of indistinguishability. The bounds are those of the raid at
the adversary `thief`, which plays the calls without the hidden password, and the bound of binding. Every call at the
web server, renewal and answer of any user counts in `own`, and each call with another password costs 2^39 hash queries;
the verifiable term is not capped here; Spec/Code/Pw/YardKept.lean caps it behind honest failure counts. Naming the
password after a forgery does not win `guessing`. The bounds `guessing` and `forging` of `Yard.Raided` together cover it
if the count of guesses, which can fall, stays within `g` in the whole run. A check with the hidden password on a
retired record exposes the current key, so the claims lapse if the adversary ever holds that key. A move keeps the
handle and is the raid's `rekey`; after a right guess it counts as setting the hidden password. Whether the store still
holds the record at the second lookup is the adversary's choice, and `Retired` is read as a denial. Not covered here:
offline search, secrecy of data keys, wrong verdicts, a second tenant, the store's comparison, theft of a waiting
renewal, quota or time in place of `g`, faults inside Blind and Finalize.
-/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000
/-- The bound of binding, for an adversary that also plays the service. -/
noncomputable def slipErr (δ : ℕ → ℕ → ℝ≥0∞) (a c : ℕ) (b : Budget) : ℝ≥0∞ :=
  δ 0 (Harden.rogueWork a c (b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls)))

end Sylvanite.Headline
