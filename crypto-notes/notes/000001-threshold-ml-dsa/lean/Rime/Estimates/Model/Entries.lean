import Rime.Model.Protocol
/-! # Suites 7 and 11: the entry of round 1 and the noise of estimates

The parts of key generation that Repair.Model.Protocol takes from here: the digest of a coin, which has 96 bytes, the
entry of round 1, and the blocks of F from which a party draws the noise of its estimates. -/
noncomputable section
namespace Rime.Estimates
open Classical Finset Function Shared.Games Common
variable {G : Setting}

/-- The digest of a coin, 96 bytes. -/
abbrev Coin := B 96
/-- The entry of round 1: a nonce, the digest of the party's coin, and the digest of its deal to each party of higher
number. -/
structure FirstEntry where (nonce : Key) (coin : Coin) (deals : List Dig)

/-- The blocks of F for estimates under the party's own key (at j = i) and under each pair key, at the label that the
input x gives. It reads all keys, also where the row has no estimate. -/
def noise {P : Type} {A : P → Type} (x : P) (label : A x → Dig) (i : Party G) : Prog (Ask G P) (Ask.Reply A) (Party G → Strings) := do
  let lab := label (← call (Ask.h x))
  each G.n fun j => if j = i then call (Ask.own (.dither lab)) else if G.pairs then call (Ask.pair j (.dither lab)) else pure 0

/-- The digest that party j lists for its deal to party k. -/
def FirstEntry.deal (e : FirstEntry) (j k : Party G) : Option Dig := e.deals[(above j).idxOf k]?

end Rime.Estimates
