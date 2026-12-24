import Gyre.Prf.Records.Statement.Links
import Gyre.Prf.Records.Statement.Code
import Gyre.Records.Quantum.Statement.Prices
/-! # The typed party with many records against quantum queries, at one named PRF

The bound of `Statement/Links` holds for free keyed families. Here each family is SHA3-512 in counter form under a uniform key of 64 bytes
(`Gyre.Prf.Words.counter`), on a written code of points, with values read word by word. Each term for a family is then the signed advantage of a
named circuit in the game of `Common.prf`, and a share for reading field elements from words. There are `NG + 2` such terms, whatever the numbers of
attempts, parties and links. `Bytes/Statement` does the same for the party on bytes.

Premises.
* The keyed hash is a PRF against queries in superposition. It is a device of the proof, which no party runs, and it stands beside the other
  assumptions, also with wide masks.
* `Fair` caps the parties at `2^20`, the rows at `2^24` and committees at the seats of the service, and asks for a one-to-one code of signed texts.
  The cap `p.T` on committees is below `2^25`, the number of words in a block. Identity keys, link keys and ciphertexts have codes of which none is
  the start of another.
* The model is that of `Gyre.Records.Statement.Typed`. No honest newcomer is handed a share by a committee beyond its bound, no link key is named
  before it is shown (the real service refuses this too), a corrupt member at place `k` of a record needs `k` corrupt parties below it, and one form
  of masks serves all keys. The game is the wider one of `Gyre.Records.Statement.TypedGivers`, which is also won when a newcomer reads vectors of
  honest givers that disagree. The ordinary game is below it (`Wider`). At `NG = 0` the terms of the key vanish, and the bound still covers this
  event. No claim says that the share a newcomer takes fits the key.
* The mean over `ρ` is a premise on ExpandA. With `full = true` the signer shows `t`. With `t₁` alone each forger asks for `r` more signatures, runs
  a solver `R` of uncounted time, and pays `lowLoss` for each key generation. This loss is at least 1 up to `r = 2^37`, and its share of atypical
  keys is a premise on `H` and ExpandA.

Limits.
* The PRF changes no game: the forgery is the ordinary one, cSHAKE256 is a random oracle, corruption is static, seeds are drawn, and the identity
  signatures and the KEM are free. The signer of ML-DSA-65 runs on ideal draws with at most `L` passes, for any `L` from 6 on; FIPS 204 allows 814
  or more.
* The caps are wider than the range in which the bound says something. The term for hash chains follows the caps on committees, and against `2^96`
  queries in `2^96` layers it is void at 155 members with bound 77 (`Gyre.Records.Typed.Lifted.Large`). The hiding term is void from `d q = 2^254` on, and the bound once the number of links times `d q` nears `2^256` or, by a search among challenges, `2 NG d q` nears `2^225` (estimates).
* No claim counts time. All solvers and distinguishers first draw all identity keys, link keys and links. Those around the parties then answer a
  query by one value of the family, with no scan. Those around the online forgers also draw the coins of all processes, about `2^91` field elements
  at `Corner`, and read their state in superposition. By scans this costs about `2^189` bit operations (estimated in
  `Gyre.Records.Quantum.Statement.Stays`), near the `2^192` of ML-DSA-65's own level. So the terms of ML-DSA-65 and MLWE say something only with a
  memory that can be read in superposition. Draws and state grow with rows, members, processes and link keys, which no premise ties to the moves.
* A solver evaluates the family as often as a distinguisher calls it, which its counts omit. It needs only the words that it reads: one hash for a
  key or a digest, 16 for a challenge, and one for each element of a stream, a pad or a gift. `Total` says what this costs the terms of the KEM.
* A distinguisher's call gives a block of `2^25` words. `Gyre.Prf.Words.ByPlace` carries its advantage to the keyed hash itself at `2^25` times the
  calls, and with `Gyre.Prf.Words.Singles` a slot of `k` calls becomes `2^26 k` single queries in as many layers. This gives over `2^125` calls at
  `Corner`, and over `2^137` in the range of `Share`. A call hashes a point of unbounded length. At time `T = 2^189` a search for the key gains
  about `T^2 / 2^512 = 2^-134` a term, and a collision in the capacity about `T^3 / 2^1024 = 2^-457` (generic attacks, no proof of security). -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup lowLoss)
open Gyre.Keyed (Digest)
open Gyre.Keyed.Typed.Lifted (played)
open Gyre.Party.Bridge (suiteOf)
open Gyre.Prf.Words (Writes write Apart Asker reader advantage counter share)
open Gyre.Band.Records.Lifted (bandLayer)
open scoped BigOperators

/-- The written codes of the points are one to one, if keys and ciphertexts have such codes. -/
def Coded : Prop := ∀ (p : Setup) (π : Primitives) [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK],
  Apart π.kem.EK → Apart π.kem.CT → Apart π.sig.PK →
  Function.Injective (write (α := Typed.In p π)) ∧ Function.Injective (write (α := Both p π ⊕ Column p))
/-- The share is negligible among `2^20` parties, against `2^64` moves, `2^96` queries and `2^96` classical calls. -/
def Share : Prop := ∀ (p : Setup) (a q h : ℕ), p.N ≤ 2 ^ 20 → a ≤ 2 ^ 64 → q ≤ 2 ^ 96 → h ≤ 2 ^ 96 →
  share 1 q (outerCalls p a h) ≤ 1 / 2 ^ 340 ∧ share 5 q (innerCalls p a h) ≤ 1 / 2 ^ 340

section
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK]
  (enc : Typed.Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat) (w : Bool) (A : Rival p π) (NG N a q d h : ℕ)
/-- The distinguisher around the parties on the real or the ideal service. -/
def served (ideal : Prop) : Asker Bytes :=
  reader A (parties enc mat H E w NG N) (serviceCode p π ideal) (outerCalls p a h) (write (α := Typed.In p π)) typed
/-- The distinguisher around the forger of key generation number `g`. -/
def keying (g : ℕ) : Asker Bytes := match w with
  | false => reader A (onlineLayer enc mat H E g N) (onlineCode H E) (innerCalls p a h) (write (α := Both p π ⊕ Column p)) wide
  | true => reader A (bandLayer enc mat H E g N) (bandCode H E) (innerCalls p a h) (write (α := Both p π ⊕ Column p)) wide
/-- The advantages under the root, with their shares. -/
def keyGains : ℝ := ∑ g ∈ range NG, (advantage counter (keying enc mat H E w A N a h g) + share 5 q (innerCalls p a h))
/-- The distinguishers keep the adversary's queries and layers, with 1 or 5 calls for a query, and their classical calls are counted. -/
def Telling : Prop := (∀ ideal, (served enc mat H E w A NG N a h ideal).Caps (ownCalls _ _) 1 q d (outerCalls p a h)) ∧
  ∀ g, (keying enc mat H E w A N a h g).Caps (ownCalls _ _) 5 q d (innerCalls p a h)
end

/-- Against `q` queries in `d` layers, `h` classical calls of the oracle and `a` moves, for either form of masks, with `t` shown or `t₁` alone.
No solver holds an oracle. -/
def OnTypes : Prop := ∀ (w full : Bool) (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] [Writes π.kem.EK] [Writes π.kem.CT]
  [Writes π.sig.PK] enc mat H E (A : Rival p π) (NG N L a q d h r : ℕ) pre R, Apart π.kem.EK → Apart π.kem.CT → Apart π.sig.PK →
  Typed.Lifted.Fair p π enc → p.T < 2 ^ 25 → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let cl := Quantum.keyed (parties (p := p) (π := π) enc mat H E w NG N) (forParties p π)
  let term ideal := advantage counter (served enc mat H E w A NG N a h ideal)
  chance p.C False (Typed.Givers.client enc mat (suiteOf w) H E NG N A.shadow) ≤
    serviceTerms A cl + (term False - term True) + 2 * share 1 q (outerCalls p a h) +
    rooted p π a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (Typed.Lifted.chains p π q d h a)
      (keyTerms enc mat H E w A (forForgers p π) NG N L full pre R r + keyGains enc mat H E w A NG N a q h) ∧
  Telling enc mat H E w A NG N a q d h ∧ Outside A cl q d a ∧ Inside enc mat H E w A (forForgers p π) N L full pre R r q d
/-- The whole bound at the sizes of `Corner`. Let each solver have advantage at most `s` on an identity key, `c` on the KEM, `e` on ML-DSA-65, `m`
on MLWE (0 serves for wide masks) and `t` on the PRF, and let `μ` bound the term on ExpandA and `l` the loss for `t₁` alone. Then `s` comes once for
each party, `c` and the chance of a failure once for each of `50 * 2^30` links, `e` comes `2 NG` times, `m` comes `2 NG N` times and `t` comes
`2 NG + 2` times. `Corner` caps neither `NG` nor `N`, and the factor `2 NG N` costs 85 bits at `2^20` keys and `2^64` attempts. No figure here puts
a number on `m` (see `Gyre.Records.Typed.Lifted.Total`). A solver for the key evaluates the family about `2^100` times, where a search among challenges puts `2 e` near `2^-24`. A solver for the KEM evaluates the family about `3 * 2^96` times. A search over coins of
256 bits in time `T` gains about `T^2 / 2^256`, so the links give about `2^-25` if each value costs one hash. They give about `2^-15` if the
adversary spends `2^96` permutations on streams, where it gets 45 elements from each and the solver one, and nothing is left if the solver computes
whole blocks (estimates, outside Lean). -/
def Total : Prop := ∀ (w full : Bool) (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] [Writes π.kem.EK] [Writes π.kem.CT]
  [Writes π.sig.PK] enc mat H E (A : Rival p π) (NG N L a q d h r : ℕ) pre R (s c e m t μ l : ℝ), Apart π.kem.EK → Apart π.kem.CT → Apart π.sig.PK →
  Corner p π q d h a → Function.Injective enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let cl := Quantum.keyed (parties (p := p) (π := π) enc mat H E w NG N) (forParties p π); let F := forForgers p π
  0 ≤ s → 0 ≤ c → 0 ≤ e → 0 ≤ m → 0 ≤ μ → 0 ≤ l → (∀ i, π.sig.euf Env.closed (played A cl (forgerLayer i) 0) ≤ s) →
  (∀ i j, π.kem.cca Env.closed (played A cl (distinguisherLayer i j) 0) ≤ c) → (∀ g, signTerm enc mat H E w A F N L full pre R r g ≤ e) →
  (∀ g τ, mlweTerm enc mat H E w A F N L g τ ≤ m) → (∀ ideal, |advantage counter (served enc mat H E w A NG N a h ideal)| ≤ t) →
  (∀ g, advantage counter (keying enc mat H E w A N a h g) ≤ t) → expandTerm E w N ≤ μ → (if full then 0 else lowLoss H E L pre r) ≤ l →
  chance p.C False (Typed.Givers.client enc mat (suiteOf w) H E NG N A.shadow) ≤ 2 ^ 10 * s + 50 * 2 ^ 30 * (c + π.failure) +
    2 * NG * (e + N * m + μ + N / 2 ^ 299 + l) + (2 * NG + 2) * (t + 1 / 2 ^ 340) + 1 / 2 ^ 60
/-- On either service, the ordinary game is won no more often than the wider one, so each bound holds for it. -/
def Wider : Prop := ∀ w, Typed.Givers.Wider (suiteOf w)
def Claim : Prop := Serves ∧ OnFamilies ∧ Coded ∧ Share ∧ OnTypes ∧ Total ∧ Wider
end Gyre.Prf.Records
