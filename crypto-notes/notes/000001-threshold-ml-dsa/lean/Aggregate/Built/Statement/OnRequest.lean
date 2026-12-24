import Aggregate.Built.Statement.OnDemand
import Aggregate.Statement.LazyThreshold
import Aggregate.RandomSet.Statement.OnDemand
/-! # The built scheme on demand: salts, counts and the layer below

`OnDemand` holds for each salting, but each tester and forger draws the set-up's value whole. At `shown` that value is the
salt function on over 2^8,355,840 inputs, so there the bound has no content on demand. At `onRequest` it is one salt of 56
bytes, and the salt hash is a random oracle that a registration calls. This is the form for classical adversaries. It cuts samples and memory, and not time: tester, forger and player each read
the extracted witness, so each runs the list decoder (under 2^95 gates) and the free fields of `F₀`. -/
noncomputable section
namespace Aggregate.Built
open Classical Finset Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form
open Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.KeyLists (Addr addr)
open Aggregate.Lazy (Reader lwe mix overStreams streams)
open Common (Bytes)
open Common.Threshold (Model)
open Digest.Family (module)
open Fips204 (real)

/-- **Salts on request.** The bound of `OnDemand`, with streams, samples, salts and signatures counted. Let the adversary read
`t` streams, register `c` lists and submit a list of at most 16,128 keys, the most that registration takes. Each tester asks
for at most `2 (t + 16129)` samples, each forger and player takes at most `t + 16129` streams, each run takes at most `c`
salts beside that of the set-up, and a forger asks for no more signatures than the adversary. -/
def OnRequest : Prop := ∀ F₀ sol b U n t c (B : Reader (form (closedForm F₀ sol) b onRequest) U), SolverOk sol →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let test u r := mix module r (overStreams (Lazy.tester (streams Addr) named B (aim u) (· = u)
    (Outer.Relation (closedForm F₀ sol))))
  (Hashes B.whole n → advantage B.whole.machine ≤ Outer.error n + ∑ u, (∑ r, lwe module (test u r) +
    (mldsa65 real b).euf .closed (Lazy.forger (streams Addr) named B (aim u) (· = u) u) +
    Form.inner (Lazy.player named B (aim u) (· = u)))) ∧
  (B.Reads named t 16129 → ∀ u, (∀ r, (test u r).Calls (fun _ => true) (2 * (t + 16129))) ∧
    (∀ pk k, (Lazy.forging (streams Addr) named B (aim u) (· = u) u pk k).Calls (·.isRight) (t + 16129)) ∧
    ∀ keys s, (Lazy.playing named B (aim u) (· = u) keys s).Calls (·.isRight) (t + 16129)) ∧
  (B.Registers c → B.Salts named c ∧ ∀ u keys s, (Lazy.playing named B (aim u) (· = u) keys s).Calls (·.isLeft) c) ∧
  (∀ m, B.Signs m → ∀ u pk, (Lazy.forger (streams Addr) named B (aim u) (· = u) u pk).Calls (fun _ => true) m) ∧
  Nat.card (form (closedForm F₀ sol) b onRequest).Salt = 256 ^ 56

/-- **The bound of `Joined` on demand.** The players hand over what they extract, and read no more than those of `OnDemand`.
It has content at `onRequest`, where `OnRequest` gives the counts, since the built circuit is one of its instances. -/
def JoinedOnDemand : Prop := ∀ F₀ file P sol b S U n (B : Reader (form (fixed F₀ file P sol) b S) U), SolverOk sol →
  Premises F₀ file P → Hashes B.whole n →
  let L := layers F₀ file P sol b S
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  let Z (u : Fin U) := Lazy.player named B (aim u) (· = u)
  advantage B.whole.machine ≤ Outer.error n + ∑ u, (∑ r, lwe module (mix module r (overStreams
      (Lazy.tester (streams Addr) named B (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))))) +
    (mldsa65 real b).euf .closed (Lazy.forger (streams Addr) named B (aim u) (· = u) u) + L.decided (Z u))

/-- The string of the keys' hashes, on which the check calls the salt hash. -/
def listed (F b) (o : Sub) : Option (Silent.Hashed (form F b onRequest)) := some ⟨.inr (KeyLists.sName (keys o.list)), rfl⟩
/-- **The built scheme as a threshold signature,** with hashed salts. A classical forger in the threshold game gives two
requests with one text, or an adversary `B` of `OnRequest`, whose counts `Silent.OnDemand` gives. Texts have at most 207 bytes
here, so parties sign a hash of the request: under `Silent.prefixed` with the pure form's header, message and context have
at most 141 bytes together. Each member has the weight one. -/
def Threshold : Prop := ∀ F₀ sol b U n encode whole
    (M : Model (Silent.hashing (F := form (closedForm F₀ sol) b onRequest) U (listed _ b) named encode whole)) C A,
  SolverOk sol → (∀ x, (A x).Calls Silent.isHash n) →
  let B := Silent.reduceReading M C A
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  M.adv (.random Silent.uniform) C (M.unanswered (if whole then 4 else 1)) A ≤ Silent.collides M C A + (Outer.error n +
    ∑ u, (∑ r, lwe module (mix module r (overStreams
      (Lazy.tester (streams Addr) named B (aim u) (· = u) (Outer.Relation (closedForm F₀ sol))))) +
    (mldsa65 real b).euf .closed (Lazy.forger (streams Addr) named B (aim u) (· = u) u) +
    Form.inner (Lazy.player named B (aim u) (· = u))))

/-- **The random set.** Digests cover at most 4,032 addresses, with no test on files. -/
def SetOnDemand : Prop := ∀ F₀ sol b U n coin (B : Reader (form (closedForm F₀ sol) b onRequest) U), SolverOk sol →
  Hashes B.whole n → 0 < RandomSet.rate coin → RandomSet.rate coin < 1 →
  let loss := RandomSet.loss (RandomSet.rate coin) 4032 U
  advantage B.whole.machine ≤ Outer.error n + loss *
      (∑ r, lwe module (mix module r (overStreams (RandomSet.OnDemand.tester (streams Addr) named B addr coin))) +
        RandomSet.inner (RandomSet.OnDemand.player named B addr coin)) +
    loss * RandomSet.rate coin * ∑ u, (mldsa65 real b).euf .closed (RandomSet.OnDemand.forger (streams Addr) named B addr coin u)
end Aggregate.Built
