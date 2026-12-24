import Aggregate.Built.Statement.OnRequest
/-! # The inner game as an event among calls of the inner hash

`OnRequest` holds for all matrices, so it says nothing of the circuit, and each case of `JoinedOnDemand` includes the game's
own win. Here the last term of the bound is the event that `IdealHash` prices, among calls that start at the list's salt. It
reads neither the trapdoor nor a decoded signature. -/
noncomputable section
namespace Aggregate.Built
open Classical Finset Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form
open Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Fidelity.Built (asked)
open Aggregate.Iop.KeyLists (Addr addr)
open Aggregate.Lazy (Reader lwe mix overStreams streams)
open Common (Bytes)
open Digest.Family (module)
open Fips204 (real)

/-- The candidate passes on a registered list. The calls of registration and of the native runs that its witness gives are
rooted at the list's salt, and they hold a collision, an accepted inner proof with no good table or a false fold. -/
def Struck (F₀ file P sol b S) (h : (form (fixed F₀ file P sol) b S).Held) (y : (form (fixed F₀ file P sol) b S).Candidate) :
    Prop :=
  let A := challenge F₀ file P sol h.table y.sub y.wit y.pair
  y.Passes h ∧ Rooted (Fidelity.Built.saltOf y.sub.salt) A ∧ Bad F₀ file (asked limbs A)

/-- **The bound at the built circuit, on calls.** A winner of the inner game, classical or quantum, meets the bad event among
rooted calls. So the bound of `OnDemand` holds with the chance of that event as its last term. The hash is fixed, so the term
has no reduction, and `IdealHash` bounds the same event for a uniform function alone. -/
def OnCalls : Prop := ∀ F₀ file P sol b S, Premises F₀ file P →
  (∀ Z, Form.inner Z ≤ Z.wins (Struck F₀ file P sol b S)) ∧
  ∀ U n (B : Reader (form (fixed F₀ file P sol) b S) U), SolverOk sol → Hashes B.whole n →
    let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    advantage B.whole.machine ≤ Outer.error n + ∑ u, (∑ r, lwe module (mix module r (overStreams
        (Lazy.tester (streams Addr) named B (aim u) (· = u) (Outer.Relation (fixed F₀ file P sol))))) +
      (mldsa65 real b).euf .closed (Lazy.forger (streams Addr) named B (aim u) (· = u) u) +
      (Lazy.player named B (aim u) (· = u)).wins (Struck F₀ file P sol b S))

/-- **Printed wins are rare.** With salts on request, a player that names `q` lists by classical requests passes under a salt
of a fixed set `X` with chance at most `q` times the share of `X`. The hash reads 443 of the 448 bits of a salt, so `m` starting
states have the share `m / 2^443`. This is a union bound on fresh salts. It fails if the player may pick the salt, and no claim
here ties advice to the size of `X`. -/
def Printed : Prop := ∀ F b (X : Finset KeyLists.Salt) (q : ℕ) (Z : (form F b onRequest).Player _),
  (∀ z K T s, (Z.plays z K T s).Calls (fun _ => true) q) →
  Z.wins (fun h (y : (form F b onRequest).Candidate) => y.Passes h ∧ y.sub.salt ∈ X) ≤ q * (X.card / 2 ^ 448)
end Aggregate.Built
