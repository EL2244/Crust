import Aggregate.Callers.Statement
import Aggregate.Flat.Statement.Digest
import Aggregate.Built.Statement
/-! # The rules for callers, joined to the built forms

The bounds of `Flat.ClassicalBound`, `Flat.DigestBound` and `Built.Headline` at the reduction of `Callers.Unforgeable`. Their models and
limits hold here. With a digest the reductions draw its table whole. Two layers take texts of at most 207 bytes, on free
matrices. The other built forms are not joined here. -/
noncomputable section
namespace Aggregate.Callers
open Classical Common Finset Form
open Fips204 (real)
variable (X : Texts Bytes)

/-- **Flat Moraine.** A caller that gives the check the committee's keys and the one text gets the pairs that `End.Accepts` reads. -/
def OnFlat : Prop := X.Lawful → ∀ b U kept, (∀ (A : Caller (Flat.form b) U) n, (∀ pk T s, (A pk T s).Calls (·.isRight) n) →
    ends X kept A (End.Wins X kept) ≤ Flat.error n + ∑ u, (mldsa65 real b).euf .closed
      (forger (reduce X kept A).machine (fun _ => ()) (· = u) u) + ends X kept A (End.Clashes X)) ∧
  ∀ (r : Request Bytes) small, ∀ i ∈ r.set, ∀ pk, r.Holds i pk →
    (pk, r.text X) ∈ (Flat.form b).asserts ⟨r.com.list.map (·.1), r.set, fun _ => r.text X, small⟩
/-- **Flat Moraine with a digest,** on ring-LWE, with the proof's error paid once. -/
def OnDigest : Prop := X.Lawful → ∀ b, (∀ (r : Request Bytes) small ct, ∀ i ∈ r.set, ∀ pk, r.Holds i pk → (pk, r.text X) ∈
    (Flat.byDigest b Flat.digestSystem).asserts ⟨⟨r.com.list.map (·.1), r.set, fun _ => r.text X, small⟩, ct⟩) ∧
  ∀ U kept (A : Caller (Flat.byDigest b Flat.digestSystem) U) n, (∀ pk T s, (A pk T s).Calls (·.isRight) n) → let M := (reduce X kept A).machine
  let aim (u : Fin U) (pk : Fin U → Bytes) := Flat.addr (pk u)
  ends X kept A (End.Wins X kept) ≤ Flat.error n + ∑ u, (Streams.lweOf Flat.Ring.source (tester M (aim u) (· = u) Flat.digestSystem.rel) +
    (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u) + 1 / 2 ^ 276) + ends X kept A (End.Clashes X)
open Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Built
/-- What the two-layer check reads: size and weights come from the commitment that it is shown. -/
def reading (F b S) : Reading (form F b S) :=
  ⟨Sub.list, fun o => KeyLists.listSize o.shown, Sub.pairs, fun o => ∑ j ∈ (o.pairs.map Prod.fst).toFinset, weightOf o.shown j⟩
/-- **Two-layer Moraine,** with drawn or hashed salts, for a verifier that holds the committee and for one with a record alone. -/
def OnLayers : Prop := X.Lawful → ∀ F₀ sol, SolverOk sol → ∀ b S U kept (A : Caller (form (closedForm F₀ sol) b S) U) n,
  (∀ pk T s, (A pk T s).Calls (·.isRight) n) → let M := (reduce X kept A).machine
  let aim (u : Fin U) (pk : Fin U → Bytes) := KeyLists.addr (pk u)
  let ε : ℝ := (n + 1692) / 2 ^ 142 + (n + 1692) ^ 2 / 2 ^ 257
  let rest := ∑ u, (mlwe (tester M (aim u) (· = u) (Outer.Relation (closedForm F₀ sol))) +
    (mldsa65 real b).euf .closed (forger M (aim u) (· = u) u) + Form.inner (player M (aim u) (· = u))) +
    ends X kept A (End.Clashes X)
  ends X kept A (End.Wins X kept) ≤ ε + rest ∧ ends X kept A (End.Misled X kept (reading _ b S)) ≤ 2 * ε + rest
end Aggregate.Callers
