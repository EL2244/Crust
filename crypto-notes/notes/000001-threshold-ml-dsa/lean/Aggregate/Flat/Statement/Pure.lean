import Aggregate.Flat.Statement

/-! # Flat Moraine on the standard's outer interface

The bound of `Aggregate.Flat.Statement` reads EUF-CMA for the internal functions, on all strings `M'`. Here signers run
Algorithm 2 of FIPS 204 on a context and a text, and the caller of the check takes strings `M'` of the pure form alone. The
bound then ends at EUF-CMA of Algorithms 1 to 3, for pairs of context and text, and holds for hedged and for deterministic signing. -/

noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Form
open Fips204 (real Bound ml65)

/-- A request is the length of a context, the context and a text. -/
def context (r : Bytes) : Bytes := r.tail.take (r.headD 0).val
@[inherit_doc context]
def text (r : Bytes) : Bytes := r.tail.drop (r.headD 0).val
@[inherit_doc context]
def Request (r : Bytes) : Prop := r ≠ [] ∧ (r.headD 0).val ≤ r.tail.length
/-- ML-DSA-65 on requests, by Algorithms 1 to 3. The signer draws its 32 bytes `rnd` from `ν`, which is uniform for hedged signing
and gives zeros for deterministic signing. Bounds on loops are those of `mldsa65`. -/
def outer65 (ν : PMF (Fin 32 → Fin 256)) (b : Bound) : Scheme where
  PK := Bytes
  SK := Bytes
  Sig := Bytes
  keygen := (fun ξ => (Fips204.keyGen ml65 real b (List.ofFn ξ)).getD ([], [])) <$> sample (unif (Fin 32 → Fin 256))
  sign sk r := (fun rnd => if Request r then (Fips204.sign ml65 real b sk (text r) (context r) (List.ofFn rnd)).join else none) <$>
    sample ν
  verify pk r sig := pure (Request r ∧ ∃ b', Fips204.verify ml65 real b' pk (text r) sig (context r) = some (some true))
instance (ν) (b : Bound) : Inhabited (outer65 ν b).Sig := ⟨([] : Bytes)⟩

/-- The check of `form`, for a caller whose strings are a zero byte and a request. It holds the requests as signed. -/
def pureForm (ν : PMF (Fin 32 → Fin 256)) (b : Bound) : Form (outer65 ν b) (noDigest Bytes) where
  Stmt := Claim
  Sub := Claim
  List' := Empty
  Salt := Unit
  proof := system
  hashed _ := False
  admitted _ _ x := ∀ i ∈ x.signers, ∃ r, Request r ∧ x.message i = 0 :: r
  stmt _ _ x := x
  asserts x := (x.signers.sort (· ≤ ·)).map fun i => (x.key i, (x.message i).tail)
  place _ _ := ()
  cover _ _ := {()}
  digest x sig e := sig (sInf {i | i ∈ x.signers ∧ (x.key i, (x.message i).tail) = e})
  unpack _ _ s := s

/-- **The bound on the outer interface,** for classical adversaries. Each context of at most 255 bytes and each text give one
request. -/
def PureBound : Prop :=
  (∀ ctx m : Bytes, ctx.length ≤ 255 → let r := .ofNat _ ctx.length :: (ctx ++ m); Request r ∧ context r = ctx ∧ text r = m) ∧
  ∀ ν b U (A : (pureForm ν b).Adversary U) n, Hashes A n →
    advantage A.machine ≤ error n + ∑ u, (outer65 ν b).euf .closed (forger A.machine (fun _ => ()) (· = u) u)

end Aggregate.Flat
