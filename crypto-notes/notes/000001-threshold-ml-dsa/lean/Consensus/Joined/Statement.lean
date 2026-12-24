import Consensus.Statement.Proved
import Consensus.Statement.Standard
import Aggregate.Built.Statement
import Aggregate.Flat.Statement
/-! # Clients on proofs, joined with the bounds on the built aggregates

The built aggregates speak of ML-DSA-65's internal functions, with a verifier that bounds no loop. Here the chain runs on
a suite of these functions, with any randomness of the signer, so deterministic votes are covered. On messages under the
empty context string, as votes are, its signer is the standards' suite's, and it accepts what that suite accepts. It has no test for blank keys.
Unforgeability is then that of internal signing on all strings. No claim moves the bounds to the standards' suite.

Two proofs are joined: the flat one with no digest at its first level, and the two-layer one. The claims are for
classical adversaries, the proofs' hash and the hash to matrices are random oracles, and the bounds come on top of the
two terms of lists. The extraction errors are about 2^-78 at 2^64 hash calls and 1/2 at 2^128, so the proofs give less
security than lists. The reductions run a list decoder of up to 2^95 gates, and for two layers they draw a table of 2^64
streams. The client is given the true keys of each term. A committee with a repeated key or address has no registered
list, which costs progress alone. No run shows a built proof that passes on a vote. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields
  Aggregate.Iop.KeyLists Aggregate.Iop.Oracle Aggregate.Reader.Mod
noncomputable section
namespace Consensus.Joined
open Classical Finset Aggregate Aggregate.Built Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme
  Aggregate.Reader Aggregate.Form Fips204
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes unif)

variable (b : Bound) (rnd : PMF Bytes)
/-- cSHAKE256 at 48 bytes, and ML-DSA-65 by its internal functions. -/
def internal : Suite where
  hash := (standard b rnd).hash
  keyLen := 1952
  keygen := (fun xi => (keyGenInternal ml65 real b (List.ofFn xi)).getD ([], [])) <$> unif (Fin 32 → Fin 256)
  sign sk m := signInternal ml65 real b sk m <$> rnd
  verify pk m sig := ∃ b', verifyInternal ml65 real b' pk m sig = some true
/-- The two suites draw keys alike, under the empty context string they sign alike, and this one accepts what
the standards' suite accepts. -/
def LikeStandard : Prop := ∀ b rnd key M,
  (internal b rnd).keygen = (standard b rnd).keygen ∧
  (internal b rnd).sign key (0 :: 0 :: M) = (standard b rnd).sign key (0 :: 0 :: M) ∧
  ∀ sig, (standard b rnd).verify key (0 :: 0 :: M) sig → (internal b rnd).verify key (0 :: 0 :: M) sig

instance (S : Suite) : Inhabited S.scheme.Sig := ⟨([] : Bytes)⟩
variable {b} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form (mldsa65 real b) D)
/-- A form of aggregate at this suite. Its fields read keys, messages and signatures as bytes alone. -/
def moved : Form (internal b rnd).scheme D :=
  { Stmt := F.Stmt, Sub := F.Sub, List' := F.List', Salt := F.Salt, finite := F.finite, inhabited := F.inhabited,
    proof := F.proof, hashed := F.hashed, admitted := F.admitted, stmt := F.stmt, asserts := F.asserts, place := F.place,
    cover := F.cover, digest := F.digest, unpack := F.unpack }
variable {rnd F} in
/-- A player of the inner game of the moved form, as a player of the inner game of the form itself. -/
def back (Z : (moved rnd F).Player (Option (moved rnd F).Candidate)) : F.Player (Option F.Candidate) :=
  ⟨Z.State, Z.names, fun z K T s => Option.map (fun y => ⟨y.sub, y.wit, y.pair⟩) <$> Z.plays z K T s⟩

/-- A chain on this suite. -/
abbrev chain (b : Bound) (rnd : PMF Bytes) (L : ℕ) (valid : Header → Header → Bool) : Setting :=
  { internal b rnd with length := L, valid := valid }
/-- The chance of a fork or of false evidence, for a client on proofs of a form, less the two terms of lists. -/
def excess (G : Setting) (n : ℕ) {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form (S G).scheme D}
    (A : Proved.Adversary G F) : ℝ :=
  Consensus.chance ((fun log => Forked G (Claimed.view log) ∨ Framed (Claimed.view log)) <$>
      Claimed.play G n (Proved.behind G A)) -
    (∑ i ∈ range n, (S G).euf (Consensus.forger (S G) n i (Claimed.run G (Proved.behind G A))) +
      (S G).coll (Claimed.finder G n (Proved.behind G A)))

/-- **The built flat proof.** A client on it adds the extraction error at the m hash calls of the aggregate's forger,
and one more forger for each key. -/
def Flat : Prop := ∀ b rnd L valid (n m : ℕ) d
    (A : Proved.Adversary (chain b rnd L valid) (moved rnd (Flat.form b))),
  2 ≤ L → Hashes (Proved.aggregateForger _ n d A) m →
  excess _ n A ≤ Flat.error m +
    ∑ u, (internal b rnd).scheme.euf .closed (Form.forger (Proved.aggregateForger _ n d A).machine (fun _ => ()) (· = u) u)
/-- **The built two-layer proof.** A client on it adds the outer extraction error and, for each key, two Module-LWE terms
of the digest, one more forger, and the inner game of `Aggregate.Built`. The fixed data F₀, the decoder's solver sol and the
salting are free, and the inner game has content only at the built circuit's data. The value d is the forger's output
when it finds nothing. -/
def TwoLayers : Prop := ∀ b rnd L valid (n m : ℕ) F₀ sol salting d
    (A : Proved.Adversary (chain b rnd L valid) (moved rnd (form (closedForm F₀ sol) b salting))),
  2 ≤ L → SolverOk sol → Hashes (Proved.aggregateForger _ n d A) m →
  let M := (Proved.aggregateForger _ n d A).machine
  let aim (u : Fin n) (pk : Fin n → Bytes) := addr (pk u)
  excess _ n A ≤ Outer.error m + ∑ u, (mlwe (tester M (aim u) (· = u) (Outer.Relation (closedForm F₀ sol))) +
    (internal b rnd).scheme.euf .closed (Form.forger M (aim u) (· = u) u) + Form.inner (back (player M (aim u) (· = u))))

end Consensus.Joined
