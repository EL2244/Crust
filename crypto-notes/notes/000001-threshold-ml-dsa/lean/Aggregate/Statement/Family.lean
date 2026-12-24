import Aggregate.Statement.Module
import Digest.Family.Statement
/-! # The bounds for each digest of the family

The built forms for unregistered keys and for trees take the ring member of `Digest.Family`. Here the table holds the
matrices themselves. A member of width `w` costs `w` steps on Module-LWE, with `w` samples for each place. The ring member
costs one step on ring-LWE of degree 4,096 modulo 8,380,417 · 8,257,537, with a CBD_1 secret, CBD_6 errors and 2^64
samples for registered keys. These are not the lattice problems of ML-DSA-65 itself. -/
noncomputable section
namespace Aggregate
open Classical Common Finset Fips204 Form Digest.Family
variable (p : Digest.Family.Params) (Place : Type) [Fintype Place]

/-- A member of the family, on tables of matrices. -/
def familyDigest : DigestScheme Place where
  Entry := KeyMatrix p
  Value := Value p
  Digits := Digits p
  Trapdoor := Trapdoor p
  limit := p.limit
  Opens := Opens p
  world := world p Place
  shift := shift p
  decode K T s d := decode p K (∑ α ∈ s, T α) d
variable {Place} in
/-- The advantages of the reductions to Module-LWE, one for each lower row. -/
def familyLwe (test : (Place → KeyMatrix p) → Closed Prop) : ℝ :=
  ∑ r, mlweAdv p (mix p r fun T => (fun b => decide b) <$> Env.closed.law (test T))
variable {Place} in
/-- The noise is narrow for all sets within the limit. -/
abbrev allNarrow (K : Trapdoor p) (T : Place → KeyMatrix p) : Prop := Narrow p K T
/-- Let the modulus have room. With slack for the worst noise, each trapdoor decodes. Without it, each narrow trapdoor decodes. -/
def FamilyBinds : Prop :=
  Room p → (Slack p → (familyDigest p Place).Binds ⊤) ∧ (familyDigest p Place).Binds (allNarrow p)
/-- A test that tells the planted table from a uniform one breaks Module-LWE. -/
def FamilyHides : Prop := ∀ test, (familyDigest p Place).gap test ≤ familyLwe p test

variable (X : Xof) (b : Bound) (U n : ℕ) (ε : ℕ → ℝ) (F : Form (mldsa65 X b) (familyDigest p Place)) (A : F.Adversary U)
/-- **Registered keys,** in two layers or in a tree. -/
def FamilyTwoLayer : Prop := ∀ addr : Bytes → Place, (∀ o e, F.place o e = addr e.1) → F.proof.Extracts ε → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ ε n + ∑ u, (familyLwe p (tester A.machine (aim u) (· = u) F.proof.rel) +
    (mldsa65 X b).euf .closed (forger A.machine (aim u) (· = u) u) + inner (player A.machine (aim u) (· = u)))
/-- **Unregistered keys.** The places are the positions of an inner proof: 1,008 in the built form. The member
`ring 1008` has slack, which holds up to 1,988. -/
def FamilyByPosition : Prop := F.proof.Extracts ε → Hashes A n →
  advantage A.machine ≤ ε n + ∑ α, (familyLwe p (tester A.machine (fun _ => α) ⊤ F.proof.rel) +
    ∑ u, (mldsa65 X b).euf .closed (forger A.machine (fun _ => α) ⊤ u) + inner (player A.machine (fun _ => α) ⊤))
end Aggregate
