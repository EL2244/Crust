import Aggregate.Statement
import Aggregate.Proof.Stream
import Fips204.Statement.Claims
/-! # The theorems for ML-DSA-65 and the digest over a module

This file puts ML-DSA-65 and the digest of `Digest.Statement` into the games of `Aggregate.Statement`. The table holds
the output of the matrix hash at each address, so that hash is a random function from addresses to 57,936 bytes. -/
noncomputable section
namespace Aggregate
open Classical Common Function Finset Fips204 Digest Form

/-- ML-DSA-65 on formatted messages, with hedged signing, for fixed hash functions `X` (SHAKE at `Fips204.real`). Honest
parties bound their loops by `b`, and a key generation that passes the bound gives an empty key, under which nothing
verifies. The verifier is the standard's, with no bound: it accepts if it accepts under some bound. -/
def mldsa65 (X : Xof) (b : Bound) : Scheme where
  PK := Bytes
  SK := Bytes
  Sig := Bytes
  keygen := (fun ξ => (keyGenInternal ml65 X b (List.ofFn ξ)).getD ([], [])) <$> sample (unif (Fin 32 → Fin 256))
  sign sk M := (fun rnd => signInternal ml65 X b sk M (List.ofFn rnd)) <$> sample (unif (Fin 32 → Fin 256))
  verify pk M sig := pure (∃ b', verifyInternal ml65 X b' pk M sig = some true)
instance (X : Xof) (b : Bound) : Inhabited (mldsa65 X b).Sig := ⟨([] : Bytes)⟩
/-- A bound under which ExpandA ends on the key, if there is one. -/
def reach (X : Xof) (pk : Bytes) : Bound :=
  if h : ∃ b, (expandA ml65 X b (pkDecode ml65 pk).1).isSome then h.choose else .least
/-- The signature that digits give, with ExpandA run to its end. -/
def signatureOf (X : Xof) (pk M : Bytes) (digits : Digest.Digits) : Bytes := unpack X (reach X pk) pk M digits

/-! ## The digest on tables of streams -/
variable {Addr : Type}
/-- The matrix of an address, where its stream has one. -/
def matrices (T : Addr → Stream) (α : Addr) : KeyMatrix := (matrixOf (T α)).getD 0
/-- Adds `c` to the matrix of a stream. A stream with no matrix stays. -/
def addTo (c : KeyMatrix) : Equiv.Perm Stream where
  toFun x := (matrixOf x).elim x fun G => plant x (G + c)
  invFun x := (matrixOf x).elim x fun G => plant x (G + -c)
  left_inv := add_back c
  right_inv x := by simpa only [neg_neg] using add_back (-c) x
/-- The digest over the module. Its world writes the planted matrices over uniform streams. -/
def moduleDigest (Addr : Type) [Fintype Addr] : DigestScheme Addr where
  Entry := Stream
  Value := Digest.Value
  Digits := Digest.Digits
  Trapdoor := Digest.Trapdoor
  limit := 4096
  Opens T s d X := (∀ α ∈ s, (matrixOf (T α)).isSome) ∧ Digest.Opens (matrices T) s d X
  world := do
    let z ← Digest.world Addr
    let x ← unif (Addr → Stream)
    pure (z.1, fun α => plant (x α) (z.2 α))
  shift α := Equiv.piCongrRight fun β => if β = α then addTo (Digest.shift α 0 α) else 1
  decode K T s d := Digest.decode K (∑ α ∈ s, matrices T α) d
variable [Fintype Addr]
/-- A test on tables of streams as a test on tables of matrices: it writes them over streams of its own. -/
def onMatrices (test : (Addr → Stream) → Closed Prop) (G : Addr → KeyMatrix) : PMF Bool := do
  let x ← unif (Addr → Stream)
  (fun p => decide p) <$> Env.closed.law (test fun α => plant (x α) (G α))
/-- The advantages of the two reductions to Module-LWE (rank 16, two samples for each address). -/
def mlwe (test : (Addr → Stream) → Closed Prop) : ℝ := mlweAdv (mix₀ (onMatrices test)) + mlweAdv (mix₁ (onMatrices test))

variable (Addr) in
/-- The trapdoor decodes each opening over at most 4,096 addresses. -/
def ModuleBinds : Prop := (moduleDigest Addr).Binds ⊤
variable (Addr) in
/-- A test that tells the planted table from a uniform one breaks Module-LWE. -/
def ModuleHides : Prop := ∀ test, (moduleDigest Addr).gap test ≤ mlwe test

/-! ## The flat forms -/
variable (X : Xof) (b : Bound)
/-- One proof on a list of keys with messages, whose witness holds a signature for each pair. -/
def flatForm (S : ProofSystem (List (Bytes × Bytes))) (sigs : S.Wit → Bytes × Bytes → Bytes) :
    Form (mldsa65 X b) (noDigest Bytes) where
  Stmt := List (Bytes × Bytes)
  Sub := List (Bytes × Bytes)
  List' := Empty
  Salt := Unit
  proof := S
  hashed _ := False
  admitted _ _ _ := True
  stmt _ _ o := o
  asserts o := o
  place _ _ := ()
  cover _ _ := {()}
  digest _ w e := sigs w e
  unpack _ _ s := s
/-- A statement that shows the digest: each key with its message and matrix, and the digest. -/
abbrev Shown := List (Bytes × Bytes × KeyMatrix) × Digest.Value
/-- The digits open the digest, and give signatures that the verifier accepts. -/
def Signed (x : Shown) (digits : ℕ → Digest.Digits) : Prop :=
  Digest.Opens (fun j : Fin x.1.length => x.1[j].2.2) univ x.2 (digits ·) ∧ ∀ j : Fin x.1.length,
    Valid (mldsa65 X b) x.1[j].1 x.1[j].2.1 (signatureOf X x.1[j].1 x.1[j].2.1 (digits j))
/-- One proof that shows the digest. The verifier refuses more than 4,096 pairs, two pairs whose keys have one address (a key listed twice among them) and an
address with no matrix. -/
def shownForm (addr : Bytes → Addr) (S : ProofSystem Shown) : Form (mldsa65 X b) (moduleDigest Addr) where
  Stmt := Shown
  Sub := List (Bytes × Bytes) × Digest.Value
  List' := Empty
  Salt := Unit
  proof := S
  hashed _ := False
  admitted T _ o := o.1.length ≤ 4096 ∧ (o.1.map fun e => addr e.1).Nodup ∧ ∀ e ∈ o.1, (matrixOf (T (addr e.1))).isSome
  stmt T _ o := (o.1.map fun e => (e.1, e.2, matrices T (addr e.1)), o.2)
  asserts o := o.1
  place _ e := addr e.1
  cover o _ := (o.1.map fun e => addr e.1).toFinset
  digest o _ _ := o.2
  unpack := signatureOf X

/-! ## The bounds for classical adversaries that call the proof's hash at most `n` times -/
variable (U n : ℕ) (ε : ℕ → ℝ)
/-- **Flat.** Extraction in the random oracle model and EUF-CMA of ML-DSA-65. -/
def FlatBound : Prop := ∀ S sigs (A : (flatForm X b S sigs).Adversary U),
  (∀ x w, S.rel x w → ∀ e ∈ x, Valid (mldsa65 X b) e.1 e.2 (sigs w e)) → S.Extracts ε → Hashes A n →
  advantage A.machine ≤ ε n + ∑ u, (mldsa65 X b).euf .closed (forger A.machine (fun _ => ()) (· = u) u)
variable (Addr) in
/-- **Flat, with the digest shown.** Soundness, Module-LWE and EUF-CMA. The premise fits proofs whose transcript binds the
matrices. `Statement.Shown` has the form for verifiers that compute them. -/
def FlatDigestBound : Prop := ∀ (addr : Bytes → Addr) S (A : (shownForm X b addr S).Adversary U),
  (∀ x w, S.rel x w → ∃ digits, Signed X b x digits) → S.Sound ε → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ U * ε n + ∑ u, (mlwe (tester A.machine (aim u) (· = u) ⊤) +
    (mldsa65 X b).euf .closed (forger A.machine (aim u) (· = u) u))
variable (Addr) in
/-- **Two layers.** Extraction from the outer proof, Module-LWE, EUF-CMA and the inner game. -/
def TwoLayerBound : Prop := ∀ (addr : Bytes → Addr) (F : Form (mldsa65 X b) (moduleDigest Addr)) (A : F.Adversary U),
  (∀ o e, F.place o e = addr e.1) → F.proof.Extracts ε → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ ε n + ∑ u, (mlwe (tester A.machine (aim u) (· = u) F.proof.rel) +
    (mldsa65 X b).euf .closed (forger A.machine (aim u) (· = u) u) + inner (player A.machine (aim u) (· = u)))
variable (Addr) in
/-- **Two layers, keys not registered.** Here `Addr` is the set of positions in an inner proof. -/
def ByPositionBound : Prop := ∀ (F : Form (mldsa65 X b) (moduleDigest Addr)) (A : F.Adversary U),
  F.proof.Extracts ε → Hashes A n →
  advantage A.machine ≤ ε n + ∑ α, (mlwe (tester A.machine (fun _ => α) ⊤ F.proof.rel) +
    ∑ u, (mldsa65 X b).euf .closed (forger A.machine (fun _ => α) ⊤ u) + inner (player A.machine (fun _ => α) ⊤))
end Aggregate
