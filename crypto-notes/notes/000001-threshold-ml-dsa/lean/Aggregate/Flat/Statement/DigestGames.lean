import Aggregate.Flat.Proof.Stream
import Aggregate.Flat.Statement
import Aggregate.Flat.Statement.DigestMeaning
import Aggregate.Statement.Shown

/-!
# Flat aggregates with a digest: the scheme and its bounds, for any proof system

The verifier reads each signer's pair of polynomials from a public table of streams, at the address of the key. It
refuses two signers with one address, and a signer whose stream is short. The table stands for the hash that gives the
streams, and the oracle of the proof is independent of it. A stream is short with a chance of at most 2^-214
(`Ring.ShortStmt`). The digest rests on ring-LWE of degree 4,096 modulo 2^41 - 1,318,911, with a CBD_8 secret and CBD_128
errors, which is not a problem of ML-DSA-65. Messages are the strings `M'` of `Sign_internal` and `Verify_internal`.
Each form reads the witness of the least index that asserts a pair.
-/

noncomputable section
namespace Aggregate.Flat
open Classical Common Finset Aggregate.Iop Aggregate.Form Digest.Family
open Fips204 (real Bound ml65 verifyInternal)

/-- An address is the first eight bytes of the hash of a key. -/
abbrev Addr : Type := Fin 8 → Fin 256
@[inherit_doc Addr]
def addr (pk : Bytes) : Addr := fun i => (real.h pk 64).getD i 0
/-- The public matrices of the digest, by address. -/
abbrev Table : Type := Addr → KeyMatrix flatRing

/-- A claim with the words of its digest. -/
structure Shown extends Claim where
  ct : List Word
/-- Coefficient `v` of half `h`. A rounded digest keeps the 22 and 8 high bits of 41. -/
def coefficient (rounded : Bool) (ct : List Word) (h : Fin 2) (v : ℕ) : ZMod p :=
  let k : Fin 2 → ℕ := if rounded then ![22, 8] else ![41, 41]
  (Nat.ofDigits (2 ^ 64) (ct.map Fin.val) / 2 ^ ((k 0 + k 1) * v + k 0 * h) % 2 ^ k h * 2 ^ (41 - k h) : ℕ)
namespace Shown
variable (x : Shown)
/-- The digest is rounded if ten slots are left for what rounding drops. -/
def rounded : Bool := #x.signers + 10 ≤ 1024
/-- The digest. -/
def value : Value flatRing := .of fun t _ => .of fun v => coefficient x.rounded x.ct (t.elim (fun _ => 0) fun _ => 1) v
/-- The digits open the digest up to the allowed remainders, rounded or not, and unpack to signatures that
`Verify_internal` accepts. -/
def Holds (T : Table) (d : ℕ → Digits flatRing) : Prop :=
  Digest.Family.Opens flatRing (fun i => T (addr (x.key i))) x.signers x.value d ∧
    x.toClaim.Holds fun i => unpack (x.key i) (x.message i) (d i)
/-- The pairs that an accepted proof asserts. -/
def pairs : List (Bytes × Bytes) := (x.signers.sort (· ≤ ·)).map fun i => (x.key i, x.message i)
/-- The addresses of the signers, and the matrices at these addresses alone. -/
def places : List Addr := (x.signers.sort (· ≤ ·)).map fun i => addr (x.key i)
@[inherit_doc places]
def cut (T : Table) : Table := fun α => if α ∈ x.places then T α else 0
end Shown
/-- The statements whose matrices are those of `T` at the signers' addresses. -/
def Under (T : Table) (y : Table × Shown) : Prop := ∀ i ∈ y.2.signers, y.1 (addr (y.2.key i)) = T (addr (y.2.key i))

/-- **Rounding.** Each value has a digest of the right length that drops less than 2^19 and 2^33 from its halves, or
nothing. Error digits up to 127 reach each dropped part. -/
def Rounding : Prop := (∀ (rounded : Bool) (Y : Fin 2 → ℕ → ZMod p), ∃ ct : List Word,
    ct.length = (if rounded then 1920 else 5248) ∧ ∀ h, ∀ v < 4096, ∃ τ : ℕ,
      τ < (if rounded then 2 ^ ![19, 33] h else 1) ∧ coefficient rounded ct h v + τ = Y h v) ∧
  ∀ h : Fin 2, ∀ τ < 2 ^ ![19, 33] h, ∃ d : ℕ → ℕ, (∀ k, d k ≤ 127) ∧
    ∑ k ∈ range 8 with (dropped (16 * k)).1 = h, (dropped (16 * k)).2 * d k = τ

variable (b : Bound) (S : ProofSystem (Table × Shown)) (read : S.Wit → ℕ → Digits flatRing)
/-- The digest on a table of streams. -/
abbrev streamed : DigestScheme Addr := Streams.digest Ring.source Addr
/-- The aggregate, read by its digest. The proof's verifier is given the signers' matrices alone. -/
def byDigest : Form (mldsa65 real b) streamed where
  Stmt := Table × Shown
  Sub := Shown
  List' := Empty
  Salt := Unit
  proof := S
  hashed _ := False
  admitted T _ x := #x.signers ≤ 1024 ∧ Set.InjOn (fun i => addr (x.key i)) x.signers ∧
    ∀ α ∈ x.places, (Ring.source.read (T α)).isSome
  stmt T _ x := (x.cut (Streams.matrices Ring.source T), x)
  asserts := Shown.pairs
  place _ e := addr e.1
  cover x _ := x.signers.image fun i => addr (x.key i)
  digest x _ _ := x.value
  unpack := unpack
/-- The aggregate under any fixed table, read by extraction. -/
def byExtraction (T : Table) : Form (mldsa65 real b) (noDigest Bytes) where
  Stmt := Table × Shown
  Sub := Shown
  List' := Empty
  Salt := Unit
  proof := S
  hashed _ := False
  admitted _ _ _ := True
  stmt _ _ x := (T, x)
  asserts := Shown.pairs
  place _ _ := ()
  cover _ _ := {()}
  digest x w e := unpack e.1 e.2 (read w (sInf {i | i ∈ x.signers ∧ (x.key i, x.message i) = e}))
  unpack _ _ s := s

/-! ## The shape of the bounds

`F` is a form read by its digest, and `G T` the form read by extraction under the table `T`. Each key has the address
`place`, a trapdoor is wide with chance `tail`, and the proof system has the error `ε`. -/
section Shape
variable {Γ : Scheme} [Inhabited Γ.Sig] {D : DigestScheme Addr} {ι : Type} (F : Form Γ D) (G : ι → Form Γ (noDigest Γ.Sig))
  (place : Γ.PK → Addr) (tail : ℝ)
/-- **Bounds for classical adversaries** with `n` calls. By the digest they take `lwe` of a tester, unforgeability and the
tail for each honest key. The error is paid once if the testers extract, and for each honest key if they do not. By
extraction they take unforgeability alone. -/
def Classically (lwe : (D.Table → Closed Prop) → ℝ) (ε : ℕ → ℝ) : Prop := ∀ U n,
  (∀ A : F.Adversary U, Hashes A n → let aim (u : Fin U) (pk : Fin U → Γ.PK) := place (pk u)
    let uf (u : Fin U) := Γ.euf .closed (forger A.machine (aim u) (· = u) u)
    (advantage A.machine ≤ ε n + ∑ u, (lwe (tester A.machine (aim u) (· = u) F.proof.rel) + uf u + tail)) ∧
    advantage A.machine ≤ ∑ u, (lwe (tester A.machine (aim u) (· = u) ⊤) + uf u + (ε n + tail))) ∧
  ∀ T (A : (G T).Adversary U), Hashes A n →
    advantage A.machine ≤ ε n + ∑ u, Γ.euf .closed (forger A.machine (fun _ => ()) (· = u) u)
/-- **The same bounds by the digest, with streams on demand,** for an adversary that reads `t` of them and names at most
`L`. Each tester asks for at most `t + L` samples, and each forger makes as many streams. -/
def Lazily (P : Lazy.Pointwise D) (names : F.Sub → List Addr) (L : ℕ)
    (written : Prog Addr (fun _ => D.Entry) Prop → Prog Addr (fun _ => KeyMatrix flatRing) Prop) (ε : ℕ → ℝ) : Prop :=
  ∀ U n t (B : Lazy.Reader F U), Hashes B.whole n → let aim (u : Fin U) (pk : Fin U → Γ.PK) := place (pk u)
  let test u good r := Lazy.mix flatRing r (written (Lazy.tester P names B (aim u) (· = u) good))
  let uf (u : Fin U) := Γ.euf .closed (Lazy.forger P names B (aim u) (· = u) u)
  (advantage B.whole.machine ≤ ε n + ∑ u, (∑ r, Lazy.lwe flatRing (test u F.proof.rel r) + uf u + tail)) ∧
  (advantage B.whole.machine ≤ ∑ u, (∑ r, Lazy.lwe flatRing (test u ⊤ r) + uf u + (ε n + tail))) ∧
  (B.Reads names t L → ∀ u, (∀ good r, (test u good r).Calls (fun _ => true) (t + L)) ∧
    ∀ pk k, (Lazy.forging P names B (aim u) (· = u) u pk k).Calls (·.isRight) (t + L))
/-- **Bounds for quantum adversaries.** By the digest the forgers keep no record of the adversary's calls. The testers keep
one if the error is paid once. Reads of the streams are not counted here (`Readers` counts them), and a tester needs
quantum access to all 2^64 samples. By extraction, each forger simulates the compressed oracle, and that it gains nothing
on SHAKE from its record is a heuristic. -/
def Quantumly [Fintype F.proof.In] [AddCommGroup F.proof.Out] [∀ T, Fintype (G T).proof.In] [∀ T, AddCommGroup (G T).proof.Out]
    (lwe : (D.Table → Closed Prop) → ℝ) (ext : Quantum.Extractor F.proof) (ext' : ∀ T, Quantum.Extractor (G T).proof)
    (ε : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ U (W : Type) [Fintype W] N q d n,
  (∀ A : Quantum.Adversary F U W N, A.Meets q d n → let M := A.shadow.machine
    let aim (u : Fin U) (pk : Fin U → Γ.PK) := place (pk u)
    let uf (u : Fin U) := Γ.euf .closed (forger M (aim u) (· = u) u)
    (advantage M ≤ ε q d n + ∑ u, (lwe (tester (A.machine ext) (aim u) (· = u) F.proof.rel) + uf u + tail)) ∧
    advantage M ≤ ∑ u, (lwe (tester M (aim u) (· = u) ⊤) + uf u + (ε q d n + tail))) ∧
  ∀ T (A : Quantum.Adversary (G T) U W N), A.Meets q d n →
    advantage A.shadow.machine ≤ ε q d n + ∑ u, Γ.euf .closed (forger (A.machine (ext' T)) (fun _ => ()) (· = u) u)
end Shape

/-- The classical bounds for this form, on ring-LWE and EUF-CMA. -/
def DigestBounds : (ℕ → ℝ) → Prop :=
  Classically (byDigest b S) (byExtraction b S read) addr (1 / 2 ^ 276) (Streams.lweOf Ring.source)
@[inherit_doc DigestBounds]
def DigestOnDemand : (ℕ → ℝ) → Prop := Lazily (byDigest b S) addr (1 / 2 ^ 276) (Streams.pointwise Ring.source Addr)
  Shown.places 1024 (Streams.written Ring.source)
/-- By the digest, the forgers and the testers that do not extract stay the same if the witness is a constant. -/
def Blind : Prop := ∀ U (M : (byDigest b S).Machine U) w aim users,
  let M' : (byDigest b S).Machine U := fun pk T s => (M pk T s).bind fun x => .ret (x.1, x.2.1, w)
  tester M' aim users ⊤ = tester M aim users ⊤ ∧ ∀ u, forger M' aim users u = forger M aim users u
variable [Fintype S.In] [AddCommGroup S.Out]
instance : Fintype (byDigest b S).proof.In := inferInstanceAs (Fintype S.In)
instance : AddCommGroup (byDigest b S).proof.Out := inferInstanceAs (AddCommGroup S.Out)
instance (T) : Fintype (byExtraction b S read T).proof.In := inferInstanceAs (Fintype S.In)
instance (T) : AddCommGroup (byExtraction b S read T).proof.Out := inferInstanceAs (AddCommGroup S.Out)
/-- The quantum bounds for this form. -/
def DigestQuantumBounds (ext : Quantum.Extractor S) : (ℕ → ℕ → ℕ → ℝ) → Prop :=
  Quantumly (byDigest b S) (byExtraction b S read) addr (1 / 2 ^ 276) (Streams.lweOf Ring.source) ext fun _ => ext

end Aggregate.Flat
