import Aggregate.Statement.Streams
import Aggregate.Statement.Shown
/-! # A form of the family, on tables of streams

A form on a table of matrices becomes a form on a table of streams: its verifier reads each matrix from the stream at
that place, and refuses a submission that names a short stream. The proof system is the same, so extraction at each
table carries over, and `Streams.Carries` carries the bounds for a digest in the statement. The reductions draw the table
whole and write at each place, at a cost that is not counted. `Statement.LazyShown` has the classical bounds on demand,
and `Statement.QuantumTables` names reductions for reads in superposition. -/
noncomputable section
namespace Aggregate.Streams
open Classical Common Finset Form Digest.Family
variable {Γ : Scheme} {p : Params} {Place : Type} [Fintype Place] (S : Source (KeyMatrix p))
  (F : Form Γ (familyDigest p Place)) (names : F.Sub → Finset Place)

/-- The form on streams. `names` lists the places whose streams a submission reads. -/
abbrev onStreams : Form Γ (digest S Place) where
  Stmt := F.Stmt
  Sub := F.Sub
  List' := F.List'
  Salt := F.Salt
  proof := F.proof
  hashed := F.hashed
  admitted T l o := F.admitted (matrices S T) l o ∧ ∀ α ∈ names o, (S.read (T α)).isSome
  stmt T s o := F.stmt (matrices S T) s o
  asserts := F.asserts
  place := F.place
  cover := F.cover
  digest := F.digest
  unpack := F.unpack

/-- The places of each pair's cover are named. -/
def Covered : Prop := ∀ o, ∀ e ∈ F.asserts o, F.cover o e ⊆ names o
/-- **Faithful on streams,** and extraction at each table carries over, for classical and quantum provers. -/
def Carried : Prop := (F.Faithful → Covered F names → (onStreams S F names).Faithful) ∧
  (∀ ε, (∀ T s, (F.at T s).Extracts ε) → ∀ T s, ((onStreams S F names).at T s).Extracts ε) ∧
  ∀ [Fintype F.proof.In] [AddCommGroup F.proof.Out] (ext : Quantum.Extractor F.proof) ε,
    (∀ T s, Quantum.QExtracts (F.at T s) ext ε) → ∀ T s, Quantum.QExtracts ((onStreams S F names).at T s) ext ε

variable [Inhabited Γ.Sig]
/-- **Bounds on streams,** for a faithful form with a digest in the statement, and classical adversaries that make `n`
calls of the hash. The error is paid once, or for each key if the digest ignores the witness. Each tester writes the
matrices of Module-LWE over streams of its own (`lweOf`). The last term is the chance of a wide trapdoor on matrices,
which is zero for a member with `Slack`. -/
def Bounds : Prop := Room p → ∀ (U n : ℕ) ε (A : (onStreams S F names).Adversary U) (addr : Γ.PK → Place),
  (∀ o e, F.place o e = addr e.1) → F.Faithful → Covered F names → (∀ T s, (F.at T s).Extracts ε) → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  let uf (u : Fin U) := Γ.euf .closed (forger A.machine (aim u) (· = u) u)
  let wide := (familyDigest p Place).wide (allNarrow p)
  (advantage A.machine ≤ ε n + ∑ u, (lweOf S (tester A.machine (aim u) (· = u) F.proof.rel) + uf u + wide)) ∧
  ((∀ o w w' e, F.digest o w e = F.digest o w' e) →
    advantage A.machine ≤ ∑ u, (lweOf S (tester A.machine (aim u) (· = u) ⊤) + uf u + (ε n + wide)))
/-- **The same for quantum adversaries,** with a digest that ignores the witness. The forgers run the shadow and keep no
record. The error is paid once if the testers keep the compressed oracle, and for each key if they do not. Testers and
forgers are classical programs here, with Module-LWE on samples for all places. -/
def QuantumBounds : Prop := Room p → ∀ [Fintype F.proof.In] [AddCommGroup F.proof.Out] (U : ℕ) (W : Type) [Fintype W] (K : ℕ)
  (A : Quantum.Adversary (onStreams S F names) U W K) (ext : Quantum.Extractor F.proof) ε q d n (addr : Γ.PK → Place),
  (∀ o e, F.place o e = addr e.1) → (∀ o w w' e, F.digest o w e = F.digest o w' e) → F.Faithful → Covered F names →
  (∀ T s, Quantum.QExtracts (F.at T s) ext ε) → A.Meets q d n →
  let M := A.machine ext; let Sh := A.shadow.machine
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  let uf (u : Fin U) := Γ.euf .closed (forger Sh (aim u) (· = u) u)
  let wide := (familyDigest p Place).wide (allNarrow p)
  (advantage Sh ≤ ε q d n + ∑ u, (lweOf S (tester M (aim u) (· = u) F.proof.rel) + uf u + wide)) ∧
  advantage Sh ≤ U * ε q d n + ∑ u, (lweOf S (tester Sh (aim u) (· = u) ⊤) + uf u + wide)
end Aggregate.Streams
