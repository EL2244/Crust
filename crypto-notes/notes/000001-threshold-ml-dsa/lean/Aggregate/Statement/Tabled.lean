import Aggregate.Statement.Quantum
/-! # Proofs whose transcript does not hold the table

A verifier may read matrices from the table, while its transcript binds all of the statement that the table and the
set-up's salt do not fix. A prover that chose the table along with its proof could then cheat, but in the game table and
salt are fixed first. So extraction at each table and salt is enough, which asks less than `Extracts`. These claims take
the place of `Extraction` and `Soundness` beside the bounds for machines, as for flat Moraine with a digest.
Provers know the table, may know its trapdoor and are bounded in hash calls alone, so extraction must rest on the hash.
The prover in the proof makes all keys and plays the honest parties around the adversary. -/
noncomputable section
namespace Aggregate
open Common Form

/-- The same system, where only the statements that meet `ok` need a witness. -/
abbrev ProofSystem.on {Stmt : Type} (S : ProofSystem Stmt) (ok : Stmt → Prop) : ProofSystem Stmt :=
  { S with rel := fun x w => ok x → S.rel x w }
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
/-- The system on the statements that the verifier writes from the table `T` and the salt `s`. -/
abbrev Form.at (T : D.Table) (s : F.Salt) : ProofSystem F.Stmt := F.proof.on fun x => ∃ o, x = F.stmt T s o

/-- **The proof system's terms,** from extraction at each table and salt, for `n` classical calls and each planted place. -/
def Tabled : Prop := ∀ (A : F.Adversary U) n ε, (∀ T s, (F.at T s).Extracts ε) → Hashes A n →
  unextracted A.machine ≤ ε n ∧ ∀ aim, unsound A.machine aim ≤ ε n
/-- The same for a quantum adversary. -/
def Quantum.Tabled [Fintype F.proof.In] [AddCommGroup F.proof.Out] (W : Type) [Fintype W] (K : ℕ) : Prop :=
  ∀ (A : Quantum.Adversary F U W K) (ext : Quantum.Extractor F.proof) ε q d n,
    (∀ T s, Quantum.QExtracts (F.at T s) ext ε) → A.Meets q d n →
    unextracted (A.machine ext) ≤ ε q d n ∧ ∀ aim, unsound A.shadow.machine aim ≤ ε q d n
end Aggregate
