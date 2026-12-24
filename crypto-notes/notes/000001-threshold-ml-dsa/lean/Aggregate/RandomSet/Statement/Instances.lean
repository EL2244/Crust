import Aggregate.RandomSet.Statement
import Aggregate.Statement.Family
import Aggregate.Statement.Quantum
/-! # The random set for ML-DSA-65, for the digests, and for quantum adversaries -/
noncomputable section
namespace Aggregate.RandomSet
open Classical Common Form Fips204
variable (Addr : Type) [Fintype Addr] (p : Digest.Family.Params)
/-- The digest over the module, on streams, and each digest of the family, on tables of matrices, are local, so `Meaning` applies to them. -/
def Locals : Prop := Local (moduleDigest Addr) ∧ Local (familyDigest p Addr)

variable (X : Xof) (b : Bound) (U W n : ℕ) (ε : ℕ → ℝ) (addr : Bytes → Addr) (coin : PMF Bool)
/-- **The module digest:** extraction, two steps on the digest's Module-LWE (rank 16, a modulus of 46 bits and two samples
for each address, which is not ML-DSA's own instance), the inner game on sets and EUF-CMA of ML-DSA-65. -/
def ModuleBound : Prop := ∀ (F : Form (mldsa65 X b) (moduleDigest Addr)) (A : F.Adversary U),
  Covers F addr W → F.proof.Extracts ε → Hashes A n → 0 < rate coin → rate coin < 1 →
  advantage A.machine ≤ ε n + loss (rate coin) W U * (mlwe (tester A.machine addr coin) + inner (player A.machine addr coin)) +
    loss (rate coin) W U * rate coin * ∑ u, (mldsa65 X b).euf .closed (forger A.machine addr coin u)
/-- **Each digest of the family,** the ring digest among them, on tables of matrices. -/
def FamilyBound : Prop := ∀ (F : Form (mldsa65 X b) (familyDigest p Addr)) (A : F.Adversary U),
  Covers F addr W → F.proof.Extracts ε → Hashes A n → 0 < rate coin → rate coin < 1 →
  advantage A.machine ≤ ε n + loss (rate coin) W U *
    (familyLwe p (tester A.machine addr coin) + inner (player A.machine addr coin)) +
    loss (rate coin) W U * rate coin * ∑ u, (mldsa65 X b).euf .closed (forger A.machine addr coin u)

/-- **Quantum adversaries,** read as in `Aggregate.Statement.Quantum`. One more cost stays outside: each read of the table in
superposition must test whether its address is in the set. `Meets` counts hash calls alone, so `Counts` needs its own
premise on the machine. -/
def QuantumBound {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D)
    [Fintype F.proof.In] [AddCommGroup F.proof.Out] (U : ℕ) (V : Type) [Fintype V] (K : ℕ) : Prop :=
  ∀ (A : Quantum.Adversary F U V K) ext ε q d n addr coin W, Covers F addr W → Quantum.QExtracts F.proof ext ε →
    A.Meets q d n → 0 < rate coin → rate coin < 1 → let M := A.machine ext
    advantage A.shadow.machine ≤ ε q d n + loss (rate coin) W U * (D.gap (tester M addr coin) + inner (player M addr coin)) +
      loss (rate coin) W U * rate coin * ∑ u, Γ.euf .closed (forger M addr coin u)
end Aggregate.RandomSet
