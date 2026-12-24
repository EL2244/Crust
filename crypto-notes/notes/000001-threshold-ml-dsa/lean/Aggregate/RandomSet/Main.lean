import Aggregate.RandomSet.Proof.Bounds
import Aggregate.RandomSet.Proof.OnDemand
import Aggregate.RandomSet.Proof.Readers
/-! The theorems on planting at a random set. The claims stand in `Aggregate.RandomSet.Statement` and the files under it. -/
namespace Aggregate.RandomSet
section
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} (M : F.Machine U)
  (addr : Γ.PK → Place) (coin : PMF Bool)
theorem twoLayer [Inhabited Γ.Sig] : TwoLayer M addr coin := Proof.twoLayer M addr coin
theorem counts [Inhabited Γ.Sig] : Counts M addr coin := Proof.counts M addr coin
theorem rates : Rates := Proof.rates
theorem contains : Contains F := Proof.contains
theorem coversFaithful : CoversFaithful F addr := Proof.coversFaithful addr
theorem meaning : Meaning F := Proof.meaning
theorem quantumBound [Inhabited Γ.Sig] [Fintype F.proof.In] [AddCommGroup F.proof.Out] (V : Type) [Fintype V] (K : ℕ) :
    QuantumBound F U V K := Proof.quantumBound F U V K
variable [Inhabited Γ.Sig] (E : Lazy.Pointwise D) (names : F.Sub → List Place) (B : Lazy.Reader F U)
theorem onDemand : OnDemand.TwoLayer E names B addr coin := OnDemand.Proof.twoLayer B addr coin
theorem countsOnDemand : OnDemand.Counts E names B addr coin := OnDemand.Proof.counts B addr coin
theorem readers {Y : Quantum.Tables.Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out]
    [AddCommGroup F.proof.Out] {V : Type} [Fintype V] {K : ℕ} (B : Quantum.Tables.Reader U Y V K) :
    Readers.Bound E addr coin B := Readers.Proof.bound B
theorem readerCounts {Y : Quantum.Tables.Layout F} (R : Quantum.Tables.Core U Y) :
    Readers.Counts E R addr coin ∧ Readers.NoTable E R addr coin := ⟨Readers.Proof.counts, Readers.Proof.noTable⟩
theorem readerLattices : Readers.Lattices addr coin := Readers.Proof.lattices
theorem latticesOnDemand : OnDemand.Lattices U addr coin := OnDemand.Proof.lattices addr coin
end
variable (Addr : Type) [Fintype Addr] (p : Digest.Family.Params) (X : Fips204.Xof) (b : Fips204.Bound) (U W n : ℕ)
  (ε : ℕ → ℝ) (addr : Common.Bytes → Addr) (coin : PMF Bool)
theorem locals : Locals Addr p := Proof.locals Addr p
theorem moduleBound : ModuleBound Addr X b U W n ε addr coin := Proof.moduleBound Addr X b U W n ε addr coin
theorem familyBound : FamilyBound Addr p X b U W n ε addr coin := Proof.familyBound Addr p X b U W n ε addr coin
end Aggregate.RandomSet
