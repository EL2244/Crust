import Seed.Statement.Prob
/-! # A key encapsulation mechanism on coins, and IND-CCA -/
noncomputable section
namespace Seed
open Classical Common

/-- A KEM whose algorithms are functions of their coins, as ML-KEM's internal algorithms are. -/
structure Kem (Sd Cn EK DK C K : Type) where
  keygen : Sd → EK × DK
  encaps : EK → Cn → C × K
  decaps : DK → C → K

variable {Sd Cn EK DK C K : Type} [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype K] [Nonempty K]
/-- IND-CCA of the KEM for B, on a key seed, coins and a uniform u that stands for the key unless real. The oracle
decapsulates every ciphertext but the challenge's, on which it answers one fixed key in both worlds. -/
def Kem.cca (kem : Kem Sd Cn EK DK C K) (B : EK → C × K → Prog C (fun _ => K) Bool) (real : Bool) : ℝ :=
  odds (fun (d : Sd × Cn × K) c =>
      if c = (kem.encaps (kem.keygen d.1).1 d.2.1).1 then Classical.choice ‹Nonempty K› else kem.decaps (kem.keygen d.1).2 c)
    (fun d => let x := kem.encaps (kem.keygen d.1).1 d.2.1
      B (kem.keygen d.1).1 (x.1, if real then x.2 else d.2.2)) fun b _ => b
/-- The chance that decapsulation of an honest encapsulation fails. FIPS 203 (Table 1) gives 2^-174.8 for ML-KEM-1024,
which is not proved here. A bound that holds this term counts it at least once for each honest encapsulation. -/
def Kem.fails (kem : Kem Sd Cn EK DK C K) : ℝ := share fun d : Sd × Cn =>
  kem.decaps (kem.keygen d.1).2 (kem.encaps (kem.keygen d.1).1 d.2).1 ≠ (kem.encaps (kem.keygen d.1).1 d.2).2
end Seed
