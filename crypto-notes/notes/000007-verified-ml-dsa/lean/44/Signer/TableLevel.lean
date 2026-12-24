import Orc.EnvDef
/-! The number of entries of the matrix. -/
namespace MlDsa.Signer.Once
open Skel Problems
def entries : Nat := 16
theorem entries_le : entries ≤ 64 := by decide
theorem matLaw_eq : matLaw = (draws (unifNat 8380417) 0 (entries * 256)).map matOf := rfl
theorem padLaw_eq : Orc.padLaw = prodF (fun _ => iid (Orc.octets 1024) entries) (fun _ => []) (FinSum.univ Rho) := rfl
end MlDsa.Signer.Once
