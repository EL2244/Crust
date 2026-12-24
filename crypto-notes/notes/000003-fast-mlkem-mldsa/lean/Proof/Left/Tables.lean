import Proof.Left.Ignores
import Proof.Left.RowsSound
/-! # The side conditions on the tables of the targets -/
namespace PQ.Left

theorem kem_tables : ∀ B ∈ [Kem.avx2Build, Kem.avx512yBuild, Kem.avx512Build, Kem.zenBuild, Kem.neonBuild, Kem.sha3Build, Kem.v2Build, Kem.appleBuild],
    B.blunt = true ∧ plainNames B.wipe (kemRows B) = true := by decide +kernel

theorem dsa_tables : ∀ B ∈ [Dsa.avx2, Dsa.avx512y, Dsa.avx512, Dsa.zen, Dsa.neonB, Dsa.sha3, Dsa.v2, Dsa.apple],
    B.blunt = true ∧ plainNames B.wipe (dsaRows B) = true := by decide +kernel

end PQ.Left
