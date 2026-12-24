import Proof.Sha3.Final
import Proof.Text.avx2
namespace PQ.Sha3.avx2
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_avx2", "fastpq_keccak_one168_avx2", false, 56⟩
def zeros : Nat × List Init := Text.avx2.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_avx2", "fastpq_keccak_one168_avx2", "keccak_one"], []
theorem checked : pair.checks zeros "avx2" (Top.linked Text.avx2) = true := by decide +kernel
end PQ.Sha3.avx2
