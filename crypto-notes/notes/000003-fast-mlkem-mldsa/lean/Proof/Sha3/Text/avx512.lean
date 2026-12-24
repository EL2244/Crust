import Proof.Sha3.Final
import Proof.Text.avx512
namespace PQ.Sha3.avx512
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_avx512", "fastpq_keccak_one168_avx512", false, 8⟩
def zeros : Nat × List Init := Text.avx512.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_avx512", "fastpq_keccak_one168_avx512", "keccak_one"], []
theorem checked : pair.checks zeros "avx512" (Top.linked Text.avx512) = true := by decide +kernel
end PQ.Sha3.avx512
