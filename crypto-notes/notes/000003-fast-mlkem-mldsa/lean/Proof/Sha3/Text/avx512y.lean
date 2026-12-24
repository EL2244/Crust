import Proof.Sha3.Final
import Proof.Text.avx512y
namespace PQ.Sha3.avx512y
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_avx512y", "fastpq_keccak_one168_avx512y", false, 8⟩
def zeros : Nat × List Init := Text.avx512y.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_avx512y", "fastpq_keccak_one168_avx512y", "keccak_one"], []
theorem checked : pair.checks zeros "avx512y" (Top.linked Text.avx512y) = true := by decide +kernel
end PQ.Sha3.avx512y
