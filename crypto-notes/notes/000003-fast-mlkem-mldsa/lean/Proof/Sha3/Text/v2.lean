import Proof.Sha3.Final
import Proof.Text.v2
namespace PQ.Sha3.v2
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_v2", "fastpq_keccak_one168_v2", true, 192⟩
def zeros : Nat × List Init := Text.v2.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_v2", "fastpq_keccak_one168_v2", "keccak_one"], []
theorem checked : pair.checks zeros "v2" (Top.linked Text.v2) = true := by decide +kernel
end PQ.Sha3.v2
