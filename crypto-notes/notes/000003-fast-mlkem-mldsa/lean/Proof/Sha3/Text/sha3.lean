import Proof.Sha3.Final
import Proof.Text.sha3
namespace PQ.Sha3.sha3
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_sha3", "fastpq_keccak_one168_sha3", true, 192⟩
def zeros : Nat × List Init := Text.sha3.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_sha3", "fastpq_keccak_one168_sha3", "keccak_one"], []
theorem checked : pair.checks zeros "sha3" (Top.linked Text.sha3) = true := by decide +kernel
end PQ.Sha3.sha3
