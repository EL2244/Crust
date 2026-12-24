import Proof.Sha3.Final
import Proof.Text.zen
namespace PQ.Sha3.zen
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_zen", "fastpq_keccak_one168_zen", false, 8⟩
def zeros : Nat × List Init := Text.zen.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_zen", "fastpq_keccak_one168_zen", "keccak_one"], []
theorem checked : pair.checks zeros "zen" (Top.linked Text.zen) = true := by decide +kernel
end PQ.Sha3.zen
