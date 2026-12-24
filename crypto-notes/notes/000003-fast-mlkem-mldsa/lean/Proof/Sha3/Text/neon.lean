import Proof.Sha3.Final
import Proof.Text.neon
namespace PQ.Sha3.neon
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_neon", "fastpq_keccak_one168_neon", true, 192⟩
def zeros : Nat × List Init := Text.neon.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_neon", "fastpq_keccak_one168_neon", "keccak_one"], []
theorem checked : pair.checks zeros "neon" (Top.linked Text.neon) = true := by decide +kernel
end PQ.Sha3.neon
