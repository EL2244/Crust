import Proof.Sha3.Final
import Proof.Text.apple
namespace PQ.Sha3.apple
open NistP.Edge
def pair : Pair := ⟨"fastpq_keccak_one136_apple", "fastpq_keccak_one168_apple", true, 176⟩
def zeros : Nat × List Init := Text.apple.data.headD default
def part : Program := pair.part zeros
quiet_plan plan for part, [("absorb_at", []), ("squeeze_at", [])], ["fastpq_keccak_one136_apple", "fastpq_keccak_one168_apple", "keccak_one"], []
theorem checked : pair.checks zeros "apple" (Top.linked Text.apple) = true := by decide +kernel
end PQ.Sha3.apple
