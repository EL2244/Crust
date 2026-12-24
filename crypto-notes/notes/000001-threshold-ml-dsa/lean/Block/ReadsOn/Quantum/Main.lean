import Block.ReadsOn.Quantum.Proof
import Block.Plain.Quantum.Main
namespace MoulinBlock.ReadsOn.Quantum.Main
theorem step : Step := Quantum.step
theorem quantum : Lines := lines_of Block.Plain.Quantum.Main.secure
end MoulinBlock.ReadsOn.Quantum.Main
