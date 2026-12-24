import MoulinCores.ReadsOn.Quantum.Proof
import MoulinCores.MainEnds
namespace MoulinCores.ReadsOn.Quantum.Main
theorem step : Step := Quantum.step
theorem quantum : Numbers := numbers_of MoulinCores.Main.quantumNumbers
theorem ends : Ends := ends_of MoulinCores.Main.quantumEnds
end MoulinCores.ReadsOn.Quantum.Main
