import Aggregate.Kernel.Proof.Frobenius
import Aggregate.Kernel.Proof.Schedule
open Aggregate.Iop.Fidelity.Paths

namespace Aggregate.Iop.Fidelity.Kernel

theorem sched_eq (c : Pins.Cls) : sched c = c.sched := by
  have : cantor = cantor.take 64 := (List.take_of_length_le (by simp [cantor])).symm
  rw [sched, funfrob_fun, fcantor_eq, this]; rfl

end Aggregate.Iop.Fidelity.Kernel
