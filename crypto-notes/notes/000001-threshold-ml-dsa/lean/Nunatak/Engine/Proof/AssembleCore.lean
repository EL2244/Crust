import Nunatak.Engine.Proof.Assemble
import Nunatak.Engine.Proof.AssembleLateLaw
import Nunatak.Engine.Proof.SimHop.A1Main
import Nunatak.Engine.Proof.SimHop.A2Walk
/-! # The core of the simulation

The chain of hosts with every step proved: the real engine with random seeds and the engine over the planted hook agree on
live runs, and the core of the simulation follows. -/
namespace Nunatak.Engine.Assemble

theorem compactAgree : SimHop.CompactAgree := SimHop.compactAgree_of plantLaw_holds lateLaw_holds
/-- **The real engine with random seeds and the engine over the planted hook agree on live runs.** -/
theorem liveAgree : LiveAgree := liveAgree_of compactAgree SimHop.redrawAgree
/-- **The core of the simulation.** -/
theorem core : Core := core_of liveAgree
end Nunatak.Engine.Assemble
