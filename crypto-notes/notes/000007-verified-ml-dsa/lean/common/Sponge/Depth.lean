import Sponge.Sim
/-! The cap on the paths of the simulator. -/
namespace MlDsa.Sponge
/-- The simulator follows paths of at most this many blocks, if m bounds the bytes of each message. -/
def depth (m : Nat) : Nat := 2 ^ 9 + m / 136
end MlDsa.Sponge
