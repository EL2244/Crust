import Nunatak.Engine.Keygen.Main
import Nunatak.Engine.Keygen.Proof.Wire.Top
import Refine.Nunatak.Proof.Keygen.Top
import Refine.Nunatak.Proof.Keygen.Game.Frame
import Refine.Nunatak.Proof.Keygen.Game.Step
/-! # The game of key generation on the code -/
namespace Refine.Nunatak.Keygen.Game

theorem returned : Returns := returns generates
theorem carried : Carried := carried_of (steps generates)
theorem secure_from (h : Nunatak.Engine.Keygen.Wire.Realizes) : Secure := secure_of_steps (steps generates) h
theorem secure : Secure :=
  secure_from (Nunatak.Engine.Keygen.Wire.realizes_of Nunatak.Engine.Keygen.simulation)
theorem secureRead : SecureRead := secureRead_of carried counted Nunatak.Engine.Keygen.wireRealizationRead

end Refine.Nunatak.Keygen.Game
