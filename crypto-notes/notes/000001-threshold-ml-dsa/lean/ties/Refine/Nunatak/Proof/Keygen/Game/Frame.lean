import Refine.Nunatak.Proof.Keygen.Game.Mean
import Refine.Nunatak.Proof.Keygen.Game.Returns
import Refine.Nunatak.Proof.Keygen.Game.Counted
/-! # The bound on the code, from the moves -/
namespace Refine.Nunatak.Keygen.Game

theorem secure_of_steps (S : Steps) (r : Nunatak.Engine.Keygen.Wire.Realizes) : Secure := secure_of (carried_of S) counted r

end Refine.Nunatak.Keygen.Game
