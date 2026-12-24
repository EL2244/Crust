import Graupel.Keygen.Links.Proof.Top
import Graupel.Keygen.Links.Proof.Lays
import Graupel.Keygen.Links.Proof.Flattens
import Graupel.Keygen.Links.Proof.Switches
import Graupel.Keygen.Links.Proof.Delays
import Graupel.Keygen.Links.Proof.NamedPads
import Graupel.Keygen.Links.Proof.Planted
import Graupel.Keygen.Links.Proof.Vows
import Graupel.Keygen.Links.Proof.Starts
import Graupel.Keygen.Links.Proof.Spare
import Graupel.Keygen.Links.Proof.Simulates
import Graupel.Keygen.Links.Proof.Tidy
import Graupel.Keygen.Links.Proof.Opens
import Graupel.Keygen.Links.Proof.Costs
import Graupel.Keygen.Links.Proof.Keys
import Graupel.Keygen.Links.Proof.Encodes
import Graupel.Keygen.Links.Proof.Derived
import Graupel.Keygen.Links.Proof.Stored
import Graupel.Keygen.Links.Proof.ManyGuess
import Graupel.Keygen.Links.Proof.ManyCosts
/-! # Graupel's key generation on real messages in rounds 23 to 32: the theorems -/
namespace Graupel.Keygen.Links.Main
theorem keys : Keys := Links.keys
theorem derives : Derives := Links.derives
theorem encodes : Encodes := Links.encodes
theorem on_random : OnRandom :=
  onRandom opens tidy lays (hides Vows.claim) delays (plants Named.claim Prints.claim Plant.claim) flattens (simulates spare) starts
theorem to_ideal : ToIdeal := toIdeal keys on_random
theorem costs : Costs := Links.costs
theorem solvers : Solvers := Links.solvers
theorem unforgeable : Unforgeable := Links.unforgeable to_ideal costs
theorem figure : Figure := Links.figure
theorem stores : Stores := Ending.stores
theorem echoes : Echoes := Ending.echoes
theorem guess : Guess := Links.guess
theorem guess_costs : GuessCosts := guessCosts
end Graupel.Keygen.Links.Main
