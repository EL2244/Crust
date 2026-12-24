import Gyre.Async.Witness.Chance.Clean
import Gyre.Async.Witness.Chance.Once
import Gyre.Async.Witness.Chance.Run
open Gyre.Async.Game
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.Game.Wit Gyre.Async.JoinRun Gyre.Async.Coupling
theorem calm [Pick] (σ) (h : Kg.Steps Wit.ctx .none .init σ) : Calm Wit.ctx σ where
  once _ hx _ _ _ _ a b e := made_once h.reach hx a b e
  net _ hg _ hy _ e := net_fixed ctx_good ctx_cor h hg hy e
  read _ hg _ _ _ hv := read_fixed ctx_good ctx_cor h hg hv
  good _ hg _ hx _ _ _ _ ha := good_fixed ctx_good ctx_cor h hg hx ha
theorem reachesEach : ReachesEach := each_of calm
theorem reaches : Reaches := reaches_of reachesEach
theorem ran : Ran := ran_of calm
end Gyre.Async.Digests.Witness
