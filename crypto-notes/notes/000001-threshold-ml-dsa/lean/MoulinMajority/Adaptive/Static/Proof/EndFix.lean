-- Counterpart under static corruption: `MoulinMajority.Proof.EndFix`.
import Common.Hops.Proof.LawVia
import MoulinMajority.Adaptive.Static.Model.Steps
import MoulinMajority.Adaptive.Static.Proof.EndHom
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def fixHom (g : Oracles) : Hom (StateT (State G) X) (Laws (later G g)) where
  f p s := (fixed g (p s.1)).map fun r => (r.1, r.2, s.2)
  pure' a := by
    funext s
    exact PMF.pure_map _ _
  bind' p k := by
    funext s
    rw [show (p >>= k) s.1 = p s.1 >>= fun x => k x.1 x.2 from rfl, fixed_bind]
    rw [PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    rfl
  map' k p := by
    funext s
    rw [show (k <$> p) s.1 = p s.1 >>= fun x => pure (k x.1, x.2) from rfl, fixed_bind]
    rw [PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    exact congrArg _ (funext fun x => PMF.pure_map _ _)

theorem fixHom_carries (g : Oracles) :
    (fixHom (G := G) g).Carries (mode realHooks fun _ _ _ => pure 0) (mode' Task.plan (later G g) false World.ideal 0) := by
  have fs {β : Type} (p : PMF β) : fixed g (sample p : X β) = p := PMF.bind_pure p
  constructor
  · intro w
    funext s
    simp only [mode', mode, fixHom, Above.pick, realHooks, id, fixed_map, fs, PMF.map_comp]
    rfl
  · intro w a
    funext s
    simp only [mode', mode, fixHom, Above.pick, realHooks, id, fixed_map, fs, PMF.map_comp, PMF.monad_map_eq_map]
    rfl
  · intro t j
    funext s
    exact (PMF.pure_map (fun r => (r.1, r.2, s.2)) ((s.1.share t j).isSome, s.1)).symm
  · intro w a κ
    funext s
    simp only [mode', Bool.false_eq_true, false_and, if_false, Nat.not_lt_zero, and_false, exists_false]
    exact (PMF.pure_map (fun r => (r.1, r.2, s.2)) ((0 : Party G → OutputShares), s.1)).symm
  · intro e
    rfl
  · intro x
    rfl
end MoulinMajority.Adaptive
