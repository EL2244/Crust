-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.Roll`.
import MoulinHelped.Adaptive.Static.Proof.EndAll
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinHelped.Adaptive.Sim
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map serve_bind)
variable {G : Setup} {α : Type}

theorem keeps_lowered (ν : (z : Empty) → PMF (Nothing z)) (p : OverIdeal α) (T) : (lowered p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem sim_run (A : Adversary G Win) :
    (simulator G).run A () = (A ()).serve (host (mode Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2 := by
  have : (simulator G).run A () = aside (simulator G).ν
      (lowered ((A ()).serve (host (mode Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2)) := by
    rw [lowered, Hop.via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_lowered _ _ _)).trans ?_
  rw [Functor.map_map]
  exact id_map _

def boxHom (g : Oracles) : Hom (StateT (State G) OverIdeal) (Laws (onSign G g)) where
  f p s := (onBox G g (p s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  pure' a := by
    funext s
    exact PMF.pure_map _ _
  bind' p k := by
    funext s
    rw [show (p >>= k) s.1 = p s.1 >>= fun x => k x.1 x.2 from rfl, onBox_bind, PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    rfl
  map' k p := by
    funext s
    rw [show (k <$> p) s.1 = p s.1 >>= fun x => pure (k x.1, x.2) from rfl, onBox_bind, PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    exact congrArg _ (funext fun x => PMF.pure_map _ _)
theorem boxHom_carries (g : Oracles) : (boxHom (G := G) g).Carries (mode Sim.hooks firstCommit) (simMode g) := by
  constructor
  · intro w
    funext s
    simp only [simMode, mode', mode, boxHom, Above.pick, Sim.hooks, onBox_map, onBox_boxed, Up.fixed_sample, PMF.map_comp]
    rfl
  · intro w a
    funext s
    simp only [simMode, mode', mode, boxHom, Above.pick, Sim.hooks, onBox_map, onBox_boxed, Up.fixed_sample, PMF.map_comp,
      PMF.monad_map_eq_map]
    rfl
  · intro t j
    funext s
    exact (PMF.pure_map (fun r : (Bool × State G) × List KeyState => (r.1.1, r.1.2, r.2)) (((s.1.share t j).isSome, s.1), s.2)).symm
  · intro w a κ
    funext s
    simp only [simMode, mode, boxHom, onBox_map, PMF.map_comp]
    rfl
  · intro e
    rfl
  · intro x
    rfl

theorem unrolls_at (g : Oracles) (A : Adversary G Win) : fixed g ((idealGame G.caps).play ((simulator G).run A)) true =
    worth Task.plan (simMode g) (simPay g) (A ()) (GameState.init.2, []) := by
  let H := host (mode (Sim.hooks (G := G)) firstCommit)
  let B := MoulinMajority.IdealSigner.answer G.caps (MoulinMajority.IdealSigner.step G.caps)
  have e : (idealGame G.caps).play ((simulator G).run A) = (A ()).serve (Law.nest H B) (GameState.init, []) >>= fun r =>
      (Sim.last r.1 r.2.1.2).serve B r.2.2 >>= fun y => verdict y.1 y.2 := by
    rw [show (idealGame G.caps).play ((simulator G).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, sim_run, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc, H, B]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : GameState G × List KeyState) =>
    (Sim.last o z.1.2).serve B z.2 >>= fun y => verdict y.1 y.2) (A ()) (GameState.init, [])).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) (GameState.init, [])).symm
  · simp only [step, StateT.run]
    rw [(boxHom_carries g).answer Task.plan x z.1.1]
    simp only [boxHom, Law.nest, H, B, host, Up.fixed_map, PMF.map_comp]
    rw [show ∀ p : OverIdeal (x.Reply × GameState G), fixed g (p.serve (MoulinMajority.IdealSigner.answer G.caps (MoulinMajority.IdealSigner.step G.caps)) z.2) = onBox G g p z.2
      from fun _ => rfl, onBox_map, PMF.map_comp]
    rfl
  · rw [Up.fixed_bind]
    exact (bind_true _ _).symm
theorem unrolls : Unrolls := fun _ g A => unrolls_at g A
end MoulinHelped.Adaptive
