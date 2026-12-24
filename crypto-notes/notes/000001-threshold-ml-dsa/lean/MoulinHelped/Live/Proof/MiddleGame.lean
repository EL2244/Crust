import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Live.Proof.PlainMid
import MoulinHelped.Proof.EndHom
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.Settle
import MoulinHelped.Proof.Simulation.ShapeDigest
/-! # Liveness of helped Moulin: the middle game as one program

The middle game draws, at the first commit of each session, its outputs from their ideal laws, and its parties then
compute on these true values. Here it is written as one program whose oracles are drawn as they are asked, and the
chance of any event of the adversary's output in the protocol's game is bounded by the samplers' factor times its
chance there, plus the check's error. -/
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Moulin.Engine (nth)
variable {G : Setup}

def pickX {β : Type} (p : PMF β) : StateT (State G × Bool) X β := fun s => (·, s) <$> sample p
def midFirst (w : World G) (a : PrepRun G) (κ : PrepResult G) : StateT (State G × Bool) X (Party G → OutputShares) := do
  let v ← (if ¬ w.Sound Task.plan a.transcript then fun s => pure (0, (s.1, true))
    else if ∃ n ∈ w.index a.transcript, n < G.maxRuns then pickX (do pure (w.added a κ (← w.idealOn Task.blurred a κ) (← unif (Table G))))
    else pure 0 : StateT (State G × Bool) X (Party G → OutputShares))
  let u ← pickX (each 1301 fun _ => gauss sW)
  pure (v + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0))
def middleMode : Mode G (StateT (State G × Bool) X) where
  table _ := pickX (unif _)
  dither _ a := pickX (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow)
  takes t j s := pure ((s.1.share t j).isSome, s)
  firstCommit := midFirst
  enter e s := (fun r => (r.1, r.2, s.2)) <$> State.enter midHooks e s.1
  online x s := (fun r => (r.1, r.2, s.2)) <$> State.answer midHooks x s.1

def midHom (g : Oracles) : Hom (StateT (State G × Bool) X) (Laws (laterOn G g midHooks)) where
  f p s := fixed g (p s)
  pure' a := by funext s; rfl
  bind' p k := by
    funext s
    exact fixed_bind g (p s) fun x => k x.1 x.2
  map' k p := by
    funext s
    exact fixed_bind g (p s) fun x => pure (k x.1, x.2)

theorem midHom_pick (g : Oracles) {β : Type} (p : PMF β) : (midHom (G := G) g).f (pickX p) = (laterOn G g midHooks).pick p := by
  refine funext fun (s : State G × Bool) => ?_
  show fixed g ((·, s) <$> sample p) = p.map (·, s)
  rw [fixed_map]
  exact congrArg _ (PMF.bind_pure p)

theorem midHom_lose (g : Oracles) : (midHom (G := G) g).f (fun s : State G × Bool => (pure ((0 : Party G → OutputShares), (s.1, true)) : X _)) =
    fun s => pure (0, (laterOn G g midHooks).lose s) := rfl

theorem midHom_carries (g : Oracles) : (midHom (G := G) g).Carries middleMode (midMode g) := by
  constructor
  · intro w; exact (midHom_pick g _).symm
  · intro w a; exact (midHom_pick g _).symm
  · intro t j; rfl
  · intro w a κ
    simp only [middleMode, midFirst, (midHom g).bind', (midHom g).pure', midHom_pick, apply_ite (midHom (G := G) g).f, midHom_lose,
      midMode, midOn, mode', true_and]
    rfl
  · intro e; refine funext fun (s : State G × Bool) => ?_
    exact (fixed_map ..).symm
  · intro x; refine funext fun (s : State G × Bool) => ?_
    exact (fixed_map ..).symm

def middleHost (x : Move G) (z : World G × State G × Bool) : X (x.Reply × World G × State G × Bool) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (answer Task.plan middleMode x z.1).run z.2
def middleGame {α : Type} (A : Adversary G α) (last : α → World G × State G × Bool → X Bool) : X Bool :=
  (A ()).serve middleHost (World.empty, GameState.init.2, false) >>= fun r => last r.1 r.2

theorem worth_mid_fixed {α : Type} (g : Oracles) (A : Adversary G α) (last : α → State G × Bool → X Bool) :
    worth Task.plan (midMode g) (fun o s => fixed g (last o s) true) (A ()) (GameState.init.2, false) = fixed g (middleGame A fun o z => last o z.2) true := by
  unfold middleGame
  rw [fixed_run g middleHost (fun a z => last a z.2) (A ()) (World.empty, GameState.init.2, false)]
  unfold worth
  congr 1
  funext x z
  simp only [step, middleHost, fixed_map, StateT.run]
  rw [(midHom_carries g).answer Task.plan x z.1]
  rfl

end MoulinHelped.Live
