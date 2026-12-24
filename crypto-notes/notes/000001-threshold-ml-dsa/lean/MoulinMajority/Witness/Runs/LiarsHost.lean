import Common.Hops.Proof.LawVia
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Witness.Runs.Spec
open Common.Hop
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) {β γ : Type}

def φ (p : StateT (State G) X β) : Laws (later G g) β := fun s => (fixed g (p.run s.1)).map fun r => (r.1, r.2, s.2)

theorem φ_pure (a : β) : φ g (pure a : StateT (State G) X β) = pure a := by
  funext s; simp only [φ, StateT.run_pure, fixed_pure, PMF.pure_map]; rfl

theorem φ_bind (p : StateT (State G) X β) (f : β → StateT (State G) X γ) :
    φ g (p >>= f) = φ g p >>= fun a => φ g (f a) := by
  funext s
  simp only [φ, StateT.run_bind, fixed_bind]
  show _ = (PMF.map _ _).bind _
  rw [PMF.bind_map, PMF.map_bind]
  rfl

theorem φ_map (f : β → γ) (p : StateT (State G) X β) : φ g (f <$> p) = f <$> φ g p := by
  rw [map_eq_bind_pure_comp, φ_bind, map_eq_bind_pure_comp]
  congr 1; funext a; exact φ_pure g _

theorem fixed_sample_X (p : PMF β) : fixed g (sample p : X β) = p := PMF.bind_pure p

theorem φ_ite (c : Prop) [Decidable c] (p q : StateT (State G) X β) : φ g (if c then p else q) = if c then φ g p else φ g q := by
  split <;> rfl

abbrev μR : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
abbrev μL : Mode G (Laws (later G g)) := at' Task.plan g

theorem φ_table (w : World G) : φ g ((μR (G := G)).table w) = (μL g).table w := by
  funext s
  simp only [φ, μR, μL, mode, at', mode', Above.pick, realHooks, id, StateT.run, fixed_map, fixed_sample_X, PMF.map_comp]
  rfl

theorem φ_dith (w : World G) (a : PrepRun G) : φ g ((μR (G := G)).dither w a) = (μL g).dither w a := by
  funext s
  simp only [φ, μR, μL, mode, at', mode', Above.pick, realHooks, id, StateT.run, fixed_map, fixed_sample_X, PMF.map_comp]
  show _ = PMF.map _ (PMF.map _ _)
  rw [PMF.map_comp]; rfl

theorem φ_takes (t : Task G) (j : Party G) : φ g ((μR (G := G)).takes t j) = (μL g).takes t j := by
  funext s; simp only [φ, μR, μL, mode, at', mode', later, StateT.run, fixed_pure, PMF.pure_map]; rfl

theorem φ_first (w : World G) (a : PrepRun G) (κ : PrepResult G) : φ g ((μR (G := G)).firstCommit w a κ) = (μL g).firstCommit w a κ := by
  funext s
  simp only [φ, μR, μL, mode, at', mode', Bool.false_eq_true, false_and, if_false, StateT.run, fixed_map,
    fixed_pure, PMF.pure_map]
  have : ¬ ∃ n ∈ w.index a.transcript, n < 0 := by simp
  rw [if_neg this]; rfl

theorem φ_enter (e : Entry G) : φ g ((μR (G := G)).enter e) = (μL g).enter e := rfl
theorem φ_after (x : OnlineMove G) : φ g ((μR (G := G)).online x) = (μL g).online x := rfl
end MoulinMajority.Witness
