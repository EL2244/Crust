import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Game
import Moulin.Proof.Signer.U.GSpec
import MoulinUnaided.Whole.KeyTests
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
open _root_.Common (Layer Game)
variable {G : Setup}

def Curved {ι : Type} (r : ℕ) (k : ι → Fp) (x : Party G → ι → Fp) : Prop := ∀ p, ∃ f : Polynomial Fp,
  f.degree < G.t r ∧ f.eval 0 = k p ∧ ∀ j ∈ G.on r \ G.C, f.eval (node j) = x j p
def veils (r : ℕ) (v : Points G) : Set Coin := {g | ¬ Curved r (fun p => (v none).1 (.inl p)) (fun j p => (v (some j)).1 (.inl p)) ∧
  Curved r (said g (v none)) fun j => said g (v (some j))}
def _root_.Moulin.Engine.Account.Off (a : Account G) : Prop := ∃ r ∈ a.t.to, ¬ Curved r 0 fun j p => (a.off j).1 (.inl p)
variable (ρ : Rules G)
def Tenth : Prop := ∀ (a : Account G) u out, a.L = (ρ.plan a.t).L → a.Ok out → (honest a.t.old).head? = some a.h → a.lo none = 0 →
  a.Agrees u u → ∀ r ∈ a.t.to, Curved r (said a.last.g (a.zero u)) fun j => said a.last.g (a.holds u j)
end Moulin.Engine.Maj

namespace MoulinUnaided.Box
open Classical Finset Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def State.but (s : State G) (l : List ℕ) : State G := { s with fair := ((s.stored ++ s.reports).map (·.2.run)).filter (· ∉ l) }
def offs : (x : Call G) → x.Reply → State G → State G → List ℕ → List ℕ
  | .keygen N, some _, s, _, l | .reshare _ _ N, some _, s, _, l =>
    if OnCurve N.ρ 0 fun j p => N.off j (.inl p) then l else s.runs.length :: l
  | _, _, _, _, l => l
def offGame (last : Unit → State G → X Bool) : Game Unit (Call.Reply (G := G)) Unit :=
  .on Ora.law (pure ((), .init, [])) (Moulin.Proof.FirmUp.noting answer offs) fun a s => last a (s.1.but s.2)
def KeyOff : Prop := ∀ (G : Setup) (A : Attacker G Unit), G.Ok →
  (offGame brokenAt).chance A ≤ (G.R + G.Rh) / 2 ^ 146 + checks G ∧ (offGame unfitAt).chance A ≤ checks G
end MoulinUnaided.Box
