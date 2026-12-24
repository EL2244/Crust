import Moulin.Proof.Chain.WitSpec
import MoulinMajority.Model.IdealSigner
/-! # Witnesses for the ideal signer

All caps, orders of calls and tests can be met, wins can occur by luck at A = 0 and s = 0, and the test on μ takes one
caller's win away. -/
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Shared.Games Common
open Common (Game Sends)
/-- The ideal signer with no test that μ is new. -/
def loose (C : Caps) : Game Unit Call.Reply Output :=
  .on Ora.law (pure ((), [])) (answer C (step C)) fun o l => verdict o (l.map fun k => { k with tries := ⟨[], []⟩ })
/-- A caller that makes a key, runs one resharing, signs m with one attempt, and hands in the signature with no hint. -/
def honest (cls : Moulin.Proof.Class) (a : Both Moulin.Fp) (m : Bytes) : OptionT (Prog Call Call.Reply) (Bytes × Sig) := do
  let step (x : Step) : OptionT (Prog Call Call.Reply) x.Value := .mk (call (Call.under 0 x))
  let hash (y : Bytes) : Prog Call Call.Reply Out := call (Call.ora (.h y))
  discard (OptionT.mk (call (Call.key cls))); discard (step (.mask 0 0))
  let rho := rhoOf (← step (.seed 0)); discard (step (.sums 0)); let T := reduced (← step .publish).2
  discard (step (.mask 1 0)); discard (step (.seed 1)); discard (step (.sums 1))
  discard (step (.use (.block 0 fun _ => a))); let w ← step (.use (.commit 0 0 m 0))
  let A ← OptionT.lift (call (Call.ora (.a rho))); let mu ← OptionT.lift (digest hash ⟨rho, A, high T⟩ m)
  let p ← OptionT.mk (pickOffset cls.row hash A mu (enc' 14 w)); discard (step (.use (.test 0 0 p.c)))
  let z ← OptionT.mk (Option.join <$> (step (.use (.release 0 0))).run)
  pure (m, ⟨p.ct, z + shiftOf p.k, fun _ => false⟩)
/-- That caller, with its signature as the forgery under key 0. -/
def handed (p : OptionT (Prog Call Call.Reply) (Bytes × Sig)) : Caller := fun _ => (fun f => ⟨f.map (0, ·), []⟩) <$> p.run
/-- At each parameter set the replies can make a signature that Verify accepts, and the test on μ gives it no win. -/
def Answers : Prop := ∀ cls m, ∃ a, 0 < (loose few).chance (handed (honest cls a m)) ∧
  (idealGame few).chance (handed (honest cls a m)) = 0
/-- One caller meets the premises of the classical and of the quantum claim and wins by a forgery, and one wins by a key. -/
def Wins : Prop := ∀ forgery : Bool, ∃ (B : Quantum.Attacker Unit Call Call.Reply Output) (h M : ℕ),
  B.Caps Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls Call.isOra (B.shadow i) (h + 1)) ∧ Sends Call.isOra B.shadow M ∧
  (∀ i, Leaves (fun o => if forgery then o.guesses = [] else o.forgery = none) (B.shadow i)) ∧ 0 < (idealGame few).chance B.shadow
/-- Both witnesses for the ideal signer. -/
def Witnesses : Prop := Answers ∧ Wins
end MoulinMajority.Reduction
