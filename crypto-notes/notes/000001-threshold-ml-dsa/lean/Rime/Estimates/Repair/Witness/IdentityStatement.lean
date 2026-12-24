import Rime.Estimates.Repair.Statement.IdentityClaims
import Rime.Estimates.Repair.Statement.IdentityClosed
import Rime.Estimates.Repair.Witness.Idle.Spec
import Rime.Estimates.Repair.Witness.Live.Spec
/-! # Keys from seeds and repair, hedged identity keys: witnesses and a control

The witnesses use toy primitives. The win is by luck, after key generation and with no session, on typed points. -/
open Rime.Estimates.Bound Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Reductions
open Rime.Model.Identity (Rarely)
/-- With f corrupt parties and a signer of identity keys that never gives up, a Hedged adversary wins with positive
chance. -/
def WinsAt (ρ : Row) (f : ℕ) : Prop := ∃ (W : World ρ.n) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n), Live.Fair W ρ.t f ∧ Fit U dl ∧
  Rarely W.identity 0 ∧ ∀ (M : Caps) c, ∃ A N, Hedged A ∧ Sends Call.isOra A N ∧ 0 < (Plain.game (M := M) (signer ρ W) c).chance A
/-- The win, at one row with estimates and at each stock row, for each number of corrupt parties under T. -/
def Wins : Prop := (∃ ρ ∈ rows, ρ.dist ≠ .uniform ∧ ∀ f < ρ.t, WinsAt ρ f) ∧ ∀ ρ ∈ rows, ρ.dist = .uniform → ∀ f < ρ.t, WinsAt ρ f
/-- At each row and each count g of runs, with T - 1 corrupt parties, an adversary that does nothing meets the premises of
the number. -/
def Idle [Caps] (p : Route) : Prop := ∀ g, ∀ ρ ∈ rows, ∃ (W : World ρ.n) (U : PieceSet (setting ρ W)) (dl : Fin ρ.n) (A : Foe (signer ρ W))
  (d : W.identity.Sig), #W.C = ρ.t - 1 ∧ Fit U dl ∧ Runs.Full W g ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Hedged A.shadow ∧
    Rarely W.identity 0 ∧ ∀ c, Hard p U dl c d A.shadow 0 0
/-- An adversary on both hashes that does nothing is Hedged, and the advantages 0 cover it, if decapsulation never fails. -/
def IdleBoth [Caps] : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Encoding.Wire (setting ρ W)) (f : Forgery (setting ρ W)), Live.Sound W →
  let A : Outer w := fun _ => .ret f; HedgedBoth A ∧ ∀ d U dl c ε, Covers d U dl c (direct A) ε Closed.nothing
/-- Each adversary becomes Hedged when its calls pass through hedge. -/
def Served : Prop := ∀ (G : Setting) (T : Signer G), (∀ A : Attacker T, Hedged fun vk => (A vk).via hedge) ∧
  ∀ (C : Whole.Coding T) (A : Wide.Both C), HedgedBoth (C := C) fun vk => (A vk).via (hedgeBoth C)
/-- An adversary that names rnd = 0 in an acknowledgement is not Hedged, on typed points or on both hashes. -/
def Named : Prop := ∀ (G : Setting) (T : Signer G) j gid (f : Forgery G),
  (¬ Hedged (T := T) fun _ => (fun _ => f) <$> call (Call.away j (.ack gid 0))) ∧ ∀ C : Whole.Coding T,
    ¬ HedgedBoth (C := C) fun _ => (fun _ => f) <$> call (Wide.Ask.send (Whole.Ask.send (.away j (.ack gid 0)) trivial) nofun)
/-- The witnesses and the control. -/
def Witnessed : Prop := Wins ∧ (∀ [Caps], Idle Bound.tested ∧ Idle digested ∧ IdleBoth) ∧ Served ∧ Named
end Rime.Estimates.Repair.Identity
