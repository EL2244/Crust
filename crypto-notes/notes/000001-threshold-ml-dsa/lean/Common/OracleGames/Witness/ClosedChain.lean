import Common.OracleGames.Statement.ClosedChain
import Common.OracleGames.Witness.HashChain
import Common.Prog
import Common.Oracle
/-! # A witness and controls for the rule HashChain.Closed.Resists

Witness takes the game pair {0} {0} of Common.OracleGames.Witness.HashChain, whose witnesses have two entries, and a relay that passes marked
calls on at points off the part. NeedsClosed and NeedsNames each drop one of the two premises that this rule adds to the
rule of Common.OracleGames.Statement.HashChain. Each gives a game, a relay and a program that meet all other premises, with a chance above the number
that Counted gives, at which the rule itself holds.

What is not shown. No control here covers γ, ε, ν, linked, parts, the second half of last, the counts n and m, one call
for a marked call, or no call for another.
Common.OracleGames.Witness.HashChain and Common.OracleGames.Witness.HashChainRelay have such controls for the bound and the rule of Common.OracleGames.Statement.HashChain, and they are not carried
over to this rule. No control anywhere covers one, rest, l, the number of parts or the first half of last. The program
seen drops the answer to its marked call. -/
noncomputable section
namespace Common.HashChain.Closed.Wit
open Classical
open HashChain.Wit (Val pair)
variable {X Y T : Type}

/-- An adversary calls an oracle that k marks or one that k does not mark, or sends a message that names a point. -/
inductive Ask (X : Type) | marked (x : X) | plain | send (x : X)
def o (x : Ask X) : Bool := !(x matches .send _)
def k (x : Ask X) : Bool := x matches .marked _
/-- The relay passes a marked call on where pass holds, answers other calls by y₀, and looks at the point of a message. -/
def relay (pass : X → Bool) (y₀ : Y) : Relay (fun _ : Ask X => Y) fun _ : Probe X => Y :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .marked x, s => if pass x then .ask (.inl (.ask x)) fun y => .ret (y, s) else .ret (y₀, s)
    | .plain, s => .ret (y₀, s)
    | .send x, s => .ask (.inl (.look x)) fun y => .ret (y, s)⟩
/-- The number that Counted gives. -/
def value (q ν n m : ℕ) (γ ε : ℝ) : ℝ := m * ε + ((q + n) / 2 + ν * m) * (q + n) * γ
variable [Fintype Y] [Nonempty Y] (Γ : Game Unit X Y T) (W : Relay (fun _ : Ask X => Y) fun _ : Probe X => Y)
  (p : Prog (Ask X) (fun _ => Y) Unit)
/-- The two premises that the rule adds: the calls off the part, and no names there. -/
def off (c : Probe X) : Bool := c matches .ask _ && (Γ.part () c.point).isNone
def Unnamed : Prop := ∀ w x, Γ.part w x = none → Γ.names w x = ∅
/-- The premises on the relay, where a marks the calls by which it may answer a call. -/
def Fit (a : Probe X → Bool) (n m : ℕ) : Prop := W.Fits o a (fun _ => true) p 1 n ∧
  W.Fits o a (fun c => (Γ.part () c.point).isSome) p 1 m ∧ ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) (W.answer x s) 0
def won : ℝ := chance Γ fun _ => (fun _ => ()) <$> W.run p
/-- The program has q marked calls and meets the rule at the number of Counted, which is below 1. The game meets Ok, the
relay meets the counts, and its chance is above that number. -/
def Breaks (a : Probe X → Bool) (q ν n m : ℕ) (γ ε : ℝ) : Prop := let e := value q ν n m γ ε
  Law.Calls (fun x => o x && k x) p q ∧ Resists o k p ν n m γ ε e ∧ e < 1 ∧ Γ.Ok ⟨1, ν, ν, γ, fun _ => ε⟩ ∧
    Fit Γ W p a n m ∧ e < won Γ W p
/-- A message in the part, a marked call at the point that its answer names, a plain call, and a message at that point. -/
def seen : Prog (Ask (Option Val)) (fun _ => Val) Unit := .ask (.send none) fun y => .ask (.marked (some y)) fun _ =>
  .ask .plain fun _ => .ask (.send (some y)) fun _ => .ret ()
/-- All premises hold, with two looks and one of them in the part, and not with fewer. The rule holds at 17/64, and the
relay's chance makes it fail at 1/32. -/
def Witness : Prop := let Γ := pair {0} {0}; let W := relay (Y := Val) Option.isSome 0
  Γ.Ok ⟨1, 1, 1, 1 / 32, fun _ => 1 / 32⟩ ∧ Unnamed Γ ∧ Fit Γ W seen (off Γ) 2 1 ∧ ¬ Fit Γ W seen (off Γ) 1 1 ∧
    ¬ Fit Γ W seen (off Γ) 2 0 ∧ ¬ Law.Calls (fun x => o x && k x) seen 0 ∧ 1 / 32 < won Γ W seen ∧
    Resists o k seen 1 2 1 (1 / 32) (1 / 32) (17 / 64) ∧ ¬ Resists o k seen 1 2 1 (1 / 32) (1 / 32) (1 / 32)
/-- A relay that passes one call into the part breaks the number for a share of 1/2. -/
def NeedsClosed : Prop := ∃ (Γ : Game Unit Bool (Fin 32 × Bool) (Fin 32)) (p : Prog (Ask Bool) (fun _ => Fin 32 × Bool) Unit),
  Unnamed Γ ∧ Breaks Γ (relay (fun _ => true) (0, false)) p (· matches .ask _) 1 0 1 1 (1 / 32) (1 / 2)
/-- A game with names off the part breaks the number, with 35 looks, 32 names a point and a chance of 1/8,192 a head. -/
def NeedsNames : Prop := ∃ (X Y T : Type) (_ : Fintype Y) (_ : Nonempty Y) (Γ : Game Unit X Y T) (y₀ : Y)
  (p : Prog (Ask X) (fun _ => Y) Unit), Breaks Γ (relay (fun _ => false) y₀) p (off Γ) 0 32 35 1 (1 / 8192) (1 / 64)
end Common.HashChain.Closed.Wit
