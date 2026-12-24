import Refine.MoulinMajority.Statement.Sessions
import Refine.MoulinMajority.Statement.Values
open Common MoulinMajority
/-! # What it means that a call of the code takes the step of a session program

A claim names a relation between the states of the code and the programs that wait. The first call sets it up, and each
later call keeps it, on every string that comes in. So each byte that a party sends, each share that it stores and each
kind of abort are those of the model, and no call panics. -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {σ β τ : Type} (X : Tables)

/-- Where a session stands: it waits for a reply, it has stored its share and waits for the last echo, or it has ended. -/
inductive Stage (G : Setup) (β : Type) | waits (k : Waiting G β) | confirms (k : Waiting G β) | ended
abbrev Outcome (G : Setup) (β : Type) := Next (Except Halt (β × Here G))
/-- The first call gives the first message, or refuses. -/
def Starts (At : σ → Stage G β → Prop) (e : Outcome G β) (r : core.result.Result (σ × alloc.vec.Vec U8) Abort) : Prop := match e with
  | .wait m k _ => ∃ s v, r = .Ok (s, v) ∧ bytes v.val = m.getD [] ∧ At s (.waits k)
  | .done (.error h) l => ∃ a, r = .Err a ∧ Names a h l
  | .done (.ok _) _ => False
/-- A round gives the next message, ends with a share that keeps reads, ends with a result that ends reads, or aborts. -/
def Steps (At : σ → Stage G β → Prop) (keeps : τ → Stored → Prop) (ends : τ → Bytes → β → Here G → Prop) (e : Outcome G β)
    (r : core.result.Result (moulin_majority.Step τ) Abort × σ) : Prop := match e with
  | .wait m k l => match l.stored with
    | none => ∃ v, r.1 = .Ok (.Send v) ∧ bytes v.val = m.getD [] ∧ At r.2 (.waits k)
    | some x => ∃ y v, r.1 = .Ok (.Done y v) ∧ bytes v.val = m.getD [] ∧ keeps y x ∧ At r.2 (.confirms k)
  | .done (.ok (b, H)) l => ∃ y v, r.1 = .Ok (.Done y v) ∧ ends y (bytes v.val) b H ∧ At r.2 .ended ∧ l.stored = none
  | .done (.error h) l => ∃ a, r.1 = .Err a ∧ Names a h l ∧ At r.2 .ended ∧ l.stored = none
/-- The last call of key generation or resharing passes or aborts. -/
def Confirms (e : Outcome G (Last Unit)) (r : core.result.Result Unit Abort) : Prop := match e with
  | .done (.ok (b, _)) l => r = .Ok () ∧ l.stored = none ∧ b = .done () | .done (.error h) l => ∃ a, r = .Err a ∧ Names a h l ∧ l.stored = none
  | .wait .. => False
/-- The claims on round, and on a call out of turn. round gives the code's round on a reply and a seed. -/
structure Rounds (kem : Option Dig) (At : σ → Stage G β → Prop) (keeps : τ → Stored → Prop) (ends : τ → Bytes → β → Here G → Prop)
    (round : σ → Slice U8 → Array U8 64#usize → Result (core.result.Result (moulin_majority.Step τ) Abort × σ)) : Prop where
  waits : ∀ s k y seed l, At s (.waits k) → Given kem 3 [seed] l →
    round s y seed ⦃ Steps At keeps ends (next X (k (some (unframe (bytes y.val)))) l) ⦄
  ended : ∀ s y seed, At s .ended → round s y seed ⦃ r => r.1 = .Err .OutOfTurn ∧ At r.2 .ended ⦄
  stored : ∀ s k y seed l, At s (.confirms k) → Given kem 3 [seed] l → round s y seed ⦃ r => At r.2 .ended ∧
    match next X (k (some (unframe (bytes y.val)))) l with
    | .done (.error h) l' => ∃ a, r.1 = .Err a ∧ Names a h l' | _ => r.1 = .Err .OutOfTurn ⦄
structure Confirming (kem : Option Dig) (At : σ → Stage G (Last Unit) → Prop) (confirm : σ → Slice U8 → Result (core.result.Result Unit Abort)) : Prop where
  due : ∀ s k y l, At s (.confirms k) → Given kem 3 [] l → confirm s y ⦃ Confirms (next X (k (some (unframe (bytes y.val)))) l) ⦄
  early : ∀ s k y, At s (.waits k) ∨ At s .ended → confirm s y ⦃ r => r = .Err .OutOfTurn ⦄
/-- The session program p of party j on the task t, up to its first message. -/
def opening (p : Run G β) (j : Party G) (t : MoulinMajority.Task G) (parts : List Bytes) (l : Line) : Outcome G β :=
  next X (p.run (Here.begin j t parts)).run l
def ownKey (kem : Array U8 64#usize) : Bytes := (X.K.gen (_root_.Rust.fixed 64 kem.val)).1

end Refine.Moulin
