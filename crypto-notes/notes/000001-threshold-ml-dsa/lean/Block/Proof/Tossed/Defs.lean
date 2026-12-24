import Block.Proof.Tossed.Host
import Common.Tools.Law
/-! # The ideal toss beside the ledger, with and without the trusted coin -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false
variable [kit : Kit] (Q : Caps) (C : Finset ℕ)

abbrev Coins := List (ℕ × kit.Pub)
abbrev TCall := Tosses.Call (plan C) ⊕ Keep
abbrev TAns : TCall C → Type := Two (Tosses.Call.Ans (plan C)) fun _ => Prop
abbrev Kept := (Ledger × Coins) × Tosses.State (plan C)
/-- The ideal toss beside the ledger. -/
def plain (i : ℕ) : (x : TCall C) → Kept C → PMF (TAns C x × Kept C)
  | .inl x, u => (Tosses.host false x u.2).map fun r => (r.1, u.1, r.2)
  | .inr y, u => .pure ((keep Q C i y u.1).1, (keep Q C i y u.1).2, u.2)
/-- The trusted resource's answer to a call for a coin. -/
def drawn (sid : ℕ) (b : Prep) : PMF (kit.Pub × Prep) :=
  if b.Tosses Q sid then (unif _).map fun v => (v, b.toss sid v) else .pure ((b.coins.lookup sid).getD (Classical.arbitrary _), b)
/-- The same, where a late opening takes the trusted coin. -/
def trusting (i : ℕ) : (x : TCall C) → Kept C × Prep → PMF (TAns C x × Kept C × Prep)
  | .inl (.reveal s j k), u => match u.1.2.vowed (s, j) with
    | some (c, none) => (drawn Q s.1 u.2).bind fun v => (Tosses.opening s j k c v.1 () u.1.2).map fun r => (r.1, (u.1.1, r.2), v.2)
    | _ => (Tosses.host false (.reveal s j k) u.1.2).map fun r => (r.1, (u.1.1, r.2), u.2)
  | .inl x, u => (Tosses.host false x u.1.2).map fun r => (r.1, (u.1.1, r.2), u.2)
  | .inr y, u => .pure ((keep Q C i y u.1.1).1, ((keep Q C i y u.1.1).2, u.1.2), u.2)
end Block.Tossed
