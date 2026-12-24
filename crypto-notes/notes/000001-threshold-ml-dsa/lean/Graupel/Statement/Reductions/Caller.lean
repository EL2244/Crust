import Graupel.Proof.TwoFloodHopSpec
import Graupel.Proof.TwoSignSpec
import Graupel.Proof.UpHeldSpec
import Graupel.Statement.Reductions.Handed
/-! # Graupel's reductions: the two layers above the ideal signer, joined

The claims read one definition of this file, `caller`. The others state what the proof shows of the layers
`toHeldWith` and `toSign`. -/
open Graupel.Reductions
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends forging passed)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Common Real
open Common (Gains Sends)
open Graupel.Proof.Sign (Caps Public Output Premises Positive)
open Graupel.Proof.Two.Sign (Engine)

/-- The committees fit, there are at most 2 ^ 60 attempts, the grid has 10 bits or more, the keys miss the bounds on
phases with chance at most `eK`, and the order `a` of the Renyi divergence lies in (1, 4096]. Used in the proof alone. -/
structure Ranges (C : Caps) {E : Engine} {S : Setup E} (R : Rosters S) (eK a : ℝ) : Prop where
  (fits : R.Fits) (tries : C.tries ≤ 2 ^ 60) (grid : 10 ≤ C.bits) (rare : R.Rare eK) (pos : 0 ≤ eK) (order : 1 < a ∧ a ≤ 4096)
/-- The bound after smudging for at most `T` parties and `H` lists, where `b` bounds the chance against the ideal signer.
Used in the proof alone. -/
def Z1 (T H : ℕ) (eK a b : ℝ) : ℝ := eK + (exp (Flood.lnR T H) * b) ^ (1 - 1 / a)
/-- The caller of the ideal signer that stands for `B`: it runs `B` under `toHeld` and then under `toSign`, with at most
`H` lists. -/
def caller {E : Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) {α : Type} (B : Given S → Prog (Ask S) Ask.Reply α) :=
  (toSign R C H α).run ((toHeld R α).run B)

/-- A caller's chance on stored shares is at most its chance under `toHeldWith` on sums with offsets. Used in the proof
alone. -/
def Relayed : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) (α β : Type) (look : Look S α β) (v : Ends E β), R.Fits → ∀ B,
  (handedWith R C H look v).chance B ≤ (held R C H v).chance ((toHeldWith R look).run B)
/-- A caller's chance on sums is at most `Z1` of its chance under `toSign` against the ideal signer. Used in the proof
alone. -/
def Simulated : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ (α : Type) (v : Ends E α) B b,
  (signed C E v).chance ((toSign R C H α).run B) ≤ b → (held R C H v).chance B ≤ Z1 R.most H eK a b
/-- With the test of a forgery as its last step, `signed` is the game `sign`. Used in the proof alone. -/
def Same : Prop := ∀ C (E : Sign.Engine), signed C E forging = Sign.sign C E
/-- For a caller with `M` messages, bounds on gains from the oracles pass through `toSign` with 133 (M + 2) further calls
and through `toHeldWith` with 3 (M + 2), and `toHeldWith` sends at most M + 2 messages. Used in the proof alone. -/
def Through : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) (α : Type) (v : Gains) M,
  (∀ B : Public E → Prog (Call S) Call.Reply α, v.Bounds Call.isOra B → Sends Call.isOra B M →
    (v.under id (133 * (M + 2))).Bounds Sign.Call.isOra ((toSign R C H α).run B)) ∧
  ∀ (β : Type) (look : Look S α β) (B : Given S → Prog (Ask S) Ask.Reply α), v.Bounds Ask.isOra B → Sends Ask.isOra B M →
    (v.under id (3 * (M + 2))).Bounds Call.isOra ((toHeldWith R look).run B) ∧ Sends Call.isOra ((toHeldWith R look).run B) (M + 2)
end Graupel.Proof.Two.Up.Held
