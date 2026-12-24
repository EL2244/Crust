import Graupel.Proof.TwoUpHeldPlan
import Graupel.Turns.Whole.Statement.Layers.Handed
/-! # Graupel with tokens: what the proof shows of the layers toHeldWith and toSign -/
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Common Real
open Graupel.Proof.Sign (Caps Public Output)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Z1)

structure Ranges (C : Caps) {E : Engine} {S : Setup E} (R : Rosters S) (eK a : ℝ) : Prop where
  (base : Up.Held.Ranges C R eK a) (fits : Fits R)
def Relayed : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) (α β : Type) (look : Look S α β) (v : Ends E β),
  Fits R → ∀ B, (handedWith R C H look v).chance B ≤ (held R C H v).chance ((toHeldWith R look).run B)
def Simulated : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) eK a, Ranges C R eK a →
  ∀ (α : Type) (v : Ends E α) B b, (Sign.Tokens.tokens C E v).chance ((toSign R C H α).run B) ≤ b →
  (held R C H v).chance B ≤ Z1 R.most H eK a b
/-- Bounds on gains and counts of messages pass through both layers. -/
def Through : Prop := ∀ C H (E : Sign.Engine) (S : Setup E) (R : Rosters S) (α : Type) (v : Gains) M,
  (∀ B : Public E → Prog (Call S) Call.Reply α, v.Bounds Call.isOra B → Sends Call.isOra B M →
    (v.under id (133 * (M + 2))).Bounds Sign.Tokens.Call.isOra ((toSign R C H α).run B) ∧
    Sends Sign.Tokens.Call.isOra ((toSign R C H α).run B) (M + 2)) ∧
  ∀ (β : Type) (look : Look S α β) (B : Given S → Prog (Ask S) Ask.Reply α), v.Bounds Ask.isOra B → Sends Ask.isOra B M →
    (v.under id (3 * (M + 2))).Bounds Call.isOra ((toHeldWith R look).run B) ∧ Sends Call.isOra ((toHeldWith R look).run B) (M + 2)
end Graupel.Proof.Two.Up.Tokens.Held
