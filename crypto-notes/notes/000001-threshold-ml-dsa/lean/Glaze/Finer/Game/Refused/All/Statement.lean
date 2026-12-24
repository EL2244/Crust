import Glaze.Finer.Game.Statement.All
import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Refused.Statement.Bearing
/-! # Glaze at ML-DSA-65 with cells of 11 bits on the engine and on real messages, with seeds and samplers, when commands to reshare count for nothing

Glaze has no resharing, and each party refuses a command to move the key. In the game of Statement/All one such command to
one honest party makes the key count as lost. Here the game is that of Statement/All at the model that bears all corrupt
parties (Common/Threshold/Refused/Statement/Bearing). The play is the same, and a forgery counts under the dealt key on each
message that no member approved, whatever commands were given. A premise alone bounds the corrupt parties below T (C ⊆ U, or #C < T in Around),
and nobody is corrupted later. No party notes a key, so the key has one committee and nothing is left of the loss.

The bound is that of All.Secure. The solvers for the engine and the PRF read this win at their end. The key-only
forger runs the swap (Common/Threshold/Refused/Statement/Deaf) around the adversary over ideal coins, which keeps no state
and adds no call. Since these solvers differ from those of Statement/All, neither bound gives the other. The limits are those of
Statement/All: work is not counted, R, d and the spill are free numbers, and no figure stands on this win. Around serves
each bound over ideal coins. All other claims on the engine and on real messages (the bound in print, the closed form, the
forms in numbers, the ends at other problems, the forms on streams, parts and keys, and Secure of
Statement/Engine and Statement/EngineWire) are not restated and keep the loss. No claim here compares the two chances on
real messages, and no control separates them. -/
noncomputable section
namespace Glaze.Game.All.Refused
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image

/-- **What the win rests on.** No step notes anything, nobody is corrupted later, and neither the steps nor the caps read the
old committee of a command to reshare. -/
def Quiet : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey d (n : Numbers) Qr,
  (∀ i run x c s, Leaves (fun r => r.1.2 = []) ((protocol D oneKey d).scheme.step i run x c s)) ∧
  (∀ w i, ¬ (model D oneKey d n Qr).corruptible w i) ∧ (model D oneKey d n Qr).Deaf
/-- **The three steps of All.Around**, around each bound on the chance over ideal coins in the game as it stands. -/
def Around : Prop :=
  ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
    (A : OnWire.Attacker (model P.draws oneKey d n Qr).bearing Φ) m q, Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
    MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
    let B := P.draws.recast (unseeded C ((protocol P.draws oneKey d).scheme.swap.run (OnWire.reduce r A)))
    Counted₃ n B ∧ ∀ x, advantage₃ C n Qr B ≤ x →
      OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x)
/-- **The bound of All.Secure.** -/
def Secure : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (model P.draws oneKey d n Qr).bearing Φ) m q,
  Γ.Specified n → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 180 → let B := solver C n Qr U j (P.draws.recast (unseeded C
    ((protocol P.draws oneKey d).scheme.swap.run (OnWire.reduce r A))))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N +
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n.inPrint Qr (hardness U B))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
end Glaze.Game.All.Refused
