import Refine.GraupelReshare.Statement.Raw
import Refine.GraupelReshare.Statement.Unforgeable
import Refine.Graupel.Statement.RawGame
/-! # The bound across resharing, against an adversary that reads the bytes of the hashes

The game of Statement/Game, where the table of the oracles is read from uniform bytes as Statement/Raw says, and the adversary
also reads the bytes at any point. The limits are those of Statement/Unforgeable and Statement/Raw. -/
noncomputable section
namespace Refine.GraupelReshare.Raw
open Classical Common Common.Hop Common.Threshold _root_.Graupel MeasureTheory Refine.Graupel
open Graupel.Reshare (Oracles Seat Fits)
open Refine.Graupel.Raw (Point Block answered)
variable {L : ℕ}

/-- The model's own answers, and the bytes. -/
abbrev Bytes' (L : ℕ) := (c : Calls) → Replies L c
instance (c : Calls) : MeasurableSpace (Replies L c) := ⊤
def drawn (L : ℕ) : Measure (Bytes' L) := Measure.infinitePi fun c => (laws Oracles.dist (fun _ => unif (Block L)) c).toMeasure
/-- The table that the machines, the dealer and the verifier read. -/
def table (σ : Reading) (r : Bytes' L) : Tables := fun z => read σ z (r (.inl z)) fun k => r (.inr (spot z k))
variable (D : Deployment)
abbrev Attacker (L : ℕ) := D.τ.Pub × (Seat D.L → Option D.Machine) →
  Prog (D.Moves ⊕ Point) (Two Move.Reply fun _ => Block L) (Forgery D.τ)
/-- The chance of a forgery on the crates' calls, when the bytes are r. -/
def forgeOn (moment : Moment) (C : Finset (Seat D.L)) (A : Attacker D L) (r : Bytes' L) : ℝ :=
  D.forgeAt moment C (fun v => (A v).via (answered fun x => r (.inr x))) (table D.σ r)
/-- The calls of plain, as moves. -/
def plainOn : (c : D.Moves ⊕ Point) → Prog (D.Moves ⊕ Kept) (Two Move.Reply (Held L)) (Two Move.Reply (fun _ => Block L) c)
  | .inl m => call (R := Two Move.Reply (Held L)) (.inl m)
  | .inr x => (plain L (.inr x)).via fun
    | .inl z => call (R := Two Move.Reply (Held L)) (.inl (.oracle z))
    | .inr k => call (R := Two Move.Reply (Held L)) (.inr k)
/-- The adversary on the table, whose calls for bytes plain answers. -/
def behind (A : Attacker D L) : D.Attacker := fun v => aside (held D.σ L) ((A v).via (plainOn D))
/-- The calls of oracles and for bytes. -/
def hashes : D.Moves ⊕ Point → Bool | .inl m => m.isOracle | .inr _ => true
/-- The bounds of Unforgeable hold at the adversary behind plain, with one more term. -/
def Unforgeable : Prop := ∀ (D : Deployment) L moment (C : Finset (Seat D.L)) (ε : ℝ) (A : Attacker D L) (qH M : ℕ),
  2 ^ 25 ≤ L → Fits C → 0 ≤ ε → D.E.Correct ε → (∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) →
  ∃ g : Bytes' L → ℝ, Integrable g (drawn L) ∧ (∀ r, forgeOn D moment C A r ≤ g r) ∧ ∫ r, g r ∂drawn L ≤
    boundAt (kem := D.M.kem) D.F C ε qH M (D.relay (behind D A)) moment + (qH + 2 ^ 14 * (M + 1) : ℕ) * (1 / 2 ^ 359)
end Refine.GraupelReshare.Raw
