import Ml87.Glaze.MoulinUnaided.Witness.EngineWireRelay
import Ml87.Glaze.Joined.Statement.EngineWire
import Ml87.Glaze.Joined.Statement.Driven
-- A copy of `Glaze.Joined.Statement.DriverWire` at the constants of ML-DSA-87.
/-! # An honest network makes a pool ready on real messages

The driver of `Statement/Driver` for the engine on real messages. It starts the runs, lists the nonces, and hands each member the sums with the listed entries and its tags. After Check it fetches the
messages that open toss 2, relays the final check, and hands the last echo to the first member. The claims hold for each PRF, hash and encoding, and give no rate. The path has one pool, nobody corrupt, tosses that weigh nothing, escrow matrices zero and one value for all keys. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Function Classical
open Finset hiding image
open MoulinUnaided.EngineWire (Suite Message)
open MoulinUnaided.EngineWire.Witness (answerTo bodies nonces tagsFor)
section
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} (T : Finset (Party Γ.ρ)) (B : Order Γ)
abbrev Calling (Φ : Suite (setup Γ C)) := Prog (Net Φ) Net.Reply
/-- One call for each member, with the messages that come back. -/
def roll (f : Party Γ.ρ → Calling Φ (Option (Message Φ))) : Calling Φ (Party Γ.ρ → Option (Message Φ)) :=
  (T.sort (· ≤ ·)).foldlM (fun y j => update y j <$> f j) fun _ => none
/-- `n` rounds of the honest coordinator. -/
def relay (n : ℕ) (y : Party Γ.ρ → Option (Message Φ)) : Calling Φ (Party Γ.ρ → Option (Message Φ)) :=
  let t := task T B
  (List.range n).foldlM (fun y _ => roll T fun j => Option.join <$> call (R := Net.Reply)
    (.act (.reply (seatOf T j) (answerTo t y (layout t)) (MoulinUnaided.Engine.Witness.held t (layout t) (bodies y) j) (tagsFor t y j)))) y
variable (Φ) in
def driver (r : ℕ) : (wired Φ r).Driver where
  before id T B := do
    (T.sort (· ≤ ·)).forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.start j T (coded B))
    let _ ← relay T B (3 + (request B).R) (← roll T fun j => Option.join <$> call (R := Net.Reply) (.act (.begin (seatOf T j) (nonces (task (C := C) T B)))))
    (T.sort (· ≤ ·)).forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.seat id (seatOf T j))
  after _ T B := do
    let y ← relay T B 4 (← roll T fun j => call (R := Net.Reply) (.fetch (seatOf T j)))
    (T.sort (· ≤ ·)).head?.elim (pure ()) fun h => (fun _ => ()) <$> call (R := Net.Reply) (.act (.pass 0 (tagsFor (task T B) y h)))
end
/-- **The engine on real messages can be played**, on each row, for each pool within the caps of the layout. -/
def Playable : Prop := ∀ [Cap] (Γ : Setting) (Φ : Suite (setup Γ ∅)) r id (T : Finset (Party Γ.ρ)) (B : Order Γ), Γ.OnLines → Γ.ρ.N ≤ r → Γ.ρ.T ≤ #T → #T = B.line.T' → B.row < 256 →
  B.blocks < 2 ^ 16 → B.file = [] → (request B).Accepted → (driver Φ r).Plays id T B
/-- **The protocol signs on real messages**, as `OnEngine.Signs`. The event names no key there and here. -/
def Signs : Prop := ∀ [Cap] (Γ : Setting) (Φ : Suite (setup Γ ∅)) r oneKey d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → Γ.ρ.N ≤ r → J.B.row < 256 → (request J.B).Accepted → 0 < drivenSigns (driver Φ r) J oneKey d Qa Qs kept last

end Glaze.Game.Joined.OnEngine.Wire
