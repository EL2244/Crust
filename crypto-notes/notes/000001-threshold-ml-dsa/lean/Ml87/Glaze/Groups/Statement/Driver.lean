import Ml87.Glaze.MoulinUnaided.Witness.EngineRun
import Ml87.Glaze.Groups.Statement.Engine
-- A copy of `Ml87.Glaze.Joined.Statement.Driver` for keys on small groups.
/-! # An honest network makes a pool ready

A driver is the written code of an honest network for a session: what it calls before List, and after Check. `Driver.Plays` says that a pool of honest members can become ready along one path of positive
chance, for each list of values that the row can draw, and whatever the members list, open and tie. The shares at the pass are those that the members took at List. So neither session refuses all pools.
The claims give no rate. On the engine the path has one pool, no corrupt party, and tosses that weigh nothing, so the final check passes any opened values on it. A session whose members guess their
shares also meets `Plays`: the claim shows that a path exists, and no test. The written network of the engine comes from `MoulinUnaided/Witness/EngineRun`. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Function Classical
open Finset hiding image
variable {Γ : Setting}

/-- The calls of the network before List and after Check, for a name, a set and an order with no file. -/
structure Session.Driver (S : Session Γ) where (before after : Sid → Finset (Party Γ.ρ) → Order Γ → Prog S.Net S.Reply Unit)
/-- The members of a list take a step each, in its order. -/
def InTurn {ι σ : Type} (step : ι → σ → σ → Prop) : List ι → σ → σ → Prop
  | [], z, z' => z' = z
  | i :: l, z, z' => ∃ y, step i z y ∧ InTurn step l y z'
/-- **A pool becomes ready.** The shares `u` stand before lists, secrets, columns and ties are chosen. -/
def Session.Driver.Plays {S : Session Γ} (D : S.Driver) (id : Sid) (T : Finset (Party Γ.ρ)) (B : Order Γ) : Prop :=
  ∀ bad : Party Γ.ρ → Prop, (∀ i, ¬ bad i) → ∀ l : List (Party Γ.ρ), l.Nodup → (∀ i, i ∈ l ↔ i ∈ T) → ∀ x ∈ (each B.quartets fun _ => B.line.quartet).support,
  let net (p : Prog S.Net S.Reply Unit) (z z' : S.State) := ((), z') ∈ (lawWith (S.net bad) p z).support
  let all (y : Run Γ) (a : Party Γ.ρ → y.Ans) := InTurn (fun i z z' => (a i, z') ∈ (S.own bad i y z).support) l
  ∃ z₀ ∈ S.start.support, ∃ z₁ z₂, ∃ u : Party Γ.ρ → ℕ → Quartet, net (D.before id T B) z₀ z₁ ∧ all (.take id T B) (fun i => some (u i)) z₁ z₂ ∧
    (∀ g, ∑ i ∈ T, u i g = padWith 0 x g) ∧ ∀ lines secrets lam ties,
    let links := (List.range B.quartets).map fun g => linkOf lam (padWith 0 x g).1 (padWith 0 x g).2
    ∃ z₃ z₄ z₅ z₆, all (.seal id lines) (fun _ => ()) z₂ z₃ ∧ all (.open id secrets lam) (fun _ => ()) z₃ z₄ ∧ all (.vouch id ⟨lines, secrets, lam, links, ties⟩) (fun _ => ()) z₄ z₅ ∧
      net (D.after id T B) z₅ z₆ ∧ ∀ i ∈ T, (some (u i), z₆) ∈ (S.own bad i (.passed id) z₆).support
/-- The early session is made with no named share. -/
def earlyDriver (Γ : Setting) : (early Γ).Driver where
  before id T B := (T.sort (· ≤ ·)).head?.elim (pure ()) fun last => call (R := (early Γ).Reply) (id, T, B, last, 0)
  after _ _ _ := pure ()
/-- **The early session can be played.** -/
def EarlyPlays : Prop := ∀ (Γ : Setting) id (T : Finset (Party Γ.ρ)) (B : Order Γ), T.Nonempty → #T = B.line.T' → B.size < 2 ^ 17 → (earlyDriver Γ).Plays id T B

namespace OnEngine
section
variable [Cap] {C : Finset (Party Γ.ρ)} (T : Finset (Party Γ.ρ)) (B : Order Γ)
/-- The number that codes an order, and the task of a pool. -/
def coded : ℕ := B.blocks + 2 ^ 16 * (B.row + 256 * Nat.ofDigits 256 (List.ofFn fun i => (B.name i).val))
def task : Moulin.Engine.Task (setup Γ C) := ⟨.batch T 0 (coded B) 4⟩
/-- The runs start in the order of the members, so each has its place as its number. -/
def seatOf (j : Party Γ.ρ) : ℕ := (T.sort (· ≤ ·)).idxOf j
abbrev Calling (Γ : Setting) (C : Finset (Party Γ.ρ)) := Prog (Net Γ C) Net.Reply
/-- One call for each member, with the messages that come back. -/
def roll (f : Party Γ.ρ → Calling Γ C (Moulin.Engine.Seen (setup Γ C))) : Calling Γ C (Party Γ.ρ → Moulin.Engine.Seen (setup Γ C)) :=
  (T.sort (· ≤ ·)).foldlM (fun y j => update y j <$> f j) fun _ => none
/-- The reply of the honest coordinator to the messages `m`: sums, opened cells and nonces. -/
def summed (m : Party Γ.ρ → Moulin.Engine.Body (setup Γ C)) : Moulin.Engine.Common (setup Γ C) :=
  ⟨MoulinUnaided.Engine.Witness.common (task T B) (layout (task T B)) m, fun i => if i ∈ T then .inl (seatOf T i) else .inr 0, fun _ => [], 0⟩
/-- `n` rounds of the honest coordinator. -/
def relay (n : ℕ) (y : Party Γ.ρ → Moulin.Engine.Seen (setup Γ C)) : Calling Γ C (Party Γ.ρ → Moulin.Engine.Seen (setup Γ C)) :=
  (List.range n).foldlM (fun y _ => let m j := (y j).elim {} (·.1)
    roll T fun j => call (R := Net.Reply) (.reply (seatOf T j) (summed T B m) (MoulinUnaided.Engine.Witness.held (task T B) (layout (task T B)) m j))) y
variable (Γ C) in
/-- The honest network of the engine. It starts the runs, relays them to List and seats them. After Check it relays toss 2 and the final check, and passes the session. -/
def driver (r : ℕ) : (engine Γ C r).Driver where
  before id T B := do
    let _ ← relay T B (3 + (request B).R) (← roll T fun j => call (R := Net.Reply) (.start j T (coded B)))
    (T.sort (· ≤ ·)).forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.seat id (seatOf T j))
  after _ T B := do let _ ← relay T B 4 fun _ => some ({}, 0); (fun _ => ()) <$> call (R := Net.Reply) (.pass 0)
end
/-- **The engine can be played**, on each row, for each pool within the caps of the layout. -/
def Plays : Prop := ∀ (Γ : Setting) r id (T : Finset (Party Γ.ρ)) (B : Order Γ), Γ.OnLines → Γ.ρ.N ≤ r → Γ.ρ.T ≤ #T → #T = B.line.T' → B.row < 256 → B.blocks < 2 ^ 16 → B.file = [] →
  (request B).Accepted → (driver Γ ∅ r).Plays id T B
end OnEngine

end Glaze.Game.Joined
