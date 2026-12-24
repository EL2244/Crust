import Ml87.Glaze.MoulinUnaided.Witness.EngineRun
-- A copy of `MoulinUnaided.Witness.EngineGame`, cut to what is used here, with no constant changed.
/-! # The engine under an honest coordinator, part 3: an adversary that only relays

`Game/Witness` reads `Relay`, `roll` and `relays`. `Holds` and `Enters` serve the proofs. -/
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type}

/-- The code of an adversary that makes moves. -/
abbrev Relay (F : Face G) := Prog (Move F) Move.Reply
/-- One call of `f` for each party of the list, with its place there. -/
def roll (l : List (Party G)) (d : β) (f : ℕ → Party G → Relay F β) : Relay F (Party G → β) :=
  (fun r j => r.getD (l.idxOf j) d) <$> l.zipIdx.mapM fun x => f x.2 x.1
/-- Starts the runs of the task, relays `n` rounds, and makes the final call. -/
def relays (t : Moulin.Engine.Task G) (L : Layout G) (n : ℕ) (v : F.W) : Relay F (Option F.T) := do
  let l := t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)
  let first ← roll l none fun _ j => call (Move.start j t)
  let _ ← (List.range n).foldlM (init := first) fun r _ =>
    let m (j : Party G) : Body G := (r j).elim {} (·.1)
    let b : Common G := ⟨common t L m, fun i => if i ∈ l then .inl (l.idxOf i) else .inr 0, fun _ => [], 0⟩
    roll l none fun c j => call (Move.reply c b (held t L m j) 0)
  call (Move.pass 0 v)
/-- The entry holds the outputs, the parties' shares and wide masks, and what each receiver was dealt. -/
def Holds (D : Scene G) (a : Party G → Kept G) (out : Results) (e : Outputs G) : Prop := e.t = D.t ∧ e.told = out.told ∧
  (∀ j ∈ D.t.old, e.shares j = out.held.map (D.share j (a j).σ) ∧ e.wide j = (a j).lo.2.2) ∧ ∀ j ∈ D.t.new, e.given j = (a j).given
/-- An honest run is a path of the game, and hands over what the parties hold. -/
def Enters : Prop := ∀ (G : Setup) (F : Face G) H (U : Upper F) base coins takes (ρ : Rules G) (s : Crs G) (t : Moulin.Engine.Task G) n g k
  (a : Party G → Kept G) out, G.Ok → t.Ok → 0 < G.R → G.n ≤ ρ.nb → Disjoint (t.old ∪ t.new) G.C →
  IdealRules H U base coins takes ρ.lay → (ρ.lay t).Fits t → Plain t (ρ.lay t) n → let D := scene ρ s t
  k ∈ (honestRun D g fun j => do D.party j (← drawn j)).support → (∀ j ∈ t.old ∪ t.new, k j = some (a j)) →
  (∀ j ∈ t.old, (a j).out = some out) → ∃ e, Holds D a out e ∧ ∀ v w r w', (base w).length < G.R →
    (r, w') ∈ (distM H (U.enter v e w)).support → ∃ x c,
      ((r, x), coins w' c) ∈ (distM H (((relays t (ρ.lay t) (n + 7) v).serve (answer ρ s (real ρ s)) ⟨[], [], [], []⟩).serve
        (around U) w)).support
end MoulinUnaided.Engine.Witness
