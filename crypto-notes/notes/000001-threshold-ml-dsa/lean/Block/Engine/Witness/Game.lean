import Block.Engine.Statement.Layouts
import Block.Engine.Statement.Shared
import Block.Engine.Witness.Run
/-! # The engine at both sets of constants under an honest coordinator, part 3: an adversary that only relays -/
open Common.Coin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export MoulinUnaided.Engine (Witness.Test.e1)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type}

/-- The code of an adversary that makes moves. -/
abbrev Relay (F : Face G) := Prog (Move F) Move.Reply
/-- One call of `f` for each party of the list, with its place there. -/
def roll (l : List (Party G)) (d : β) (f : ℕ → Party G → Relay F β) : Relay F (Party G → β) :=
  (fun r j => r.getD (l.idxOf j) d) <$> l.zipIdx.mapM fun x => f x.2 x.1
/-- Starts the runs of the task, relays `n` rounds, and makes the final call. -/
def relays (t : Task G) (L : Layout G) (n : ℕ) (v : F.W) : Relay F (Option F.T) := do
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
def Enters : Prop := ∀ (G : Setup) (F : Face G) H (U : Upper F) base coins takes (ρ : Rules G) (s : Crs G) (t : Task G) n g k
  (a : Party G → Kept G) out, G.Ok → t.Ok → 0 < G.R → G.n ≤ ρ.nb → Disjoint (t.old ∪ t.new) G.C →
  IdealRules H U base coins takes ρ.lay → (ρ.lay t).Fits t → Plain t (ρ.lay t) n → let D := scene ρ s t
  k ∈ (honestRun D g fun j => do D.party j (← drawn j D.L.block)).support → (∀ j ∈ t.old ∪ t.new, k j = some (a j)) →
  (∀ j ∈ t.old, (a j).out = some out) → ∃ e, Holds D a out e ∧ ∀ v w r w', (base w).length < G.R →
    (r, w') ∈ (distM H (U.enter v e w)).support → ∃ x c,
      ((r, x), coins w' c) ∈ (distM H (((relays t (ρ.lay t) (n + 7) v).serve (answer ρ s (real ρ s)) ⟨[], [], [], []⟩).serve
        (around U) w)).support
/-- On some values of the random cells and the public signs the program gives outputs, whatever was dealt. -/
def Lives (t : Task G) (L : Layout G) : Prop := ∃ (z : Spot → Fp) (signs : Signs), ∀ (D : Scene G) g x, Start D → D.t = t → D.L = L →
  fresh D x = z → ¬ Halts D g signs x
/-- A relaying adversary passes the final check with probability above 0. -/
def Passable : Prop := ∀ (G : Setup) (F : Face G) H (U : Upper F) base coins takes (ρ : Rules G) (t : Task G) n (v : F.W) I,
  G.Ok → t.Ok → G.n ≤ ρ.nb → Disjoint (t.old ∪ t.new) G.C → IdealRules H U base coins takes ρ.lay →
  (ρ.lay t).Fits t → Plain t (ρ.lay t) n → Lives t (ρ.lay t) → (∃ y ∈ (distM H I).support, takes t y.2 ∧ (base y.2).length < G.R) →
  0 < chance H ρ { U with init := I } (fun _ _ => relays t (ρ.lay t) (n + 7) v) fun r _ => r.isSome
/-- The premises on layouts hold together. Each task has a layout with its list of pairs and its constants, and a small
program of two rounds that reads no product and ends with empty outputs. -/
def Playable : Prop := ∀ (G : Setup) (t : Task G), t.Ok →
  ∃ L : Layout G, L.Lists t ∧ L.block = t.isBlock ∧ L.Fits t ∧ Plain t L 2 ∧ Lives t L
/-- The naming that gives each party its own matrix suits every task, with one set of the cover for each committee. -/
def Named : Prop := ∀ G : Setup, G.Ok → ∃ cover, #cover ≤ G.n + 1 ∧ (⟨G, fun _ j => j, cover⟩ : Shared.Naming G).Ok
/-- All of the above. No witness plays two sessions with different constants in one game. -/
def Witnesses : Prop := Copied ∧ Own ∧ Sums ∧ Passes ∧ Declines ∧ Completes ∧ Enters ∧ Passable ∧
  (∀ n ∈ [Test.e1, .e2, .binds, .claims, .e6, .e7], Needed n (1 / 2)) ∧ Needed .ko (1 / 2 ^ 33) ∧ RangesNeeded ∧ OwnNeeded ∧ Idle ∧
  Padded ∧ Playable ∧ Named
end MoulinBlock.Engine.Witness
