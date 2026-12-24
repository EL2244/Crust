import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Witness.EngineGame
/-! # Carries under an honest coordinator, part 3: an adversary that only relays

`chanceC` lies in `Proof/Model/Network`. The path of `PassableC` has masks, tosses and weights at zero, so it shows that the steps
run in turn and does not test the carry. `PassesC`, `CompletesC` and `PaddedC` test it. -/
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type}

/-- Starts the runs of the task, relays `n` rounds, and makes the final call. -/
def relaysC (t : Moulin.Engine.Task G) (L : Layout G) (n : ℕ) (v : F.W) : Relay F (Option F.T) := do
  let l := t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)
  let first ← roll l none fun _ j => call (Move.start j t)
  let _ ← (List.range n).foldlM (init := first) fun r _ =>
    let m (j : Party G) : Body G := (r j).elim {} (·.1)
    let b : Common G := ⟨commonC t L m, fun i => if i ∈ l then .inl (l.idxOf i) else .inr 0, fun _ => [], 0⟩
    roll l none fun c j => call (Move.reply c b (heldC t L m j) 0)
  call (Move.pass 0 v)
/-- An honest run is a path of the game, and hands over what the parties hold. -/
def EntersC : Prop := ∀ (G : Setup) (F : Face G) H (U : Upper F) base coins takes (ρ : Rules G) (s : Crs G) (t : Moulin.Engine.Task G) n g k
  (a : Party G → Kept G) out, G.Ok → t.Ok → 0 < G.R → G.n ≤ ρ.nb → Disjoint (t.old ∪ t.new) G.C →
  IdealRules H U base coins takes ρ.lay → (ρ.lay t).Fits t → Plain t (ρ.lay t) n → let D := scene ρ s t
  k ∈ (honestRunC D g fun j => do D.partyC j (← drawn j)).support → (∀ j ∈ t.old ∪ t.new, k j = some (a j)) →
  (∀ j ∈ t.old, (a j).out = some out) → ∃ e, Holds D a out e ∧ ∀ v w r w', (base w).length < G.R →
    (r, w') ∈ (distM H (U.enter v e w)).support → ∃ x c,
      ((r, x), coins w' c) ∈ (distM H (((relaysC t (ρ.lay t) (n + 7) v).serve (answerC ρ s (realC ρ s)) ⟨[], [], [], []⟩).serve
        (around U) w)).support
/-- A relaying adversary passes the final check with probability above 0. -/
def PassableC : Prop := ∀ (G : Setup) (F : Face G) H (U : Upper F) base coins takes (ρ : Rules G) (t : Moulin.Engine.Task G) n (v : F.W) I,
  G.Ok → t.Ok → G.n ≤ ρ.nb → Disjoint (t.old ∪ t.new) G.C → IdealRules H U base coins takes ρ.lay →
  (ρ.lay t).Fits t → Plain t (ρ.lay t) n → Lives t (ρ.lay t) → (∃ y ∈ (distM H I).support, takes t y.2 ∧ (base y.2).length < G.R) →
  0 < chanceC H ρ { U with init := I } (fun _ _ => relaysC t (ρ.lay t) (n + 7) v) fun r _ => r.isSome
/-- The claims of the three parts. `Own` and `Sums` speak of the message with no carry and have no twin. -/
def WitnessesC : Prop := CopiedC ∧ Room ∧ PassesC ∧ DeclinesC ∧ CompletesC ∧ EntersC ∧ PassableC ∧
  (∀ n ∈ [Test.e1, .e2, .binds, .claims, .e6, .e7], NeededC n (1 / 2)) ∧ NeededC .ko (1 / 2 ^ 33) ∧ FalseCarry ∧ RangesNeeded ∧ OwnNeededC ∧
  IdleC ∧ PaddedC
end MoulinUnaided.Engine.Witness
