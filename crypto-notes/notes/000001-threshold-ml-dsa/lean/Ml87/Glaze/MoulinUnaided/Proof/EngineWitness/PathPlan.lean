import Ml87.Glaze.Common.Hops.Proof.Eval
import Ml87.Glaze.Common.Tools.Prog
import Common.Hops.Statement.Boxes
import Common.Hops.Game
import Common.Laws
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Common.MLDSA
import Shared.Gauss.Lemmas.SampDefs
import Moulin.Model.Nonce
import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Glaze.Moulin.Statement.Sampler
import Ml87.Common.Dist
import Shared.Gauss.Lemmas.RimeDefs
import Ml87.Glaze.Common.Smoothing.Proof.Defs
import Shared.Gauss.Lemmas.GadgetFresh
import Moulin.Model.Renyi.Conclusion
import Moulin.Model.Window.Gate
import Ml87.Glaze.MoulinUnaided.Witness.EngineGame
-- A copy of `MoulinUnaided.Proof.EngineWitness.PathPlan`, cut to what is used here, with no constant changed.
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
variable {G : Moulin.Engine.Setup} {F : Face G}

/-- The same relay, for runs whose numbers start at `o`. -/
def relaysAt (o : ℕ) (t : Moulin.Engine.Task G) (L : Layout G) (n : ℕ) (v : F.W) : Relay F (Option F.T) := do
  let l := t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)
  let first ← roll l none fun _ j => Coin.call (Move.start j t)
  let _ ← (List.range n).foldlM (init := first) fun r _ =>
    let m (j : Moulin.Engine.Party G) : Body G := (r j).elim {} (·.1)
    let b : Common G := ⟨common t L m, fun i => if i ∈ l then .inl (o + l.idxOf i) else .inr 0, fun _ => [], 0⟩
    roll l none fun c j => Coin.call (Move.reply (o + c) b (held t L m j) 0)
  Coin.call (Move.pass o v)
structure Used (w : World G) (ts : Set (Moulin.Engine.Task G)) (k : ℕ) : Prop where
  runs : ∀ a ∈ w.runs, a.dg.1 ∈ ts
  fours : ∀ x ∈ w.fours, x.1.1 ∈ ts
  passed : ∀ c ∈ w.passed, c < w.runs.length
  leads : w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) ≤ k
structure Tosses (H : Bytes → Out) (U : Upper F) (base : U.σ → Tossed G) (coins : U.σ → Tossed G → U.σ) : Prop where
  set : ∀ w c, base (coins w c) = c ∧ (∀ c', coins (coins w c) c' = coins w c') ∧ coins w (base w) = w
  enter : ∀ v e w c, distM H (U.enter v e (coins w c)) = (distM H (U.enter v e w)).map fun r => (r.1, coins r.2 c)
  toss : ∀ ρ v w, distM H ((F.box none (.toss ρ v)).serve U.answer w) = if (base w).length < G.R then
    (Common.unif Coin).map fun g => (some g, coins w ((ρ, v, g) :: base w)) else .pure (none, w)
def EntersAt : Prop := ∀ (G : Moulin.Engine.Setup) (F : Face G) H (U : Upper F) base coins (ρ : Rules G) (s : Crs G) (t : Moulin.Engine.Task G) n g k
  (a : Moulin.Engine.Party G → Kept G) out (w₀ : World G) ts κ, G.Ok → t.Ok → Used w₀ ts κ → t ∉ ts → (t.to.isSome → κ < G.R) →
  w₀.runs.length + #(t.old ∪ t.new) ≤ ρ.nb → Disjoint (t.old ∪ t.new) G.C →
  Tosses H U base coins → (ρ.lay t).Fits t → Plain t (ρ.lay t) n → let D := scene ρ s t
  k ∈ (honestRun D g fun j => do D.party j (← drawn j)).support → (∀ j ∈ t.old ∪ t.new, k j = some (a j)) →
  (∀ j ∈ t.old, (a j).out = some out) → ∃ e l w, Holds D a out e ∧ List.length l ≤ (if t.to.isSome then 1 else 0) ∧
    Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧ w.runs.length = w₀.runs.length + #(t.old ∪ t.new) ∧
    ∀ v z r z', (base z).length < G.R → (some r, z') ∈ (distM H (U.enter v e z)).support →
      ((some r, w), coins z' (l ++ base z)) ∈ (distM H
        (((relaysAt w₀.runs.length t (ρ.lay t) (n + 7) v).serve (Moulin.Engine.answer ρ s (real ρ s)) w₀).serve (around U) z)).support
end MoulinUnaided.Engine.Witness

