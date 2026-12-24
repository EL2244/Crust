import Refine.PingoHelped.Statement.Rows
import Refine.Pingo.Statement.Engine
import Rust.PingoParts.Funs
/-! # The engine on the parts of a key

The claims of Refine.Pingo.Statement.Engine, for the twenty rows and for places in any order. A pool has the turns of the model's
family, or one named set of active signers, which takes the first places in all blocks. The departures listed there stand, and the map of
Statement.EngineOwn is not carried. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo Refine.Pingo
open Refine.Glaze (Runs)
open Engine.Setting (last)
variable {Γ : Family}

/-- e holds the numbers that the engine reads: those of the row, or, for one turn, the same with T' in the field for T. -/
def Serves (e : params.Derived) (Γ : Family) (turns : ℕ) : Prop := ∃ d, OnRow d Γ.row ∧
  (turns = Γ.turns ∧ e = d ∨ turns = 1 ∧ e = { d with row := { d.row with t := d.row.active } })
/-- p holds these numbers, and the parties, place, seeds and pair keys of K. -/
structure IsParts (p : engine.Parts) (K : Pingo.Signer Γ) (turns : ℕ) : Prop where
  row : Serves p.d Γ turns
  set : nats p.set.val = List.ofFn K.party
  place : p.place.val = K.j
  seeds : IsSeeds Γ.places p.seeds K.j (fun U => word (Seeds.group K.S U)) K.seed
  pairs : p.pairs.val.map (bytes ·.val) = List.ofFn K.pair
/-- The layout of the pool of the rig. Block b takes the active places of turn b modulo turns. -/
def Lays (R : Rig Γ) (turns : ℕ) (L : R.G.Lay) : Prop := L.S = R.K.S ∧ L.atts.map (·.val) = List.range (R.K.blocks * R.K.size) ∧
  ∀ n ∈ L.atts, ∀ a, L.act n a = Γ.seat R.K.j (n / R.K.size % turns) a

/-- start_on takes the layout and gives the message of round 1, and step_on, on any bytes and with no panic, the model's refusal, next message or output.
Holds says which view an engine holds: start_on makes it true and step_on keeps it. -/
def Engines : Prop := Words64 → ∀ (Γ : Family) (R : Rig Γ) (p : engine.Parts) turns (L : R.G.Lay), IsParts p R.K turns → Lays R turns L →
  0 < R.K.blocks * R.K.size → ∃ Holds : engine.Engine → R.G.View → Prop,
    (∀ (pid : Digest) (ℓ : engine.Layout), ℓ.blocks.val = R.K.blocks → ℓ.attempts.val = R.K.size →
      engine.Engine.start_on p pid ℓ ⦃ r => ∃ y, r = .Ok y ∧ Holds y.1 ⟨dig pid, []⟩ ∧ bytes y.2.val = R.said L ⟨dig pid, []⟩ ⦄) ∧
    ∀ e v, Holds e v → engine.Engine.at_verdict e = .ok (decide (last L ≤ v.len)) ∧ ∀ x : Slice U8,
      engine.Engine.step_on e p x ⦃ r => Res (fun
        | .Send e' out, .inl y => Holds e' y.1 ∧ bytes out.val = y.2
        | .Pass c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2
        | _, _ => False) r (R.stepOn L v (bytes x.val)) ⦄

/-- On any parts, start_on refuses a layout with no attempt or with more than 2^16. -/
def Guards : Prop := ∀ (p : engine.Parts) (pid : Digest) (ℓ : engine.Layout),
  ¬(0 < ℓ.blocks.val * ℓ.attempts.val ∧ ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16) → engine.Engine.start_on p pid ℓ = .ok (.Err .Refused)

/-- All such parts and each layout of at most 2^16 attempts have a rig, whose setting meets the model's premises on sizes and maps. -/
def Rigs : Prop := ∀ (Γ : Family) (p : engine.Parts) (K : Pingo.Signer Γ) turns (τ : Tower), IsParts p K turns →
  K.blocks * K.size ≤ 2 ^ 16 → ∃ (R : Rig Γ) (L : R.G.Lay), R.K = K ∧ R.τ = τ ∧ Lays R turns L ∧ R.G.Ok

/-- What the engine must meet on the parts p: each call computes its function of O with no panic. live marks the engines of a pool
with n attempts. -/
structure MeetsEngine (p : engine.Parts) (O : Outside) (live : engine.Engine → ℕ → Prop) : Prop where
  start : ∀ pid (ℓ : engine.Layout), 0 < ℓ.blocks.val * ℓ.attempts.val → ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16 →
    Runs (engine.Engine.start_on p pid ℓ) (O.start (bytes pid.val) ℓ.blocks.val ℓ.attempts.val) fun r y =>
      ∃ z, r = .Ok z ∧ z.1 = y.1 ∧ bytes z.2.val = y.2 ∧ live z.1 (ℓ.blocks.val * ℓ.attempts.val)
  verdict : ∀ e, engine.Engine.at_verdict e = .ok (O.verdict e)
  step : ∀ e n reply, live e n → Runs (engine.Engine.step_on e p reply) (O.step e (bytes reply.val)) (Res fun
    | .Send e' out, .inl y => e' = y.1 ∧ bytes out.val = y.2 ∧ live e' n
    | .Pass c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2 ∧ c.masked.length = n
    | _, _ => False)

/-- The code's own engine meets this. It always ends, and its coins lie below 2^13. -/
def OwnEngine : Prop := Words64 → ∀ (Γ : Family) (p : engine.Parts) (K : Pingo.Signer Γ) turns, IsParts p K turns →
  ∃ start step verdict live, (∀ O : Outside, MeetsEngine p { O with start, step, verdict } live) ∧
  (∀ pid b s, (pid.length = 64 → 0 < b * s → b * s ≤ 2 ^ 16 → (start pid b s).isSome) ∧ ∀ y ∈ start pid b s, live y.1 (b * s)) ∧
  ∀ e n x, live e n → ∃ r ∈ step e x, match r with
    | .ok (.inl y) => live y.1 n
    | .ok (.inr c) => c.1.length = n ∧ (∀ d ∈ c.1, d < 2 ^ 13) ∧ c.2.length = 64
    | .error _ => True

end Refine.PingoHelped
