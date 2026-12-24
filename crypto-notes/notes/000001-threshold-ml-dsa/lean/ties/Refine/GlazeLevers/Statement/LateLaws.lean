import Refine.GlazeLevers.Statement.Held
/-! # The steps from Prove to Answer compute their texts -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Premises)
open Glaze (Runs Words64 cshake text)
open GlazeJoined (setting keyOf)

/-- **The late steps**, on all requests under 2^32 bytes. The steps that run Check come when no step waits. -/
class Late.Laws [Ext] (O : outParam GlazeSamples.Prover.Fns) (C : outParam Check.Fns) : Prop where
  prove : ∀ {g A Φ K p P L l} (msg u : Slice U8), let Γ := setting g A Φ; let κ := keyOf g A K
    Premises g A Φ K → PoolIs Γ κ p P → IsLoaded L l → P.run.On l → (∀ j ∈ P.run.ask.set, j < l.store.n) → msg.length < 2 ^ 32 → u.length < 2 ^ 32 →
    Runs (sign.steps.Pool.prove p g K L msg u) (P.prove cshake O Γ κ l (bytes msg.val) (bytes u.val)) (Gave Γ κ)
  weigh : ∀ {Γ κ p P L l} (msg : Slice U8), PoolIs Γ κ p P → P.waiting = none → IsLoaded L l → P.run.On l → msg.length < 2 ^ 32 →
    Runs (sign.steps.Pool.weigh p L msg) (P.weigh cshake C Γ l (bytes msg.val)) fun r y => Gave Γ κ r y ∧ y.2.run.On l
  test : ∀ {g A Φ K p P L l} (b : Usize) (msg : Slice U8), let Γ := setting g A Φ; let κ := keyOf g A K
    Premises g A Φ K → PoolIs Γ κ p P → P.waiting = none → IsLoaded L l → P.run.On l → (∀ j ∈ P.run.ask.set, j < l.store.n) → b.val < P.state.length →
    P.run.toss ≠ none → msg.length < 2 ^ 32 → Runs (sign.steps.Pool.test p g L b msg) (P.test cshake O C Γ l b.val (bytes msg.val)) fun r y =>
      Alike IsWrite r.1 y.1 ∧ PoolIs Γ κ r.2.1 y.2.1 ∧ IsLoaded r.2.2 y.2.2 ∧ y.2.1.run.On y.2.2
/-- **The late steps compute their texts**, on the laws of the layers below. -/
def Late.Claim : Prop := ∀ [Ext], Words64 → ∀ O C [GlazeSamples.Prover.Laws O] [Check.Sized] [Check.Laws C] [Strings.Laws] [Lanes.Laws] [Program.Laws] [Streams.Laws]
  [Load.Laws] [Beside.Laws] [Session.Base] [Pool.Requests] [Pool.Starts] [Early.Laws], Late.Laws O C

end Refine.GlazeLevers.Sign
