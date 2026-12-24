import Refine.GlazeLasting.Statement.Held
/-! # The steps from Prove or Fix to the response compute their texts -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Glaze (Runs Words64 cshake text)
open GlazeJoined (setting keyOf)

/-- **The late steps**, on all requests under 2^32 bytes. Fix is a step of the tossed form. The steps that run Check come when no step waits. -/
class Late.Laws [Ext] (O : outParam Relation.Fns) (C : outParam Check.Fns) : Prop where
  prove : ∀ {g A Φ K p P} (msg u : Slice U8), let Γ := setting g A Φ; let κ := keyOf g A K
    Premises g A Φ K → PoolIs O Γ κ p P → msg.length < 2 ^ 32 → u.length < 2 ^ 32 →
    Runs (sign.steps.Pool.prove p g K msg u) (P.prove cshake Γ κ (bytes msg.val) (bytes u.val)) (Gave O Γ κ)
  fix : ∀ {g A Φ K p P} (msg u : Slice U8), let Γ := setting g A Φ; let κ := keyOf g A K
    Premises g A Φ K → PoolIs O Γ κ p P → P.run.ask.tossed → msg.length < 2 ^ 32 → u.length < 2 ^ 32 →
    Runs (sign.tossed.Pool.fix p g K msg u) (P.fix cshake Γ κ (bytes msg.val) (bytes u.val)) (Gave O Γ κ)
  call : ∀ {Γ κ p P} (msg : Slice U8), PoolIs O Γ κ p P → msg.length < 2 ^ 32 →
    Runs (sign.tossed.Pool.call p msg) (P.call cshake (bytes msg.val)) (Gave O Γ κ)
  weigh : ∀ {Γ κ p P L l} (msg : Slice U8), PoolIs O Γ κ p P → P.waiting = none → IsLoaded L l → P.run.On l → msg.length < 2 ^ 32 →
    Runs (sign.steps.Pool.weigh p L msg) (P.weigh cshake C Γ l (bytes msg.val)) fun r y => Gave O Γ κ r y ∧ y.2.run.On l
  «open» : ∀ {Γ κ p P L l} (msg : Slice U8), PoolIs O Γ κ p P → P.waiting = none → IsLoaded L l → P.run.On l → msg.length < 2 ^ 32 →
    Runs (sign.tossed.Pool.open p L msg) (P.open cshake C Γ l (bytes msg.val)) fun r y => Gave O Γ κ r y ∧ y.2.run.On l
  test : ∀ {Γ κ p P L l} (b : Usize) (msg : Slice U8), PoolIs O Γ κ p P → P.waiting = none → IsLoaded L l → P.run.On l → b.val < P.state.length →
    P.run.toss ≠ none → msg.length < 2 ^ 32 → Runs (sign.steps.Pool.test p L b msg) (P.test C l b.val (bytes msg.val)) fun r y =>
      Alike IsWrite r.1 y.1 ∧ PoolIs O Γ κ r.2.1 y.2.1 ∧ IsLoaded r.2.2 y.2.2 ∧ y.2.1.run.On y.2.2
  respond : ∀ {g A Φ K p P w W} (b : Usize) (x : Slice U8), let Γ := setting g A Φ; let κ := keyOf g A K
    Premises g A Φ K → PoolIs O Γ κ p P → b.val < P.run.ask.L.blocks → WeighedIs Γ P.run.ask.L b.val w W → (W.tossed.isSome → P.run.ask.tossed) →
    x.length < 2 ^ 32 → Runs (sign.steps.Pool.respond p g K b w x) (P.respond cshake Γ κ b.val W (bytes x.val)).run fun r y => outcome text r = y
/-- **The late steps compute their texts**, on the laws of the layers below. -/
def Late.Claim : Prop := ∀ [Ext], Words64 → ∀ O C [Relation.Laws O] [Check.Sized] [Check.Laws C] [Strings.Laws] [Tossed.Laws] [Lanes.Laws] [Program.Laws]
  [Streams.Laws] [Session.Base] [Pool.Requests] [Pool.Starts] [Early.Laws], Late.Laws O C

end Refine.GlazeLasting.Sign
