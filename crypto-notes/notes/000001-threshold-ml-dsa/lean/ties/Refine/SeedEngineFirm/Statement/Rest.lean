import Refine.SeedEngineFirm.Statement.Program
import Refine.SeedEngineFirm.Statement.Relay
import Refine.SeedEngine.Statement.Gr
import Rust.SeedEngineAccount.Funs
/-! # Small calls -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit

/-- **add_even** adds lifted bits as add does, where an odd square counts as the even number below it. -/
def EvenLifts : Prop := ∀ m, Degree m → ∀ (into rho squares : Slice U64) (kept : Option (Slice U64)) (weight : U64), let n := squares.val.length
  0 < n → into.val.length = m * n → rho.val.length = m * n → (∀ e, kept = some e → n ≤ 64 * e.val.length) →
  lifts.add_even into rho squares kept weight ⦃ out => out.val.length = into.val.length ∧ ∀ b, 1 ≤ b → b ≤ 64 → ∀ i < n,
    laneG m b n out.val i = laneG m b n into.val i +
      (weight.val : GR m b) * liftedG (laneG m b n rho.val i) ((nats squares.val)[i]! / 2 * 2 : ℕ) (keptBit kept i) ⦄

/-- The number of a wire, the two switches of a program, and the calls of the engine that read a coordinator. -/
def Getters : Prop := (∀ w : Wire, firm.lanes.Wire.number w = .ok w) ∧
  (∀ c on, Program.follow c = .ok (Full.follow c) ∧ Program.pack c on = .ok (Full.pack on c)) ∧ (Words64 → ∀ P c x, FirmOk P → Keeps P c x →
  relay.Relay.ended c ⦃ b => (b = true ↔ x.next = some (rounds P + 2)) ⦄ ∧
  relay.Relay.impl.plan c ⦃ p => p = P ⦄ ∧ relay.Relay.digest c ⦃ d => bytes d.val = x.g ⦄ ∧
  ∀ p : Public, p.val < P.publics.val.length → let u := shown P p.val
    relay.Relay.public_residues c p ⦃ AsResidues (x.publics p.val) ⦄ ∧
    relay.Relay.public_bits c p ⦃ l => if u.ring = .Bit ∧ (x.publics p.val).There then
      Planes (deg P) 1 u.count.val l.val (x.publics p.val).ks else l.val = [] ⦄ ∧
    relay.Relay.public_wide c p ⦃ AsWide (deg P) 1 u.count.val (x.publics p.val) u.ring ⦄)

end Refine.SeedEngineFirm
