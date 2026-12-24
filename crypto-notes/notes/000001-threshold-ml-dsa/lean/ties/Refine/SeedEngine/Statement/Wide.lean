import Refine.SeedEngine.Statement.Long
/-! # The calls on packed values of up to 56 bits -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine

/-- take_wide returns on all bytes, and refuses another length and a fill bit that is set. put_wide packs the low bits of each word.
add_wide adds or subtracts the values that bytes of the right length hold, modulo 2^64. Counts lie under 2^56. -/
def Wides : Prop := Words64 → ∀ bits : Usize, bits.val ≤ 56 →
  (∀ (b : Slice U8) (count : Usize), count.val < 2 ^ 56 → wire.take_wide b count bits ⦃ r =>
    Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpack bits.val count.val (bytes b.val))) ⦄) ∧
  (∀ (out : alloc.vec.Vec U8) (values : Slice U64), out.val.length < 2 ^ 60 → values.val.length < 2 ^ 56 →
    wire.put_wide out values bits ⦃ r => bytes r.val = bytes out.val ++ pack bits.val ((nats values.val).map (· % 2 ^ bits.val)) ⦄) ∧
  ∀ (x : Slice U64) (b : Slice U8) (plus : Bool), b.val.length = (x.val.length * bits.val + 7) / 8 → wire.add_wide x b bits plus ⦃ y =>
    nats y.val = moved (2 ^ 64) plus (nats x.val) (split bits.val x.val.length (number (bytes b.val))) ⦄

end Refine.SeedEngine
