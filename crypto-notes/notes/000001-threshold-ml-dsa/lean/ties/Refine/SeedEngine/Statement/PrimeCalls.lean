import Refine.SeedEngine.Statement.Prime
import Rust.SeedEngineRings.Funs.Prime
/-! # The calls of prime.rs compute modulo P and in the field of P^6 elements -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine
open Refine.Mldsa (Gives)

/-- Residues, their points and weights, the two second forms, and the star of at most 32 polynomials. -/
def InP : Prop := prime.P ⦃ r => r.val = wideP ⦄ ∧ (∀ x : U128, x.val < 2 ^ 110 → prime.reduce x ⦃ r => r.val = x.val % wideP ⦄) ∧
  (∀ a b : U64, a.val * b.val < 2 ^ 110 → prime.mul a b ⦃ r => IsP r (resP a * resP b) ⦄) ∧
  (∀ a b : U64, a.val < wideP → (b.val < wideP → prime.add a b ⦃ r => IsP r (resP a + resP b) ⦄ ∧ prime.sub a b ⦃ r => IsP r (resP a - resP b) ⦄) ∧
    (b.val < 2 ^ 49 → prime.power a b ⦃ r => IsP r (resP a ^ b.val) ⦄) ∧ prime.inverse a ⦃ r => IsP r (Ring.inverse (resP a)) ⦄ ∧
    prime.down a ⦃ r => r.val = 2 ^ 41 * a.val / wideP ⦄) ∧
  (∀ a : U64, a.val < 2 ^ 17 → prime.up a ⦃ r => r.val = 330 * q * a.val + a.val / 2 ^ 16 ∧ r.val < wideP ⦄) ∧
  (∀ (U : U32) (j : Usize), j.val < 32 →
    prime.phi U j ⦃ r => IsP r (phi pointP 0 U.val j.val) ⦄ ∧ prime.lagrange U j ⦃ r => IsP r (weight pointP 0 U.val j.val) ⦄) ∧
  ∀ (x s : Slice U64) (count : Usize), let p := s.val.length / 256
    RedP x.val → RedP s.val → p ≤ 32 → 256 * p ≤ x.val.length → count.val ≤ 256 → prime.star x s count ⦃ r => r.val.length = count.val ∧
      ∀ i < count.val, IsP r.val[i]! (starAt p (fun k => resP x.val[k]!) (fun k => resP s.val[k]!) 0 i) ⦄

/-- The field of P^6 elements. -/
def InSix : Prop := prime.Six.Insts.CoreDefaultDefault.default ⦃ r => IsSix r 0 ⦄ ∧
  (∀ v : Slice U64, 6 ≤ v.val.length → prime.Six.of v ⦃ r => r.val = v.val.take 6 ⦄) ∧
  (∀ v : Slice U64, prime.elements v ⦃ r => r.val.map (·.val) = (List.range (v.val.length / 6)).map fun i => (v.val.drop (6 * i)).take 6 ⦄) ∧
  ∀ (a b : prime.Six) (c : U64), RedP a.val → RedP b.val → c.val < wideP →
    prime.Six.plus a b ⦃ r => IsSix r (elSix a + elSix b) ⦄ ∧ prime.Six.minus a b ⦃ r => IsSix r (elSix a - elSix b) ⦄ ∧
    prime.Six.times a b ⦃ r => IsSix r (elSix a * elSix b) ⦄ ∧ prime.Six.scale a c ⦃ r => IsSix r (elSix a * inSix (resP c)) ⦄

/-- The draws return if the stream holds enough strings under the greatest multiple of P. -/
def DrawsP : Prop := ∀ st t i, Gives st t i →
  (∀ x j, belowWide t i = some (x, j) → prime.draw st ⦃ r st' => r.val = x ∧ Gives st' t j ⦄) ∧
  ∀ l j, manyBelowWide t 6 i = some (l, j) → prime.Six.draw st ⦃ r st' => nats r.val = l ∧ RedP r.val ∧ Gives st' t j ⦄

/-- The readers return on all bytes, for counts under 2^56. The writers append to vectors under 2^59 bytes. -/
def BytesP : Prop := Words64 → prime.Six.BYTES.val = 37 ∧
  (∀ (b : Slice U8) (count : Usize) (whole : Bool), count.val < 2 ^ 56 →
    prime.take b count ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackP count.val (bytes b.val))) ⦄ ∧
    prime.take_ring b whole count ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpackPrimes whole count.val (bytes b.val))) ⦄ ∧
    prime.Six.decode b ⦃ r => Matches (fun a l => nats a.val = l) r (orElse .Malformed (unpackP 6 (bytes b.val))) ⦄) ∧
  ∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 59 →
    (∀ a : prime.Six, RedP a.val → prime.Six.encode a out ⦃ r => bytes r.val = bytes out.val ++ sixBytes (elSix a) ⦄) ∧
    ∀ (values : Slice U64) (whole : Bool), values.val.length < 2 ^ 56 → RedP values.val →
      prime.put_ring out values whole ⦃ r => bytes r.val = bytes out.val ++ packPrimes whole (nats values.val) ⦄

end Refine.SeedEngine
