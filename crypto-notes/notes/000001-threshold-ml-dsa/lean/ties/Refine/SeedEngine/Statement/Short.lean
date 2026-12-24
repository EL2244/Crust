import Refine.SeedEngine.Statement.ShortRing
import Rust.SeedEngineShort.Funs
/-! # The calls on residues modulo p and on their check ring compute in these rings -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine
open Refine.Mldsa (Gives)

/-- Residues, their points and weights. Slot s is the point -s. -/
def InS : Prop := (∀ x : U32, fp.reduce x ⦃ r => r.val = x.val % 1021 ⦄) ∧ (∀ x : U64, fp.reduce_word x ⦃ r => r.val = x.val % 1021 ⦄) ∧
  (∀ a b : U32, a.val < 1021 → b.val < 1021 → fp.add a b ⦃ r => IsS r (resS a + resS b) ⦄ ∧ fp.sub a b ⦃ r => IsS r (resS a - resS b) ⦄ ∧
    fp.mul a b ⦃ r => IsS r (resS a * resS b) ⦄ ∧ fp.inverse a ⦃ r => IsS r (Ring.inverse (resS a)) ⦄) ∧
  ∀ (U : U32) (j s : Usize), j.val < 32 → s.val ≤ 32 →
    fp.phi_at U j s ⦃ r => IsS r (phi pointS (-s.val) U.val j.val) ⦄ ∧ fp.lagrange_at U j s ⦃ r => IsS r (weight pointS (-s.val) U.val j.val) ⦄

/-- BelowP returns if the stream holds enough strings under p. take returns on all bytes, and refuses another length, a fill bit that
is set and a value of p or more. elements joins 26 residues to an element. -/
def BytesS : Prop :=
  (∀ st t i (out : Slice U32) l j, Gives st t i → manyBelowP t out.val.length i = some (l, j) →
    fp.residues st out ⦃ st' r => nats r.val = l ∧ Gives st' t j ⦄) ∧
  (Words64 → ∀ (b : Slice U8) (count : Usize), count.val < 2 ^ 56 →
    fp.take b count ⦃ r => Matches Hold r (orElse .Malformed (unpackS count.val (bytes b.val))) ⦄) ∧
  ∀ v : Slice U32, RedS v.val → fp.elements v ⦃ r => RedPs r.val ∧ elsP r.val = pList (v.val.length / 26) (nats v.val) ⦄

/-- The check ring. -/
def InP26 : Prop := IsP26 fp.P.ZERO 0 ∧ ∀ (a b : fp.P) (c : U32) (n : Usize), RedS a.val → RedS b.val → c.val < 1021 →
  fp.P.plus a b ⦃ r => IsP26 r (elP a + elP b) ⦄ ∧ fp.P.minus a b ⦃ r => IsP26 r (elP a - elP b) ⦄ ∧
  fp.P.times a b ⦃ r => IsP26 r (elP a * elP b) ⦄ ∧ fp.P.scale a c ⦃ r => IsP26 r (elP a * inP (resS c)) ⦄ ∧
  fp.P.embed c ⦃ r => IsP26 r (inP (resS c)) ⦄ ∧ fp.P.is_node a ⦃ r => (r = true ↔ Meets nodeP (elP a)) ⦄ ∧
  (n.val ≤ 15 → fp.P.basis n a ⦃ r => RedPs r.val ∧ elsP r.val = (List.range n.val).map fun j => lag nodeP n.val j (elP a) ⦄) ∧
  (∀ x y : Slice fp.P, RedPs x.val → RedPs y.val → x.val.length = y.val.length →
    fp.P.dot x y ⦃ r => IsP26 r (dot (elsP x.val) (elsP y.val)) ⦄) ∧
  ∀ st t i l j, Gives st t i → manyBelowP t 26 i = some (l, j) → fp.P.draw st ⦃ r st' => nats r.val = l ∧ Gives st' t j ⦄

end Refine.SeedEngine
