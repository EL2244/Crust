import Refine.NunatakCores.Statement.Batch
/-! # The calls of batch.rs that another signer makes -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch
open nunatak_cores.layout (Fresh Origin)

/-- **deal and summed**, on a run whose plan has the wires of the summands. -/
def Deals : Prop := Words64 → ∀ r x (F : Fresh), RunOk x.plan → Runs r x →
  (∀ x', (∀ w ∈ F.xi.val, ∃ c < 2 ^ 32, IsWire x.plan w.val .Residue c) → F.top.val ≤ 9 → F.digits.val ≤ 23 →
    (∀ v ∈ F.inputs.val, v.val.length = 22 + F.top.val) →
    (F.inputs.val.length < F.xi.val.length → F.set.val.length = F.digits.val + F.top.val) →
    deal F x = .ok x' → batch.deal r F ⦃ r' => Runs r' x' ⦄) ∧
  ∀ p (v : alloc.vec.Vec (Usize × Usize)) n side s ξ, Cores p → side < 2 → s < p.slots.val → 0 < n → n ≤ 384 →
    pairs v = runs p (size p side) s → F.places.val = placesIn p side s → F.groups.val = groupsIn p side s →
    F.xi.val.length = (chain p).D → (nats F.xi.val).mapM (points x · (n * groupsIn p side s)) = .ok ξ →
    batch.summed r p F v ⦃ z => HoldsQ z.val.val (lineSums p (runs p (size p side) s) n (groupsIn p side s) ξ) ⦄

/-- **place and void**, on up to 64 attempts of one length. -/
def Places : Prop :=
  (∀ (T : Type) [Inhabited T] (copy : core.marker.Copy T), (∀ x, copy.cloneInst.clone x = .ok x) →
    ∀ (o : Slice (alloc.vec.Vec Origin)) (side n : Usize) (new old : Slice T) parts, let l := originsOf (o.val.map (·.val)) side.val
      side.val < 2 → 0 < o.val.length → o.val.length ≤ 64 → (∀ a ∈ o.val, a.val.length = 1 + parts) → 1 ≤ parts → parts ≤ 6 →
      0 < n.val → n.val ≤ 1536 → old.val.length = l.length * n.val → (∀ x, .New x ∈ l → (x.val + 1) * n.val ≤ new.val.length) →
      batch.place copy o side n new old ⦃ r => r.val = placed l n.val new.val old.val ⦄) ∧
  ∀ m (w : Slice U64) (signers count k : Usize) y, Planes m 1 y.length w.val y → y = [] ∨ y.length = count.val * signers.val →
    signers.val ≤ 32 → count.val ≤ 64 → k.val < count.val →
    batch.void w signers count k ⦃ r => (r = true ↔ Void (digitsOf (.k y)) signers.val count.val k.val) ⦄

end Refine.NunatakCores.Prep
