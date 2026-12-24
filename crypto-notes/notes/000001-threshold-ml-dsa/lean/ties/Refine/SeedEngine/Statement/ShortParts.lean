import Refine.SeedEngine.Statement.PartCalls
import Refine.SeedEngine.Statement.ShortRing
/-! # Pads, byte forms and Verdict modulo p

The arms of run.rs for residues modulo p and for their check ring, on words. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives)

/-- pad moves residues by the next ones of a stream, put appends ten bits for each, and negate appends minus the element that the bytes
hold, unless they are malformed. -/
def PutsShort : Prop := Words64 →
  (∀ (x : alloc.vec.Vec U32) st t i plus l j, RedS x.val → Gives st t i → manyBelowP t x.val.length i = some (l, j) →
    run.pad (.Short x) st plus ⦃ r st' => Gives st' t j ∧ ∃ y, r = .Short y ∧ nats y.val = moved 1021 plus (nats x.val) l ⦄) ∧
  ∀ out : alloc.vec.Vec U8, out.val.length < 2 ^ 59 →
    (∀ (x : alloc.vec.Vec U32) ring c, RedS x.val → x.val.length < 2 ^ 56 →
      run.put out (.Short x) ring c ⦃ r => bytes r.val = bytes out.val ++ pack 10 (nats x.val) ⦄) ∧
    ∀ b : Slice U8, run.negate .P26 b out ⦃ o r => match unpackS 26 (bytes b.val) with
      | some l => o = .Ok () ∧ bytes r.val = bytes out.val ++ pack 10 (pCoeffs (-pOf l))
      | none => o = .Err .Malformed ∧ r = out ⦄

/-- The sum over the slots s of L_{j,s} times the blinds toward target v (its rank in a batch, its number in a run) times the tested wires. Slot s has the blinds b s. -/
def BlindsShort : Prop := Words64 → ∀ (r : run.Run) (f : Folds) (t : Slice fp.P) (a : Usize) (w : terms.Weight)
    (b : ℕ → alloc.vec.Vec fp.P) (c v : ℕ), let n := f.tested.val
  r.me.val < 32 → n ≤ 3 → f.further.val.length < 16 → v < c → a.val = n * v → RedPs t.val → t.val.length = n * (1 + f.further.val.length) →
  (∀ s ≤ f.further.val.length, r.store.points.val[(nats (f.blinds :: f.further.val))[s]!]? = some (.P (b s)) ∧ RedPs (b s).val ∧
    (b s).val.length = n * c) →
  run.Run.blinded_p r f t a w ⦃ p => ∃ y, p = .Short y ∧ nats y.val = pCoeffs (∑ s ∈ Finset.range (1 + f.further.val.length),
    dot (((elsP (b s).val).drop (n * v)).take n) (((elsP t.val).drop (n * s)).take n) * inP (weight pointS (-s) w.panel.val r.me.val)) ⦄

end Refine.SeedEngine.Batch
