import Refine.SeedEngine.Statement.Parts
import Rust.SeedEngineRun.Funs
/-! # The free functions of run.rs compute these -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives)

/-- pad moves a part by the next vector of a stream, and put appends its byte form. -/
def PutsParts : Prop := Words64 → ∀ ring (c : Usize) part v, c.val < cap → IsPart ring c.val part v →
  (∀ st t i plus pad j, Gives st t i → nextVec t i ring c.val = some (pad, j) →
    run.pad part st plus ⦃ r st' => IsPart ring c.val r (v.move plus pad) ∧ Gives st' t j ⦄) ∧
  ∀ m (out : alloc.vec.Vec U8), Degree m → 0 < c.val → out.val.length < 2 ^ 59 →
    run.put out part ring c ⦃ r => bytes r.val = bytes out.val ++ encode m ring v ⦄

/-- The pads of Verdict, and minus its reply. -/
def Covers : Prop := Words64 →
  (∀ (k : keys.Keys) rings (parts : Slice terms.Part) v (ends : Slice Usize) (u : U8) (g : Array U8 64#usize) v', k.me.val < 256 → Marked k →
    (∀ l ∈ ends.val, l.val < 256 ∧ l.val < k.pairs.val.length ∧ l ≠ k.me) → AreParts rings parts.val v →
    covered k rings u.val (bytes g.val) (nats ends.val) v = some v' → run.cover k parts ends u g ⦃ r => AreParts rings r.val v' ⦄) ∧
  ∀ (rings : Slice Ring) (reply : Slice U8), (∀ ring ∈ rings.val, CheckRing ring) → rings.val.length < cap →
    reply.val.length = eachBytes rings.val →
    run.negated rings reply ⦃ r => Matches (fun v b => bytes v.val = b) r (orElse .Malformed (negated rings.val (bytes reply.val))) ⦄

/-- The cut of padded terms. -/
def Cuts : Prop := Words64 → ∀ (d : Slice U32) (k : Cut), Red d.val → 0 < k.group.val → k.group.val ∣ d.val.length → k.bits.val ≤ 13 →
  run.cells d k ⦃ v c => HoldBits (d.val.length / k.group.val) v (Nat.ofDigits 2 (voids k (nats d.val))) ∧
    nats c.val = cells k (nats d.val) ∧ ∀ x ∈ c.val, x.val < 2 ^ k.bits.val ⦄

/-- Small helpers on lists. -/
def Helps : Prop :=
  (∀ n : Usize, run.nothing n ⦃ r => r.val = List.replicate n.val .None ⦄) ∧
  (∀ m n (l : Slice U64) (c : Usize), l.val.length = n * ((c.val + 63) / 64) →
    run.clear_fill l c ⦃ r => Planes m n c.val r.val (lanesOf m n c.val l.val) ⦄) ∧
  (Words64 → ∀ (T : Type) (copy : core.marker.Copy T) (zero : core.default.Default T) z, (∀ a, copy.cloneInst.clone a = .ok a) →
    zero.default = .ok z → ∀ (rows gaps : Slice T) (c slots : Usize), c.val < cap → slots.val ≤ 32 → c.val * slots.val ≤ rows.val.length →
    run.beside copy zero rows gaps c slots ⦃ r =>
      r.val = (List.range slots.val).flatMap fun s => (rows.val.drop (c.val * s)).take c.val ++ [gaps.val.getD s z] ⦄) ∧
  ∀ (last : Slice Usize) (w to' : Usize) (h : w.val < last.val.length),
    run.raise last w to' ⦃ r => nats r.val = (nats last.val).set w.val (max last.val[w.val].val to'.val) ⦄

/-- last_reads gives the last read of each wire. -/
def LastReads : Prop := Words64 → ∀ P, Regular P → ReadersOk P →
  run.last_reads P ⦃ r => nats r.val = (List.range P.nodes.val.length).map (lastRead P) ⦄

end Refine.SeedEngine.Batch
