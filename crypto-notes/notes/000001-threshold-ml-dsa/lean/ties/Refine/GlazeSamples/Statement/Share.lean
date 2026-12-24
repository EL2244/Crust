import Refine.GlazeLasting.Statement.SetupCalls
import Rust.GlazeSamplesSetup.Funs
/-! # Steps 1 to 3 of the set-up (section 5 of specs/glaze-lasting-samples.md)

These steps are those of section 5 of specs/glaze-lasting.md, so the text is that of Refine.GlazeLasting. The code is the same file on the shape of this crate. -/
noncomputable section
namespace Refine.GlazeSamples.Share
open Aeneas Aeneas.Std Rust glaze_lasting_samples
open Glaze (Runs Words64 text)
open MoulinUnaided.Wire (Holding)
open MoulinUnaided.Ring (big)
open GlazeLasting (AreZ DrawsIs)
open Aeneas.Std.WP
open GlazeLasting.Setup (Ask Seats handOver ofPair lift deal dealt)

def Shaped (s : setup.shape.Shape) (a : Ask) : Prop := s.form = params.Form.SAMPLES ∧ s.threshold.val = a.T ∧ s.parties.val = a.N ∧ a.Fits
/-- **Hand over, lift and deal**, on lists of the lengths that the rounds give, and the returned sums on all bytes. -/
class Laws [Ext] : Prop where
  handOver : ∀ {s a p π d key v} dg (handed : alloc.vec.Vec (alloc.vec.Vec U64)), Shaped s a → Seats p π a → DrawsIs d key →
    List.Forall₂ (Holding ·.val ·) handed.val v → v.map List.length = (List.range a.N).map a.handed →
    Runs (setup.share.hand_over s p d dg handed) (handOver a π key (bytes dg.val) v) fun r y =>
      text r.1 = y.1 ∧ Holding r.2.val y.2 ∧ y.2.length = a.handed π.place
  ofPair : ∀ {s a d key v} (own j : Usize) (x : Slice U64), Shaped s a → DrawsIs d key → own.val < a.N → j.val ∈ a.others own.val → Holding x.val v →
    v.length = a.handed own.val → Runs (setup.share.of_pair s d own j x) (ofPair key own.val j.val v) fun r y => Holding r.wide.val y.1 ∧ Holding r.other.val y.2
  lift : ∀ {s a p π d key v} dg (x : alloc.vec.Vec U64), Shaped s a → Seats p π a → DrawsIs d key → Holding x.val v → v.length = 143360 →
    Runs (setup.share.raise s p d dg x) (lift a π key (bytes dg.val) v) fun r y => text r.1 = y.1 ∧ r.2.val.map big = y.2
  deal : ∀ {s a p π v} dg (o : Slice U64) (w : Slice moulin_mpc.ring.int192.I192), Shaped s a → Seats p π a → Holding o.val v → v.length = 143360 →
    w.length = (a.dealtBy π.place).length → Runs (setup.share.deal s p dg o w) (deal a π (bytes dg.val) v (w.val.map big)) fun r y =>
      text r.1 = y.1 ∧ AreZ r.2.val y.2 ∧ y.2.length = 143360
  dealt : ∀ {s a v} (share : Slice glaze_lasting.zq.Zq) (b : Slice U8), Shaped s a → AreZ share.val v → v.length = 143360 →
    setup.share.dealt s share b ⦃ r => match dealt a v (bytes b.val) with
      | .ok x => r.1 = .Ok () ∧ AreZ r.2.val x | .error e => r.1 = .Err e ∧ r.2 = share ⦄
def Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [GlazeLasting.Streams.Wide], Laws

end Refine.GlazeSamples.Share
