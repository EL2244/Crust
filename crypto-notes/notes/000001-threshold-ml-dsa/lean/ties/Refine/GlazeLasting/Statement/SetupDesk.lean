import Rust.GlazeLastingSetup.Funs
import Refine.GlazeLasting.Statement.SetupShape
import Refine.Glaze.Statement.Calls
/-! # The request and the coordinator of a set-up compute the text -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Glaze (Words64 text)
open MoulinUnaided.Wire (Box ChannelIs Engine GatherIs Holding Seat calls)

/-- The late form, with T and N in their ranges. -/
def ShapeIs (s : setup.shape.Shape) (a : Ask) : Prop := s.form = params.Form.LATE ∧ s.threshold.val = a.T ∧ s.parties.val = a.N ∧ a.Fits
def RequestIs (q : setup.Request) (a : Ask) : Prop := ShapeIs q.shape a ∧ bytes q.key.val = a.key

variable [Ext] {E ε ω : Type}
/-- The lists by receiver have the lengths of the round, and the open round has its fields. -/
structure DeskIs (En : Engine ε ω) (L : moulin_mpc.layout.Layout) (c : setup.coordinator.Coordinator E) (d : Desk) : Prop where
  (shape : ShapeIs c.shape d.ask) (round : c.round.val = d.round ∧ d.round ≤ 23) (layout : c.prep.layout = L)
  channel : ChannelIs c.channel d.ch ∧ ¬ d.ch.party ∧ d.ch.parties = ⟨false, d.ask.indices, 0⟩ ∧ (d.ch.task ≠ none → d.round = 0)
  gather : Option.Rel (fun G g => GatherIs G g ∧ g.parties = d.ch.parties ∧ g.fields = d.ask.fields En d.round) c.gather d.gather
  small : List.Forall₂ (Holding ·.val ·) c.small.val d.small ∧ d.small.length = d.ask.N ∧
    ∀ h < d.ask.N, d.small[h]!.length = if d.round = 10 then d.ask.handed h else 0
  large : List.Forall₂ (AreZ ·.val ·) c.large.val d.large ∧ d.large.length = d.ask.N ∧
    ∀ h < d.ask.N, d.large[h]!.length = if d.round = 11 then d.ask.sums else 0
  links : List.Forall₂ (owned ·.val = ·) c.links.val d.links ∧ d.links.length = d.ask.N ∧
    ∀ h < d.ask.N, d.links[h]!.length = d.ask.N ∧ ∀ y ∈ d.links[h]!, y.length < 2 ^ 20

/-- **A request** in the late form is refused just outside the ranges of T and N, and its layout is that of the text. -/
def Requests : Prop := Words64 → ∀ key T N, let a : Ask := ⟨bytes key.val, T.val, N.val⟩
  setup.Request.new key T N params.Form.LATE ⦃ r => Alike (fun q _ => RequestIs q a) r (need a.Fits .Task) ⦄ ∧
  ∀ s, ShapeIs s a → s.layout ⦃ L => L.ciphertexts.val = a.ciphertexts ∧ L.pairs.val.map (fun x => (x.val[0]!.val, x.val[1]!.val)) = a.pairs ∧
    L.shown.val.flatMap (fun r => List.range' r.start.val (r.end.val - r.start.val)) = a.shown ∧ L.tosses.val = 3 ⦄
/-- **The coordinator** starts, takes each message and closes each round as the text does, on any place and any bytes, for an engine that meets Box.
A refusal changes nothing. -/
def Desks : Prop := Words64 → ∀ (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) σ q a L (_ : Box I L En σ),
  RequestIs q a → q.shape.layout = .ok L → σ.signers = a.indices →
  setup.coordinator.Coordinator.new I q ⦃ r => DeskIs En L r.1 (Desk.start En a).1 ∧ text r.2 = (Desk.start En a).2 ⦄ ∧
  ∀ c d, DeskIs En L c d → d.ask = a →
    (∀ i (y : Slice U8), c.take I i y ⦃ r => match d.take i.val (bytes y.val) with
      | .ok d' => r.1 = .Ok () ∧ DeskIs En L r.2 d' | .error e => r.1 = .Err e ∧ r.2 = c ⦄) ∧
    c.close I ⦃ r => match d.close calls En with
      | .ok (x, d') => (∃ y, r.1 = .Ok y ∧ owned y.1.val = x.1 ∧ y.2.map (bytes ·.val) = x.2) ∧ DeskIs En L r.2 d'
      | .error e => r.1 = .Err e ∧ r.2 = c ⦄
/-- The coordinator rests on the laws of the arithmetic. -/
def Desk.Claim : Prop := ∀ [Ext], Requests ∧ ∀ [Arith.Laws], Desks

end Refine.GlazeLasting.Setup
