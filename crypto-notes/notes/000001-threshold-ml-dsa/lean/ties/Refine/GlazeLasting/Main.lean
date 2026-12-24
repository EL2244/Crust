import Refine.GlazeLasting.Statement
import Refine.GlazeLasting.Proof.Arith
import Refine.GlazeLasting.Proof.Params
import Refine.GlazeLasting.Proof.Sponges
import Refine.GlazeLasting.Proof.Many
import Refine.GlazeLasting.Proof.Streams
import Refine.GlazeLasting.Proof.Wide
import Refine.GlazeLasting.Proof.Ring
import Refine.GlazeLasting.Proof.Slots
import Refine.GlazeLasting.Proof.Vectors
import Refine.GlazeLasting.Proof.Adjoint
import Refine.GlazeLasting.Proof.Meaning
import Refine.GlazeLasting.Proof.Code
import Refine.GlazeLasting.Proof.Columns
import Refine.GlazeLasting.Proof.Trees
import Refine.GlazeLasting.Proof.Grown
import Refine.GlazeLasting.Proof.Honest
import Refine.GlazeLasting.Proof.Store
import Refine.GlazeLasting.Proof.Matrix
import Refine.GlazeLasting.Proof.Coin
import Refine.GlazeLasting.Proof.Relation
import Refine.GlazeLasting.Proof.Strings
import Refine.GlazeLasting.Proof.Complete
import Refine.GlazeLasting.Proof.Session
import Refine.GlazeLasting.Proof.Check
import Refine.GlazeLasting.Proof.Check.Meaning
import Refine.GlazeLasting.Proof.Pool
import Refine.GlazeLasting.Proof.Desk
import Refine.GlazeLasting.Proof.Joins
import Refine.GlazeLasting.Proof.Early
import Refine.GlazeLasting.Proof.Late
import Refine.GlazeLasting.Proof.Signer
import Refine.GlazeLasting.Proof.Rules
import Refine.GlazeLasting.Proof.Bodies
import Refine.GlazeLasting.Proof.Model.Sums
import Refine.GlazeLasting.Proof.Setup.Desk
import Refine.GlazeLasting.Proof.Setup.Engine
import Refine.GlazeLasting.Proof.Setup.Links
import Refine.GlazeLasting.Proof.Setup.Transfers
import Refine.GlazeLasting.Proof.Setup.Share
import Refine.GlazeLasting.Proof.Setup.Rows
import Refine.GlazeLasting.Proof.Setup.Tests
import Refine.GlazeLasting.Proof.Setup.Party
import Refine.GlazeLasting.Proof.Setup.Staged
import Refine.GlazeLasting.Proof.Setup.Lattice
import Refine.GlazeLasting.Proof.Setup.Handed
import Refine.GlazeLasting.Proof.Setup.Honest
import Refine.GlazeLasting.Proof.Setup.Loads
import Refine.GlazeLasting.Proof.Setup.Closes
import Refine.GlazeLasting.Proof.History
import Refine.GlazeLasting.Proof.Keyed
/-! # The theorems on the crate glaze-lasting -/
namespace Refine.GlazeLasting.Main

theorem field : Field := ⟨Arith.claim, Params.claim⟩
theorem streamed : Streamed := fun w =>
  have := Arith.laws; have m := Many.claim w
  ⟨Sponges.claim w, m, Streams.claim w, Streams.wideClaim w, Streams.meaning⟩
theorem ringed : Ringed := fun w =>
  have := Arith.laws; have := Arith.quad; have := Many.claim w
  ⟨Ring.claim.1, Ring.slotsClaim, Ring.drawnClaim, Code.claim.2, Code.claim.1, Ring.adjoins, Ring.meaning, Code.zero, Ring.claim.2⟩
theorem planted : Planted := fun w =>
  have := Arith.laws; have := Sponges.claim w; have := (ringed w).2.2.2.1
  ⟨Trees.claim w, Trees.expands w, Trees.punctures w, Trees.honest⟩
theorem stored : Stored := fun w =>
  have := Arith.laws; have := (streamed w).2.2.1; have := (ringed w).1; have := (ringed w).2.2.2.1; have := (planted w).1
  ⟨Store.claim, Store.loads _, Store.marks, Store.returns⟩
theorem projected : Projected := have := Arith.laws; ⟨Matrix.claim, Matrix.reads, Matrix.bounds, Matrix.tabled⟩
theorem coined : Coined := fun w => ⟨Layout.claim w, Program.claim w, Lanes.claim w, Coin.apart⟩
theorem argued : Argued := fun w => ⟨Relation.claim w, Relation.placed, Strings.claim w⟩
theorem complete : Relation.Complete := Relation.complete
theorem twins : Relation.Joins := Relation.joins
theorem checked : Checked := fun w => by
  have := Arith.laws
  obtain ⟨-, -, _, _, -⟩ := streamed w; obtain ⟨_, _, _, _, -⟩ := ringed w; obtain ⟨_, _, -⟩ := planted w; obtain ⟨_, -⟩ := stored w
  obtain ⟨_, _, -⟩ := projected
  have b := Session.small w
  exact ⟨b, Session.claim w _ _, (Check.computes w _).1, (Check.computes w _).2, Check.product, Check.once⟩
theorem pooled : Pooled := fun w => by
  obtain ⟨-, -, _, -⟩ := streamed w; obtain ⟨_, -⟩ := stored w; obtain ⟨_, _, -⟩ := coined w; obtain ⟨_, -, _⟩ := argued w
  obtain ⟨_, _, -⟩ := checked w
  have q := Pool.requests w
  exact ⟨q, Pool.starts w, fun t => have := Tossed.claim t; Pool.claim w _ _⟩
theorem coordinated : Coordinated := fun w => by
  obtain ⟨_, -, _, -⟩ := checked w; obtain ⟨_, -⟩ := pooled w
  exact ⟨Desk.pools w, Desk.blockClaim w⟩
theorem joined : Desk.Joins := Desk.joins
theorem keyed : Sign.Delivers := Sign.delivers
theorem signed : Signed := fun w t => by
  obtain ⟨-, -, _, -⟩ := streamed w; obtain ⟨_, -⟩ := stored w; obtain ⟨-, _, _, -⟩ := coined w; obtain ⟨_, -, _⟩ := argued w
  obtain ⟨_, -, _, _, -⟩ := checked w; obtain ⟨_, _, p⟩ := pooled w
  have := p t; have := Tossed.claim t; have := Sign.Early.claim w; have := Sign.Late.claim w Relation.spec checks
  exact Sign.claim _ _ _ w
theorem ruled : Sign.Rules := Sign.Rules.rules
theorem histories : Sign.Histories := Sign.Rules.histories
theorem arranged : Arranged :=
  have := Arith.laws; ⟨Setup.Engine.claim.1, Setup.Desk.claim.1, Setup.Desk.claim.2, Setup.Engine.claim.2.1, Setup.Engine.claim.2.2⟩
theorem stepped : Stepped := fun w => by
  have := Arith.laws; have r := Setup.Code.row
  obtain ⟨_, -, _, _, -⟩ := streamed w; obtain ⟨-, -, -, _, -⟩ := ringed w; obtain ⟨_, _, _, -⟩ := planted w
  have t := Setup.Transfers.claim w Trees.grown
  exact ⟨Setup.Links.claim w, t, Setup.Shares.claim w, Setup.Rows.claim w _ _, Setup.Tests.claim w _ _, r⟩
theorem formed : Formed := fun w => by
  have := Arith.laws
  obtain ⟨-, -, _, -⟩ := streamed w; obtain ⟨_, _, _, _, _, -⟩ := stepped w
  exact Setup.Party.claim w _ _
theorem staged : Setup.Staged := Setup.Prg.staged
theorem onLattice : Setup.OnLattice := Setup.OnLattice.claim formed arranged.2.2.1
theorem fitted : Fitted := ⟨Setup.Shared.claim, Setup.Honest.honest, Setup.Loading.loads, Setup.replies, Setup.opening, Setup.sends, Setup.closes⟩
theorem modelled : Modelled := ⟨Model.claim, Lanes.modelled, Program.modelled, Program.honest⟩

end Refine.GlazeLasting.Main
