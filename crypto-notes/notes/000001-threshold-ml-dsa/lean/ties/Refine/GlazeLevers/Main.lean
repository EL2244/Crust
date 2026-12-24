import Refine.GlazeLevers.Statement
import Refine.GlazeLevers.Proof.Hidden
import Refine.GlazeLevers.Proof.Class
import Refine.GlazeLevers.Proof.Ring
import Refine.GlazeLevers.Proof.Matrix
import Refine.GlazeLevers.Proof.Layout
import Refine.GlazeLevers.Proof.Chain
import Refine.GlazeLevers.Proof.Program
import Refine.GlazeLevers.Proof.Lanes
import Refine.GlazeLevers.Proof.Coin.Honest
import Refine.GlazeLevers.Proof.Lanes.Weighed
import Refine.GlazeLevers.Proof.Whole
import Refine.GlazeLevers.Proof.Session.Meaning
import Refine.GlazeLevers.Proof.Carries.Moved
import Refine.GlazeLevers.Proof.Sessions
import Refine.GlazeLevers.Proof.Pool
import Refine.GlazeLevers.Proof.Joins
import Refine.GlazeLevers.Proof.Early
import Refine.GlazeLevers.Proof.Late
import Refine.GlazeLevers.Proof.Signer
import Refine.GlazeLevers.Proof.Rules.Marks
import Refine.GlazeLevers.Proof.History
import Refine.GlazeSamples.Main
/-! # The claims hold -/
namespace Refine.GlazeLevers.Main
open GlazeLasting.Main (field)

theorem ringed : Ringed := ⟨Class.claim, fun w => by
  obtain ⟨⟨_, _⟩, -⟩ := field; have := GlazeLasting.Many.claim w; have : Class.Laws := Class.claim; exact Ring.claim, Ring.meaning⟩
theorem projected : Projected := ⟨by obtain ⟨⟨_, -⟩, -⟩ := field; exact Matrix.claim, Matrix.bounds⟩
theorem laid : Laid := ⟨fun w => have := ringed.1; Layout.claim w, Lay.apart⟩
theorem chained : Chained := ⟨fun w => have := laid.1 w; Chain.claim w, Chain.ends⟩
theorem coined : Coined := ⟨fun w => ⟨Program.claim w, Lanes.claim w⟩, Program.linear, Program.honest⟩
theorem weighed : Weighed := ⟨Lanes.squared, Lanes.weighed, Whole.fixed, Whole.fresh⟩
theorem completed : Completed := ⟨Whole.joined, Whole.spared, Whole.errorless, Whole.complete⟩
theorem planned : Planned := ⟨fun w => (sessions w).1, Pool.planned⟩
theorem stepped : Stepped := ⟨fun w => ⟨(sessions w).2.1, (sessions w).2.2.1⟩, Session.meaning⟩
theorem summed : Summed := ⟨⟨Carried.read, Carried.passed, Carried.moved, Carried.taken, Carried.stays⟩, Carried.quotient_right, Carried.carries, Carried.decides, Carried.formed⟩
theorem checked : Checked := ⟨fun w => (sessions w).2.2.2, Check.once⟩
theorem guarded : ∀ [glaze_lasting_levers.Ext], Guarded := Guard.guarded
theorem pooled : Pooled := fun w => by
  obtain ⟨-, -, _, -⟩ := GlazeLasting.Main.streamed w; obtain ⟨-, -, _⟩ := GlazeLasting.Main.argued w; obtain ⟨_, -⟩ := GlazeSamples.Main.stored.1 w
  obtain ⟨_, _⟩ := (GlazeSamples.Main.argued w).2.2.2; have := ringed.1; have := laid.1 w; have := chained.1 w; obtain ⟨_, -⟩ := coined.1 w
  obtain ⟨_, _, _, -⟩ := sessions w
  have q := Pool.requests w; have s := Pool.starts w
  exact ⟨q, s, Pool.claim w _ _⟩
theorem coordinated : Coordinated := fun w => by
  have := laid.1 w; have := chained.1 w; obtain ⟨_, _⟩ := coined.1 w; obtain ⟨_, -, -, _, -⟩ := sessions w; obtain ⟨_, -⟩ := pooled w
  have := GlazeSamples.Beside.claim w; have p := Desk.pools w
  exact ⟨p, Desk.blockClaim w⟩
theorem met : Desk.Joins := Desk.joins
theorem signed : Signed := fun w => by
  obtain ⟨-, -, _, -⟩ := GlazeLasting.Main.streamed w; obtain ⟨-, -, _⟩ := GlazeLasting.Main.argued w; obtain ⟨_, -⟩ := GlazeSamples.Main.stored.1 w
  obtain ⟨-, _⟩ := (GlazeSamples.Main.argued w).2.2.2; obtain ⟨_, _⟩ := coined.1 w; obtain ⟨-, _, -, _, _⟩ := sessions w; obtain ⟨_, _, _⟩ := pooled w
  have := GlazeSamples.Beside.claim w; have := Sign.Early.claim w; have := Sign.Late.claim w GlazeSamples.Prover.text Check.text
  exact Sign.claim _ _ _ w
theorem ruled : Ruled := ⟨Sign.Rules.rules, Sign.Rules.marks, Sign.Rules.cleared, Sign.Rules.ends, Sign.Rules.tries, Sign.Rules.ready⟩
theorem histories : Followed := ⟨Sign.Rules.histories, Sign.Rules.readied⟩

end Refine.GlazeLevers.Main
