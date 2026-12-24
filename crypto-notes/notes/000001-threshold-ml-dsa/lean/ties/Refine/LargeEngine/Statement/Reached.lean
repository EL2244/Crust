import Refine.LargeEngine.Statement.Relay
/-! # The premises on runs can be met -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Refine.SeedEngine

/-- The code holds the party s, which has its sizes, has not passed and runs on the keys k. -/
def Party.Held (s : Party) (k : keys.Keys) : Prop := (∃ r, IsParty r s) ∧ s.Ready ∧ ¬ s.Passed ∧ s.Owns k ∧ storedOf k = s.keys
/-- At such a party some reply passes all tests, and the step gives a message and the party x. -/
def Party.Goes (k : keys.Keys) (fresh : Common.Bytes) (s x : Party) : Prop := s.Held k ∧ ∃ (b : Slice U8) (m : Common.Bytes),
  b.val.length < 2 ^ 56 ∧ (s.step k (bytes b.val) fresh).run = some (.ok (some m, x))
/-- The code holds the coordinator d, which has its sizes, and it answers some messages of all holders and becomes x. -/
def Desk.Goes (d x : Desk) : Prop := (∃ r, IsDesk r d) ∧ d.Ready ∧ ¬ d.Ended ∧ ∃ (m : Slice (alloc.vec.Vec U8)) (out : _),
  m.val.length = d.plan.terms.n.val ∧ (∀ b ∈ m.val, b.val.length < 2 ^ 48) ∧
  Desk.answer { d with round := d.round + 1 } (owned m.val) = .ok (out, x)

/-- **The premises can be met together,** on a plan for 25 holders with given, chosen and open vectors. The proof takes a plan on bits.

Two parts are runs. From the start, steps on some replies pass Deal, the places and Notes, and reach a party with a prover at the first level.
From its first state, the coordinator answers some messages of all holders in each round up to the last one. The two runs are not joined.

The other states are set by hand. At Echo, at Form and at Blind some reply passes and gives a party at the next stage, and at Last some reply
passes and gives a party after the pass. A run that a refusal has ended and a stopped coordinator exist. At Notes
a party takes the reply of a coordinator with its digest. No run of a party is shown to pass a
level, or to pass as a whole, since a coin must miss the nodes.

The rules of a finished plan hold for plans with a lift, with a place by values on residues and with a place into the widest ring. No run on
these plans, and so none on residues, is shown. -/
def RunCanHold : Prop := Words64 →
  (∃ (k : keys.Keys) (P : program.Plan) (q : keys.Request) (fresh : Array U8 32#usize), Fit k ∧ Formed P ∧ P.terms.n.val = 25 ∧ (∃ w, Open P w) ∧
    q.body.val.length < 2 ^ 56 ∧
    (∃ salt given chosen G C s m x, AreData given G ∧ AreData chosen C ∧ G ≠ [] ∧ C ≠ [] ∧
      (Party.start k P q salt G C (bytes fresh.val)).run = some (.ok (s, m)) ∧ Relation.ReflTransGen (Party.Goes k (bytes fresh.val)) s x ∧
      x.Held k ∧ x.plan = P ∧ stage P x.round = .Level 0#usize ∧ x.prover.isSome) ∧
    (∃ r d x, relay.Relay.new P q = .ok (.Ok r) ∧ IsDesk r d ∧ Relation.ReflTransGen Desk.Goes d x ∧ (∃ r, IsDesk r x) ∧ x.Ready ∧ x.Ended) ∧
    (∀ y ∈ [(places.Stage.Echo, places.Stage.Form), (.Form, .Blind), (.Blind, .Last)], ∃ s x : Party, s.plan = P ∧ x.plan = P ∧
      stage P s.round = y.1 ∧ stage P x.round = y.2 ∧ s.Goes k (bytes fresh.val) x ∧ x.Held k) ∧
    ∃ (s x : Party) (b : Slice U8), s.plan = P ∧ stage P s.round = .Last ∧ s.Held k ∧ b.val.length < 2 ^ 56 ∧
      (s.step k (bytes b.val) (bytes fresh.val)).run = some (.ok (none, x)) ∧ (∃ r, IsParty r x) ∧ x.Ready ∧ x.Passed) ∧
  (∃ r, Dropped r) ∧ (∃ r, Halted r) ∧
  (∃ (s x : Party) (d : Desk) (k : _) (m : List Common.Bytes) (y : _), s.Ready ∧ d.Ready ∧ s.plan = d.plan ∧ s.round = d.round + 1 ∧
    s.view = d.view ∧ m.length = d.plan.terms.n.val ∧ Desk.answer { d with round := d.round + 1 } m = .ok y ∧
    (s.take k (y.1.getD s.me [])).run = some (.ok x) ∧ stage s.plan s.round = .Notes) ∧
  ∀ t, Valid t → (∃ P, Formed P ∧ P.terms = t ∧ ∃ s ∈ P.steps.val, IsLift s) ∧
    ∀ y ∈ [(base.Ring.Q, program.To.Equal), (.Wide, .Coordinates 1#usize)],
      ∃ P, Formed P ∧ P.terms = t ∧ ∃ s ∈ P.steps.val, s.ring = y.1 ∧ ∃ w, s.kind = .Values y.2 w

end Refine.LargeEngine
