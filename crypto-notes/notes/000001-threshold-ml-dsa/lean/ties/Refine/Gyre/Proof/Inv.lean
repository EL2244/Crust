import Refine.Gyre.Proof.Used
/-! # The invariant of a member, and the form of the lemmas on its steps -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre
variable [gyre.Ext] (O : Party.Oracles)

def Phase (keyed : Bool) (x : member.Member) (y : Party.Member) : Prop := match y.phase with
  | .hello seed => x.stage = .Hello ∧ bytes x.batch_seed.val = seed ∧ bytes x.spare_seed.val = y.spareSeed ∧
      bytes x.hello.val = y.hello ∧ Party.helloHead ≤ y.hello.length ∧ x.received.val = [] ∧ x.missing.val = [] ∧ x.failed = false ∧ Blank x
  | .dealt header own got => x.stage = .Dealt ∧ Joined x y ∧ Secrets x y ∧ Deals O x y header own ∧ seeds x.received = got ∧
      got.length ≤ 128 ∧ x.missing.val = [] ∧ x.failed = false ∧ Blank x
  | .objected own got missing failed test => x.stage = .Objected ∧ Joined x y ∧ Secrets x y ∧ seeds x.received = got ∧
      nats x.missing.val = missing ∧ x.failed = failed ∧ bytes x.waiting.val = test ∧ test.length < 2 ^ 32 ∧ Blank x ∧
      ∃ header D req, Deals O x y header own ∧ y.wellFormed O header test = some (D, req) ∧ D.length ≤ got.length ∧ ∀ i ∈ missing, i ∈ D ∧ i ≠ y.me
  | .running r => Joined x y ∧ y.task.who.T ≤ r.members.length ∧ match r.vote with
    | .none => if r.locked then LinksIs O x.links y r false ∧ Used keyed x y r ∧ (x.stage ≠ .Finished → bytes x.view.val = r.view)
      else Secrets x y ∧ Before O x y r ∧ bytes x.view.val = r.view
    | .cast => x.stage = .Voted ∧ Secrets x y ∧ LinksIs O x.links y r false
    | .disclosed => x.stage = .Finished
def Inv (keyed : Bool) (x : member.Member) (y : Party.Member) : Prop := Base O keyed x y ∧ Phase O keyed x y
/-- The identity of the current call. -/
def caller (x : member.Member) (me : task.Identity) : Party.Identity := identity me (bytes x.hedge.val)
/-- A step that cannot abort gives the reply and the state `s`. It keeps the count of messages and the hedge. -/
def Says (keyed : Bool) (x : member.Member) (s : Bytes × Party.Member) (r : alloc.vec.Vec U8) (x' : member.Member) : Prop :=
  x'.seen = x.seen ∧ x'.hedge = x.hedge ∧ bytes r.val = s.1 ∧ Inv O keyed x' s.2
/-- A step from `x`, which stands for `y`, gives the reply `s`. An abort leaves `y` as it is. -/
def Gives (keyed : Bool) (x : member.Member) (y : Party.Member) (s : Party.Reply)
    (r : core.result.Result (alloc.vec.Vec U8) message.Abort) (x' : member.Member) : Prop :=
  match r, s with
  | .Ok b, .ok c => Says O keyed x c b x'
  | .Err e, .error e' => abort e = e' ∧ x'.seen = x.seen ∧ x'.hedge = x.hedge ∧ Inv O keyed x' y
  | _, _ => False
end Refine.Gyre
