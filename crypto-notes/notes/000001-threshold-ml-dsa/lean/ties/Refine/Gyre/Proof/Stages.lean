import Refine.Gyre.Proof.Defs
import Rust.Gyre.Funs.Member
/-! # The relation between a Rust member and a member of the specification -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
variable [gyre.Ext] (O : Party.Oracles)

def seeds (l : alloc.vec.Vec (Array U8 32#usize)) : List Bytes := l.val.map (bytes ·.val)
def named (d : Option (Array U8 64#usize)) : Option Bytes := d.map (bytes ·.val)
/-- A member of a resharing clears its share and its link seed once it has given. A replayed member holds neither from the start. -/
def Cleared (x : member.Member) : Prop := x.task.kind = .Reshare ∧ x.key.val = []
/-- A member that joined, and so has a hello, has not yet given. -/
def Armed (x : member.Member) : Prop := x.hello.val ≠ [] → ¬ Cleared x
/-- What holds at every stage. A member that joined holds its share of `s₁` and the transform of it until it clears them. -/
structure Base (keyed : Bool) (x : member.Member) (y : Party.Member) : Prop where
  (task : TaskIs x.task y.task) (valid : y.task.Valid O) (called : bytes x.task_name.val = y.task.name O)
  (me : x.links.me.val = y.me ∧ y.me ∈ y.task.who.all) (link : ¬ Cleared x → bytes x.link.val = y.link)
  (hedge : bytes x.hedge_seed.val = y.hedge) (calls : x.calls.val = y.calls) (seen : x.seen.val = y.seen)
  (stated : named x.stated = y.stated) (earlier : named x.earlier = y.earlier) (approved : named x.approved = y.approved)
  (stored : Option.Rel (fun a b => ShareIs a b.1 ∧ bytes x.certificate.val = b.2) x.stored y.stored) (last : x.last = y.last)
  (key : keyed = true → x.hello.val ≠ [] ∧ (¬ Cleared x → ∀ s ∈ x.task.sharing,
    Holds x.key.val (List.ofFn y.s1) ∧ finish.transformed s.key x.key.deref = .ok x.key_hat))
/-- The member has accepted a list. -/
structure Joined (x : member.Member) (y : Party.Member) : Prop where
  (shape : BatchIs x.shape y.batch) (sane : Sane y.batch) (mine : y.me ∈ y.batch.listed) (f : y.batch.f = y.task.who.f)
  (within : ∀ i ∈ y.batch.listed, i ∈ y.task.who.all)
  (count : y.task.who.T ≤ y.batch.listed.length ∧ y.batch.listed.length ≤ y.task.who.T + y.task.who.f)
  (len : y.batch.len = y.task.rows y.batch.listed.length + 16)
/-- The seeds that the lock erases. -/
def Secrets (x : member.Member) (y : Party.Member) : Prop := bytes x.seed.val = y.seed ∧ bytes x.spare_seed.val = y.spareSeed
/-- Nothing of the program has begun. -/
def Blank (x : member.Member) : Prop :=
  x.folds.val = 0 ∧ x.first.val = 0 ∧ x.ready.val = [] ∧ (x.task.kind = .Keygen → x.key.val = []) ∧ Armed x
def Deals (x : member.Member) (y : Party.Member) (header : Bytes) (own : List Fq) : Prop := ∃ d, x.dealing = some d ∧
  bytes d.header.val = header ∧ Holds d.own.val own ∧ own.length = y.batch.len ∧ seeds d.links = y.batch.listed.map (y.made O)

/-- The attempts that are left run the program `P` on the message `m`, or wait for one. -/
def Left (x : member.Member) (y : Party.Member) (m : Option Bytes) (P : Plan Fq) : Prop := ∃ s ∈ y.task.sharing, ∃ ms n,
  x.first.val ≤ x.ready.val.length ∧ x.ready.val.length ≤ 64 ∧ List.Forall₂ (Prepared x.task.form) (x.ready.val.drop x.first.val) ms ∧
  2 * ms.length ≤ n + m.toList.length ∧
  P = spend (suite x.task.form) H (.of (s.rho, E s.rho) s.t) s.t y.s1 (y.task.atOnce - 1) n m ms
/-- The program `K` follows the lock. -/
def Next (x : member.Member) (y : Party.Member) (K : Plan Fq) : Prop := match x.task.kind with
  | .Sign => Left x y none K
  | .Keygen => (x.key.val = [] ∧ K = .stop) ∨ ∃ k : Material Fq, Holds x.key.val (List.ofFn k.rho ++ List.ofFn k.s1 ++ List.ofFn k.s2) ∧
      K = .echo (byShows (fun a => .store a.1 a.2 k.s1) (keyFinish E k))
  | .Reshare => ∃ c ∈ y.task.target, ∃ τ n, (1280 * c.f ≤ n ∧ Armed x) ∧ Streams x.fresh n τ ∧
      K = .echo (.tell (c.all.flatMap (Party.gift c.f y.s1 τ)) .stop)
/-- What follows the circuits of the task. -/
def Ending (x : member.Member) (y : Party.Member) (w : work.Work) (K : Plan Fq) : Prop := match x.task.kind with
  | .Sign => ∃ s ∈ y.task.sharing, ∃ B ≤ 64, AfterSign x.task.form s.rho s.t y.s1 (y.task.atOnce - 1) B w K
  | .Keygen => AfterKeygen w K
  | .Reshare => False
/-- The opened ends decide between the lock and a complaint. -/
def Ends48 (x : member.Member) (y : Party.Member) (u : List Fq) (g : List Fq → Plan Fq) : Prop := x.task.kind ≠ .Reshare ∧
  Holds x.local.val u ∧ u.length = 48 ∧ ∃ K, Next x y K ∧
    ∀ (o : Slice U32) w, Holds o.val w → w.length = 48 → check.ends_meet o ⦃ b => g w = if b then .lock K else .stop ⦄
/-- A member between its test and its lock. -/
def Before (x : member.Member) (y : Party.Member) (r : Party.Run) : Prop := r.shown = 0 ∧ match x.stage with
  | .Products => LinksIs O x.links y r true ∧ Blank x ∧ ∃ τ n w v k, x.work = some w ∧ Streams x.fresh 2944 τ ∧
      r.plan = .sum v k ∧ v.length ≤ 2 ^ 23 ∧ Holds x.local.val v ∧
      ∀ (o : Slice U32) u, Holds o.val u → u.length = v.length → work.Work.take w x.task o ⦃ w' =>
        work.Work.impl.taken w' ⦃ a => work.rounds x.task.kind ⦃ b => work.Work.impl.live w' ⦃ c =>
          if a.val < b.val ∧ 0 < c.val then WorkAt x.task τ (Ending x y) n w' (k u) else WorkDone τ (Ending x y) w' (k u) ⦄ ⦄ ⦄ ⦄
  | .Folding => LinksIs O x.links y r true ∧ x.task.kind ≠ .Reshare ∧ ∃ K c i, x.check = some c ∧ Next x y K ∧
      FoldAt x.fresh.deref K i x.folds.val c r.plan ∧ ∀ v k, r.plan = .sum v k → Holds x.local.val v
  | .Last => LinksIs O x.links y r true ∧ x.task.kind ≠ .Reshare ∧ ∃ K c, x.check = some c ∧ Next x y K ∧
      LastAt x.fresh.deref K c r.plan ∧ ∀ v k, r.plan = .sum v k → Holds x.local.val v
  | .EchoedView => LinksIs O x.links y r false ∧ ((x.task.kind = .Reshare ∧ ∃ K, Next x y K ∧ r.plan = .echo (.lock K)) ∨
      ∃ u g, r.plan = .echo (.show u [] g) ∧ Ends48 x y u g)
  | .ShownEnds => LinksIs O x.links y r false ∧ ∃ u g, r.plan = .show u [] g ∧ Ends48 x y u g
  | .Complained => LinksIs O x.links y r false ∧ r.plan = .stop
  | _ => False
end Refine.Gyre
