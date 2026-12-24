import Gyre.Party.Statement.Member
/-! # A share under another link seed, and the identity of another party

The stored form of a share holds the link seed under which it was made. The crate's call refuses a share with another seed. It also refuses a
delivery under an identity whose public key the task does not list for the member. The games hand each process the share that lies under its seed and the
identity under which it joined, so there these tests always pass, and they are stated with `join` and `step`. -/
noncomputable section
namespace Gyre.Party
open Common Classical
/-- A join that first compares the seed in the share with the party's link seed. -/
def joinOwn (O : Oracles) (me : Identity) (task : Task) (i : ℕ) (link : Bytes) (share : Option Share) (fresh : Bytes) : Option (Member × Bytes) :=
  if ∀ h ∈ share, h.link = link then join O me task i link share fresh else none
/-- The task lists the public key of this identity at the member's number. -/
def Member.Lists (x : Member) (me : Identity) : Prop := x.task.who.keys.getD (x.me - 1) [] = me.vk
/-- A delivery that first compares the public key of the identity, if there is one, with the key that the task lists. A refusal changes nothing. -/
def Member.stepOwn (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (x : Member) (me : Option Identity) (b : Bytes) :
    Except Abort Bytes × Member :=
  if ∀ id ∈ me, x.Lists id then x.step O H E Ends me b else (.error .notApproved, x)
end Gyre.Party
