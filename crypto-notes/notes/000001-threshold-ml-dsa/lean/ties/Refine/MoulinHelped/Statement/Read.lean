import Refine.MoulinHelped.Statement.Game
open MoulinHelped
/-! # Each stored share reads, and each batch serves one role -/
noncomputable section
namespace Refine.Helped
open Classical Shared.Games Moulin.Proof Common
open Common (Sends)
/-- A forgery or a named key or share counts only against a stored share that reads as points of a key (World.Reads), so the bounds on these alone would hold of code
that stores other words. Within the caps, a call that does not return and a stored share that does not read have chance 0, and
the key under which a forgery is judged has the bytes that the code stores. -/
def AllRead : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G), k.Ok → Laid G → Sized k.K →
  (∀ (α : Type) (r : Rest) (A : Adversary G α) M, Reach G M → Sends Call.isOra A M →
    chance k r (fun X w _ => ∃ x ∈ w.shares, ¬ ∃ key v, World.Reads X x key v) A = 0) ∧
  ∀ (X : Tables) (x : Owned G) key v, World.Reads X x key v → (key.pk (X.ora (.a key.rho))).encode = Rust.bytes x.share.public.key.bytes.val
/-- The game starts six rounds by the call of the party's role. Within the caps, the other call is refused at each ready batch with Task,
which the caller shows as silence, and leaves the batch as it is, but with chance 0. So a caller that mistakes its role starts nothing. -/
def OneRole : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G), k.Ok → Laid G → Sized k.K →
  ∀ (α : Type) (r : Rest) (A : Adversary G α) M, Reach G M → Sends Call.isOra A M →
    chance k r (fun X w _ => letI := X.ext; ∃ e ∈ w.sessions, ∃ (b : _) (y z : Aeneas.Std.Slice Aeneas.Std.U8), e.stands = .ready b ∧
      y.val.length < 2 ^ 60 ∧ z.val.length < 2 ^ 60 ∧ (if decide (e.party ∉ World.keepers e) then moulin_helped.deposit.Ready.sign_long
        else moulin_helped.deposit.Ready.help_long) b y z ≠ .ok (.Err .Task, b)) A = 0
end Refine.Helped
