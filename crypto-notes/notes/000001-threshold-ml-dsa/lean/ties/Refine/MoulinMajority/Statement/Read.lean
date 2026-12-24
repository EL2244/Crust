import Refine.MoulinMajority.Statement.Game
open MoulinMajority
/-! # Each stored share reads -/
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common
open Common (Sends)
/-- A forgery or a named key or share counts only against a stored share that reads as points of a key (World.Reads), so the bounds on these alone would hold of code
that stores other words. Within the caps, a call that does not return and a stored share that does not read have chance 0, and
the key under which a forgery is judged has the bytes that the code stores. -/
def AllRead : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G), k.Ok → Laid G → Sized k.K →
  (∀ (α : Type) (r : Rest) (A : Adversary G α) M, Reach G M → Sends Call.isOra A M →
    chance k r (fun X w _ => ∃ x ∈ w.shares, ¬ ∃ key v, World.Reads X x key v) A = 0) ∧
  ∀ (X : Tables) (x : Owned G) key v, World.Reads X x key v → (key.pk (X.ora (.a key.rho))).encode = Rust.bytes x.share.public.key.bytes.val
end Refine.Moulin
