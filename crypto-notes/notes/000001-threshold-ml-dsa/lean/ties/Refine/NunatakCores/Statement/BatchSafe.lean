import Refine.NunatakCores.Statement.Batch
import Refine.NunatakCores.Statement.Party
import Refine.NunatakCores.Statement.Coordinator
/-! # No reply makes a batch halt

The states that a preparer and the coordinator reach in a batch, on any replies and messages. -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch
open Common (Bytes)
variable [X : nunatak_cores.Ext]

/-- The states of a preparer after Join and after each step that it does not refuse. -/
inductive Reaches (aes : Cipher) (sh : key.Share) : State → Prop
  | start k salt request o held (fresh : Array U8 48#usize) l y out : Either k → request.body.val.length < 2 ^ 32 → attempts o ≤ 64 →
      (∀ x ∈ held, Red x.points.val ∧ ∀ a ∈ x.g.val, a.val < 8) → layout.Layout.new sh.group.profile k.terms request.preparers o = .ok l →
      start sh k salt request o held (bytes fresh.val) l = .ok (y, out) → Reaches aes sh y
  | step y k (reply : Slice U8) out y' : Reaches aes sh y → Either k →
      step sh sh.group.profile (matrix sh.group) y aes k (bytes reply.val) = .ok (.ok (out, y')) → Reaches aes sh y'
/-- The states of the coordinator. -/
inductive Sees (group : key.Group) : Watching → Prop
  | start terms request o names g l w : attempts o ≤ 64 → layout.Layout.new group.profile terms request.preparers o = .ok l →
      watch request o names g l = .ok w → Sees group w
  | round w m : Sees group w → Sees group (w.round m).2

/-- **No panic.** In a state that is reached, step, finish and seen find all that they read, and give in turn. So by Steps and OnWatch
they return on all bytes, if the streams hold enough good strings. -/
def Safe : Prop := Words64 → ∀ aes, Aes X.toExt aes → Aligns X.toExt →
  (∀ sh y (reply : Slice U8), FitShare sh → Reaches aes sh y → finish sh.group.profile y (bytes reply.val) ≠ .error .missing ∧
    ∀ k, Either k → step sh sh.group.profile (matrix sh.group) y aes k (bytes reply.val) ≠ .error .missing) ∧
  ∀ group w, FitGroup group → Sees group w → ∃ e, w.seen group.profile (matrix group) = .ok e

/-- **What a pass leaves** has the form that memory keeps. -/
def Leaves : Prop := Words64 →
  (∀ sh b y reply made e, FitShare sh → Prepares sh b y → finish sh.group.profile y reply = .ok (.ok e) → IsMade (deg sh.group.profile) made e →
    FitMade sh.group.profile sh.me.val y.order made) ∧
  ∀ group w y s e, FitGroup group → Watches group.profile w y → y.seen group.profile (matrix group) = .ok (some e) → IsSeen s e → FitSeen y.order s

/-- **In the sealed form Join reads no fresh bytes,** in the code on all states, and in the machine. -/
def Unseeded : Prop := (∀ (P : party.Party) fresh fresh' b, P.share.group.profile.sealed → party.Party.join P fresh b = party.Party.join P fresh' b) ∧
  ∀ sh k salt request o held fresh fresh' l, sh.group.profile.sealed →
  start sh k salt request o held fresh l = start sh k salt request o held fresh' l

end Refine.NunatakCores.Prep
