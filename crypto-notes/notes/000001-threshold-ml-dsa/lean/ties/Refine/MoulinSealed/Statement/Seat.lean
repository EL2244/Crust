import Refine.MoulinSealed.Statement.Chain
import Refine.MoulinSealed.Statement.Join
/-! # A batch that starts stands where the model's process starts -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority
variable {G : Setup} (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig)

/-- The share is that of party i, and it lists the pair key for each party at that party's index. -/
def Owns (share : committee.Share) (L : List (Party G)) : Prop :=
  i ∈ L ∧ share.index.val = G.point i ∧ (∀ j ∈ L, G.point j = G.point i → j = i) ∧
  ∀ j ∈ L, 1 ≤ G.point j ∧ piece 64 (G.point j - 1) (bytes (show Octets from share.pair_keys).val) = List.ofFn (keys j)
/-- The group of a batch lists the parties L, of which those in H hold outputs. -/
def Batched (g : group.Group) (L H : List (Party G)) : Prop := Lists R g L [] ∧ g.kind ≠ .Reshare ∧
  g.holders.val.map (fun x => L[x.val]?) = H.map some ∧ H.Pairwise (· < ·) ∧ (g.k.val = 0 → H = L)
/-- A sealed batch that starts on a share sends the model's nonce u and keeps the draw. Its channel is open and seated under the share's
pair keys, and the batch stands where the process stands that the model starts on a task t of these parties. -/
def Seats : Prop := letI := R.X.ext; ∀ (P : Type) (I : prepare.Program P) share (task : committee.Task) x s L H (key : Slice U8) z m (t : Task G),
  Batched R task.group L H → Owns i keys share L → SourceIs x hedge s → share.public.committee.key share.index = .ok key → bytes key.val = R.key i →
  R.purpose = [kindByte task.group.kind, 0] → L.toFinset = t.parties →
  sealed.party.Prepare.start_on I share task x = .ok (.Ok (z, m)) → let u := R.asks i keys hedge (.nonce s)
  bytes m.val = List.ofFn u ∧ bytes (show Octets from z.inner.draw).val = drawnBytes R i keys hedge s ∧ z.inner.early.task.sealed = true ∧
    z.inner.early.ch.fields.val ≠ [] ∧ Begins R i keys { t := t, source := s, nonce := u } z L H
end Refine.MoulinSealed
