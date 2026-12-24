import Refine.RimeWider.Proof.Load
/-! # The states of a party in a session -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

def IsOwner (x : party.Owner) (o : Owner) : Prop := bytes x.gid.val = o.gid ∧ x.i.val = o.i ∧ o.ρ ∈ rows
/-- One nonce for each attempt, within the range of the sampler. -/
def Nonces (ρ : Row) (v : List (alloc.vec.Vec SignedPoly)) (y : ℕ → Pair) : Prop :=
  v.length = ρ.K ∧ ∀ k < ρ.K, IsVec (v[k]!).val (y k) ∧ Small (reach ρ.nonce) (y k)
structure IsCommitted (x : party.Committed) (c : Committed) : Prop where
  owner : IsOwner x.owner c.owner
  token : bytes x.token.val = c.tk
  nonces : Nonces c.owner.ρ x.nonces.val c.y
  seed : bytes x.seed.val = c.sd
  digest : bytes x.digest.val = c.cm
structure IsRevealed (x : party.Revealed) (r : Revealed) : Prop where
  c : IsCommitted x.c r.c
  set : setOf x.set.val = r.S ∧ nats x.signers.val = members r.S ∧ r.c.owner.ρ.Quorum r.S ∧ r.c.owner.i ∈ r.S
  mu : bytes x.mu.val = r.mu
  session : bytes x.session.val = r.ssid
  digests : bytes x.digests.val = r.digests ∧ r.digests.length = 64 * r.c.owner.ρ.T
  sum : bytes x.sum.val = r.sum ∧ r.sum.length = 192 * r.c.owner.ρ.bits * r.c.owner.ρ.K
structure IsFlagged (x : party.Flagged) (f : Flagged) : Prop where
  owner : IsOwner x.owner f.owner
  label : bytes x.label.val = f.lb
  set : nats x.signers.val = members f.S ∧ f.owner.ρ.Quorum f.S
  nonces : Nonces f.owner.ρ x.nonces.val f.y
  share : x.share.val.length = 5 ∧ AllRed x.share.val 5 ∧ fqs 5 x.share.val = f.x
  picks : x.picks.val.length = f.owner.ρ.K ∧ ∀ k < f.owner.ρ.K, Option.Rel IsPick x.picks.val[k]! (f.pick k) ∧
    ∀ p ∈ f.pick k, ∀ j, |p.c j| ≤ 1
  bits : x.bits.val.length = f.owner.ρ.K ∧ ∀ k < f.owner.ρ.K, (x.bits.val[k]!).val = (f.bit k).toNat ∧ (f.bit k → (f.pick k).isSome)
end Refine.RimeWider
