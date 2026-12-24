import Refine.GlazeLasting.Statement.Relation
import Refine.GlazeJoined.Statement.Steps
/-! # The strings that signers and the coordinator both form (section 9 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Strings
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (F Four Hash Runs Words64 Holds cshake stream digest drawF two four fp fourOf text fixedOf ranges)
open GlazeJoined (Words Digest cut levels climb leafNode blockNode verified fixing packF)
open GlazeLasting.Relation (Short leafOf LeafOk)

section
variable (H : Hash)
def tossCommit (sid : Bytes) (party : ℕ) (secret : Bytes) : Bytes := digest H "glaze-joined/toss-commit" [sid, two party, secret]
def tossSeed (key file after secrets : Bytes) : Bytes := digest H "glaze-joined/toss" [key, file, after, secrets]
/-- lambda' of attempt a of the pool. -/
def lambda (toss : Bytes) (a : ℕ) : Option Four := (drawF (stream H "glaze-lasting/link" [toss, le 4 a]) 4 0).map fun x => four x.1
def content (sid toss : Bytes) (b : ℕ) (set : List ℕ) (mu bound : Bytes) : Bytes :=
  digest H "glaze-lasting/content" [sid, toss, le 4 b, set.flatMap two, mu, bound]
def firstView (content last : Bytes) (k group : ℕ) (scores : List F) : Bytes :=
  digest H "glaze-lasting/first-view" [content, last, two k, two group, packF scores]
def secondView (first links strings sums : Bytes) : Bytes := digest H "glaze-lasting/second-view" [first, links, strings, sums]
def tossedLanes (sid : Bytes) (b : ℕ) (view secrets : Bytes) : Bytes := digest H "glaze-lasting/tossed-lanes" [sid, le 4 b, view, secrets]
def label (view : Bytes) : Bytes := digest H "glaze-lasting/label" [view]
end
/-- The 48 bytes of a digest that are read. -/
def front (d : Digest) : Bytes := (bytes d.val).take 48

/-- Each call gives its string, on inputs of under 2^32 bytes. -/
class Laws : Prop where
  fixed : ∀ (c : Slice U8) seed k, c.length < 2 ^ 32 →
    Runs (strings.fixed c seed k) (fixing cshake (bytes c.val) (bytes seed.val) k.val) fun r y => fixedOf r = y ∧ ranges.fixed y
  pre : ∀ (f : glaze.latent.Fixed) e mu, f.a.length = 257 → (∀ v ∈ f.a.val, |v.val| < 2 ^ 31) → f.j.val < 256 → f.j2.val < 256 → Words (e :: mu.val) →
    strings.pre f e mu ⦃ r => leafOf r = ⟨ints f.a.val, (f.j.val, f.j2.val), fp e, fourOf mu⟩ ∧ LeafOk r ⦄
  shorts : ∀ b : Slice U8, strings.shorts b ⦃ r => List.Forall₂ Short r.val (cut 48 (b.length / 48) (bytes b.val)) ⦄
  packed : ∀ x : Slice Digest, x.length < 2 ^ 32 → strings.packed x ⦃ r => text r = x.val.flatMap front ⦄
  depth : ∀ n : Usize, n.val ≤ 2 ^ 16 → strings.depth n ⦃ r => r.val = Glaze.depth n.val ⦄
  rootAndPath : ∀ (c : Slice U8) (x : Slice Digest) (i : Usize), c.length < 2 ^ 32 → i.val < x.length → x.length ≤ 2 ^ 16 →
    let tree := levels (leafNode cshake 48 (bytes c.val)) 48 (x.val.map front)
    strings.root_and_path c x i ⦃ r p => front r = Glaze.root tree ∧ p.val.map front = Glaze.path tree i.val ∧ p.length = Glaze.depth x.length ⦄
  climb : ∀ (c : Slice U8) leaf i (p : Slice Digest), c.length < 2 ^ 32 →
    strings.climb c leaf i p ⦃ r => front r = climb (leafNode cshake 48 (bytes c.val)) (front leaf) i.val (p.val.map front) ⦄
  node : ∀ (c : Slice U8) b r, c.length < 2 ^ 32 → strings.node c b r ⦃ d => Short d (blockNode cshake 48 (bytes c.val) (front b) (front r)) ⦄
  verified : ∀ place size t : Usize, place.val < size.val → size.val ≤ 2 ^ 16 → 1 ≤ t.val → t.val ≤ size.val →
    strings.verified place size t ⦃ r => nats r.val = verified place.val size.val t.val ⦄
  tossCommit : ∀ sid i (x : Slice U8), x.length < 2 ^ 32 → strings.toss_commit sid i x ⦃ r => bytes r.val = tossCommit cshake (bytes sid.val) i.val (bytes x.val) ⦄
  tossSeed : ∀ g (n : Slice U8) d (x : Slice U8), n.length < 2 ^ 32 → x.length < 2 ^ 32 →
    strings.toss_seed g n d x ⦃ r => bytes r.val = tossSeed cshake (bytes g.val) (bytes n.val) (bytes d.val) (bytes x.val) ⦄
  lambda : ∀ t a, Runs (strings.lambda t a) (lambda cshake (bytes t.val) a.val) fun r y => fourOf r = y ∧ Words r.val
  content : ∀ sid t b (set : Slice Usize) mu d, set.length < 2 ^ 30 → strings.content sid t b set mu d ⦃ r =>
    bytes r.val = content cshake (bytes sid.val) (bytes t.val) b.val (nats set.val) (bytes mu.val) (bytes d.val) ⦄
  firstView : ∀ c l k g (x : Slice _) v, Holds x.val v → x.length < 2 ^ 16 → strings.first_view c l k g x ⦃ r =>
    bytes r.val = firstView cshake (bytes c.val) (bytes l.val) k.val g.val v ⦄
  secondView : ∀ f (a b c : Slice U8), a.length < 2 ^ 32 → b.length < 2 ^ 32 → c.length < 2 ^ 32 → strings.second_view f a b c ⦃ r =>
    bytes r.val = secondView cshake (bytes f.val) (bytes a.val) (bytes b.val) (bytes c.val) ⦄
  tossedLanes : ∀ sid b v (x : Slice U8), x.length < 2 ^ 32 → strings.tossed_lanes sid b v x ⦃ r =>
    bytes r.val = tossedLanes cshake (bytes sid.val) b.val (bytes v.val) (bytes x.val) ⦄
  label : ∀ v, strings.label v ⦃ r => bytes r.val = label cshake (bytes v.val) ⦄
def Claim : Prop := Words64 → Laws

end Refine.GlazeLasting.Strings
