import Refine.SeedEngine.Statement.Replies
import Rust.SeedEngineRelay.Funs
/-! # The code of the coordinator computes these replies -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The state of the code holds this state. -/
structure Coordinates (P : Plan) (c : relay.Relay) (x : Coordinator) : Prop where
  plan : c.plan = P
  targets : nats c.targets.val = allTargets P
  g : bytes c.g.val = x.g
  next : c.next.val = x.next.getD Usize.max ∧ ∀ r ∈ x.next, r ≤ rounds P + 2
  publics : Shows P c.publics.val x.publics
  tags : c.bare = false

/-- open gives the replies to the packed places on bits and residues, from the messages of all holders (or of none, if the round has no
bundle), and open_rings appends those modulo 2^n. After a refusal the caller drops what it appended. open_rings needs one output
for each place and the length of the first bundles, also in a round with no bundle modulo 2^n. -/
def Opens : Prop := Words64 → ∀ P, Regular P → ∀ (r : Usize) (m : Slice (alloc.vec.Vec U8)), 1 ≤ r.val → r.val ≤ rounds P →
  (∀ (a : Usize) (out : Slice (alloc.vec.Vec U8)), a.val = bundledFirst P r.val → out.val.length = (places P r.val).length →
    (∀ b ∈ out.val, b.val.length < 2 ^ 58) → (ringBundles P r.val ≠ [] → m.val.length = P.terms.n.val ∧ ∀ b ∈ m.val, bundled P r.val ≤ b.val.length) →
    bundle.open_rings P r m a out ⦃ e out' => if ringBundles P r.val = [] ∨ ∀ b ∈ owned m.val, RingsFit P r.val b then
      e = .Ok () ∧ owned out'.val = (owned out.val).mapIdx fun i b =>
        let s := step P (places P r.val)[i]!
        b ++ if s.packed.isSome ∧ ∃ n, s.ring = .Z n then encode (deg P) s.ring (unpacked P r.val (owned m.val) i) else []
      else e = .Err .Malformed ⦄) ∧
  (m.val.length = (if 0 < bundled P r.val then P.terms.n.val else 0) → (∀ b ∈ m.val, bundled P r.val ≤ b.val.length) →
    bundle.open P r m ⦃ e => Matches (fun a b => owned a.val = b) e (orElse .Malformed
      (if ∀ b ∈ owned m.val, (residuePoints P r.val b).isSome ∧ (shortPoints P r.val b).isSome then some ((List.range (places P r.val).length).map fun i =>
        let s := step P (places P r.val)[i]!
        if s.packed.isSome ∧ LaneRing s.ring then encode (deg P) s.ring (unpacked P r.val (owned m.val) i) else []) else none)) ⦄)

/-- new starts before Join, and round returns on all messages. By Guarding.RefusesFirm it refuses firm plans. -/
def Relays : Prop := Words64 → ∀ P, Plain P →
  (∀ rid, relay.Relay.new P rid ⦃ c => Coordinates P c ⟨bytes rid.val, some 0, fun _ => .none⟩ ⦄) ∧
  ∀ c x, Coordinates P c x →
    (∀ m : Slice (alloc.vec.Vec U8), relay.Relay.round c m ⦃ e c' =>
      Matches (fun a b => owned a.val = b) e (coordinate P x (owned m.val)).1 ∧ Coordinates P c' (coordinate P x (owned m.val)).2 ⦄) ∧
    relay.Relay.ended c ⦃ b => (b = true ↔ x.next = some (rounds P + 2)) ⦄ ∧
    relay.Relay.impl.plan c ⦃ p => p = P ⦄ ∧ relay.Relay.digest c ⦃ d => bytes d.val = x.g ⦄ ∧
    ∀ p : Public, p.val < P.publics.val.length →
      relay.Relay.public_residues c p ⦃ AsResidues (x.publics p.val) ⦄ ∧
      relay.Relay.public_bits c p ⦃ l => if (shown P p.val).ring = .Bit ∧ (x.publics p.val).There then
        Planes (deg P) 1 (shown P p.val).count.val l.val (x.publics p.val).ks else l.val = [] ⦄ ∧
      relay.Relay.public_wide c p ⦃ AsWide (deg P) 1 (shown P p.val).count.val (x.publics p.val) (shown P p.val).ring ⦄

end Refine.SeedEngine.Batch
