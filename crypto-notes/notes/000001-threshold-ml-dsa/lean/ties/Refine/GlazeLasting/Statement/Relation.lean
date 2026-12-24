import Refine.GlazeLasting.Statement.Merged
import Rust.GlazeLastingRelation.Funs
/-! # The calls on a merged block compute their texts

The hash is cSHAKE256, and words have 64 bits. The laws ask for elements below P, under 2^32 fresh bytes and attempts below 2^64 - 1, and in the tossed form
for a root of 48 bytes with zeros after it, 12 rows of 93 coefficients, eleven rising positions below 2^13 and a proof of under 2^32 bytes. On such inputs
each call never panics, and runs without end just where a draw by rejection does not end. -/
noncomputable section
namespace Refine.GlazeLasting.Relation
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (F Runs Words64 cshake fp fourOf ip text)
open GlazeJoined (Fail Padded Words Digest)
open Argue Merged
open glaze_proof.field (Fp)

/-! ## Rust's values as those of the text -/

def input (s : relation.Statement) : Input := let n := s.numbers
  ⟨bytes s.context.val, bytes s.binding.val, s.attempt.val, ⟨n.m0.val, n.m1.val, n.b.val, n.constant.val, n.slack.val, n.n1.val⟩, ip s.c,
    ints s.rotation.val, (s.shifts.val[0]!.val, s.shifts.val[1]!.val), fourOf s.lambda, fp s.score, fourOf s.link⟩
def blockOf (b : relation.Block) : Block := ⟨bytes b.context.val, bytes b.seed.val, ints b.kappa.val⟩
def leafOf (x : relation.Pre) : Leaf := ⟨ints x.a.val, (x.j.val[0]!.val, x.j.val[1]!.val), fp x.e, fourOf x.mu⟩
/-- The words of the field are below P, as in all values of the type Fp. -/
def InputOk (s : relation.Statement) : Prop := Words (s.score :: s.lambda.val ++ s.link.val)
def LeafOk (x : relation.Pre) : Prop := Words (x.e :: x.mu.val)
def failOf : relation.Fail → Fail | .Witness => .witness | .Tries => .tries | .Form => .form
/-- Both refuse alike, or both give values in the relation R. -/
def Made {α β : Type} (R : α → β → Prop) : core.result.Result α relation.Fail → Except Fail β → Prop
  | .Ok x, .ok y => R x y | .Err e, .error e' => failOf e = e' | _, _ => False
/-- A digest of 48 bytes in an array of 64, twelve rows of coefficients, and rising positions in the tree. -/
def Short (d : Digest) (x : Bytes) : Prop := Padded d x ∧ x.length = 48
def Coefficients (v : List (alloc.vec.Vec Fp)) (γ : List (List F)) : Prop := HoldRows v γ ∧ Shaped γ 12 93
def Rising (P : List ℕ) : Prop := P.length = 11 ∧ P.Pairwise (· < ·) ∧ ∀ p ∈ P, p < 2 ^ 13
def Opens (r : relation.Opened) (y : Bytes × Bytes) : Prop := Short r.block y.1 ∧ Short r.leaf y.2
def PartIs (x : relation.tossed.Fixed) (y : Part) : Prop := HeldIs x.committed tossed y.held ∧ bytes x.context.val = y.context ∧
  text x.first.val = y.first ∧ y.first.length = 8772 ∧ Short x.string y.string

/-! ## The laws -/

/-- The calls that run the argument. A part is what a first part keeps until it opens. -/
structure Fns where
  Part : Type
  PartIs : relation.tossed.Fixed → Part → Prop
  string : Part → Bytes
  verify : Input → Bytes → Option (Option (Bytes × Bytes))
  commit : Block → Option (Bytes × Bytes)
  prove : Block → Input → Bytes → Leaf → ℤ → Bytes → Option (Except Fail Bytes)
  verifyTossed : Input → Bytes → List (List F) → List ℕ → Bytes → Option (Option ((Bytes × Bytes) × Bytes))
  root : Block → Option (Bytes × Bytes)
  digest : Block → Bytes → List (List F) → Option Bytes
  fix : Block → Input → Bytes → List (List F) → Leaf → ℤ → Bytes → Option (Except Fail Part)
  opened : Part → List ℕ → Bytes
def spec : Fns := ⟨Part, PartIs, (·.string), verify cshake, commitBlock cshake, prove cshake, verifyTossed cshake, rootBlock cshake,
  digestUnder cshake, fix cshake, (·.opened cshake)⟩

/-- The calls that run no argument: the range of kappa, leaves on both layouts, coefficients and positions. -/
class Leaves : Prop where
  inRange : ∀ k, relation.in_range k ⦃ r => r = true ↔ InRange (ints k.val) ⦄
  leaves : ∀ (t : Bool) b (first : U64) (x : Slice relation.Pre), first.val + x.length < 2 ^ 64 → (∀ y ∈ x.val, LeafOk y) →
    Runs (relation.leaves (if t then relation.TOSSED else relation.PLAIN) b first x)
      (if t then leaves cshake tossed (blockOf b) first.val (x.val.map leafOf) else leaves cshake plain (blockOf b) first.val (x.val.map leafOf))
      fun r y => List.Forall₂ Short r.val y ∧ y.length = x.length
  coefficients : ∀ e (c : Slice U8), c.length < 2 ^ 32 →
    Runs (relation.tossed.coefficients e c) (coefficients cshake (bytes e.val) (bytes c.val)) fun r y => Coefficients r.val y
  positions : ∀ sid b view (x : Slice U8) j, x.length < 2 ^ 32 → relation.tossed.positions sid b view x j ⦃ r =>
    r.map (nats ·.val) = positions cshake (bytes sid.val) b.val (bytes view.val) (bytes x.val) j.val ∧ ∀ P ∈ r, Rising (nats P.val) ⦄
/-- The plain verifier, on all bytes. -/
class Verifies (O : outParam Fns) : Prop where
  verify : ∀ s, InputOk s → ∀ π : Slice U8, Runs (relation.verify s π) (O.verify (input s) (bytes π.val)) (Option.Rel Opens)
/-- The plain prover, on each cap, leaf and radius. -/
class Proves (O : outParam Fns) : Prop where
  commit : ∀ b, Runs (relation.commit b) (O.commit (blockOf b)) fun r y => Short r.1 y.1 ∧ text r.2 = y.2
  prove : ∀ s b x, InputOk s → LeafOk x → ∀ (cap fresh : Slice U8) (r : I64), fresh.length < 2 ^ 32 →
    Runs (relation.prove s b cap x r fresh) (O.prove (blockOf b) (input s) (bytes cap.val) (leafOf x) r.val (bytes fresh.val))
      (Made fun v y => text v = y ∧ y.length ≤ 33147)
/-- The tossed verifier, on all bytes under 2^32. -/
class Checks (O : outParam Fns) : Prop where
  verifyTossed : ∀ s root x (g : Slice _) γ (P : Std.Array Usize 11#usize) (π : Slice U8), InputOk s → Short root x → Coefficients g.val γ → Rising (nats P.val) →
    π.length < 2 ^ 32 → Runs (relation.tossed.verify s root g P π) (O.verifyTossed (input s) x γ (nats P.val) (bytes π.val))
      (Option.Rel fun r y => Opens r.1 y.1 ∧ Short r.2 y.2)
/-- The tossed prover. -/
class Fixes (O : outParam Fns) : Prop where
  root : ∀ b, Runs (relation.tossed.root b) (O.root (blockOf b)) fun r y => Short r.1 y.1 ∧ text r.2 = y.2
  digest : ∀ b root x (g : Slice _) γ, Short root x → Coefficients g.val γ →
    Runs (relation.tossed.digest b root g) (O.digest (blockOf b) x γ) Short
  fix : ∀ s b x (g : Slice _) γ, InputOk s → LeafOk x → Coefficients g.val γ → ∀ (cap fresh : Slice U8) (r : I64), fresh.length < 2 ^ 32 →
    Runs (relation.tossed.fix s b cap g x r fresh) (O.fix (blockOf b) (input s) (bytes cap.val) γ (leafOf x) r.val (bytes fresh.val)) (Made O.PartIs)
  string : ∀ x y, O.PartIs x y → Short x.string (O.string y)
  opened : ∀ x y (P : Std.Array Usize 11#usize), O.PartIs x y → Rising (nats P.val) →
    x.open P ⦃ r => text r = O.opened y (nats P.val) ∧ r.length ≤ 21453 ⦄
class Laws (O : outParam Fns) : Prop extends Leaves, Verifies O, Proves O, Checks O, Fixes O

/-! ## The claims -/

def LeavesClaim : Prop := Words64 → Leaves
def VerifiesClaim : Prop := Words64 → Verifies spec
def ProvesClaim : Prop := Words64 → Proves spec
def ChecksClaim : Prop := Words64 → Checks spec
def FixesClaim : Prop := Words64 → Fixes spec
/-- **All calls on a merged block** compute the text. -/
def Claim : Prop := Words64 → Laws spec
/-- **No term of a law is lost.** place and entryAt undo one another on each layout, no pair is listed twice, and each term of the 1,844 laws lies at a
place of the rows or at a listed pair. -/
def Placed : Prop := ∀ x ∈ [(25, 84), (26, 81)], (∀ e < x.1 * x.2, place x.1 e < x.1 * x.2 ∧ entryAt x.1 (place x.1 e) = e) ∧ (pairs x.2).Nodup ∧
  ∀ s G m, (laws s G m).length = 1844 ∧ ∀ g ∈ laws s G m, (moved x.1 g).PlacedOn x.1 x.2 (pairs x.2)

end Refine.GlazeLasting.Relation
