import Refine.GlazeJoined.Statement.Rows
/-! # The calls of the two proofs compute their texts

The hash is cSHAKE256, and words have 64 bits. Each call holds on all bytes of a proof and never panics. It runs without end just where a
draw by rejection does not end. -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined Classical
open Common (Bytes)
open Glaze (F Four Runs Words64 cshake fp Canon fourOf ip text)
open glaze_proof.field (Fp)

abbrev Digest := Std.Array U8 64#usize
abbrev Fours := Std.Array Fp 4#usize
abbrev Upsilon := Std.Array (Std.Array Fp 128#usize) 4#usize
/-- The 64 bytes of d are the string x and zeros after it. -/
def Padded (d : Digest) (x : Bytes) : Prop := bytes d.val = x ++ zeros (64 - x.length)
def rowsOf (u : Upsilon) : List (List F) := u.val.map (·.val.map fp)
def input (s : relation.Statement) : Input :=
  ⟨bytes s.context.val, bytes s.binding.val, s.attempt.val, numbersOf s.numbers, ip s.c, ints s.rotation.val,
    (s.shifts.val[0]!.val, s.shifts.val[1]!.val), s.lambda.val.map fourOf, rowsOf s.upsilon, fourOf s.tie, fp s.score, fourOf s.link⟩
def blockOf (b : relation.Block) : Block := ⟨bytes b.context.val, bytes b.seed.val, ints b.kappa.val, fourOf b.nu⟩
def leafOf (x : relation.Pre) : Leaf := ⟨ints x.a.val, (x.j.val[0]!.val, x.j.val[1]!.val), fourOf x.e, fourOf x.mu⟩
/-- The words of the field are below P, as in all values of the type Fp. -/
def Words (l : List Fp) : Prop := ∀ w ∈ l, Canon w
def RowWords (u : Upsilon) : Prop := Words (u.val.flatMap (·.val))
def InputOk (s : relation.Statement) (L : Layout) : Prop := LayoutIs s.numbers.layout L ∧ RowWords s.upsilon ∧
  Words (s.score :: s.lambda.val.flatMap (·.val) ++ s.tie.val ++ s.link.val)
def BlockOk (b : relation.Block) (L : Layout) : Prop := LayoutIs b.layout L ∧ Words b.nu.val
def LeafOk (x : relation.Pre) : Prop := Words (x.e.val ++ x.mu.val)
def failOf : relation.Fail → Fail | .Witness => .witness | .Tries => .tries | .Form => .form
def made : core.result.Result (alloc.vec.Vec U8) relation.Fail → Except Fail Bytes | .Ok v => .ok (text v) | .Err e => .error (failOf e)

/-- **relation::verify** gives the digests or the refusal of the text. -/
def Verifies : Prop := Words64 → ∀ L s, InputOk s L → ∀ π : Slice U8,
  Runs (relation.verify s π) (verify cshake L (input s) (bytes π.val)) (Option.Rel fun r y => Padded r.block y.1 ∧ Padded r.leaf y.2)
/-- **relation::commit and leaves** give the digest and cap of the block, and the digests of its leaves. -/
def Commits : Prop := Words64 → ∀ L b, BlockOk b L →
  Runs (relation.commit b) (commitBlock cshake L (blockOf b)) (fun r y => Padded r.1 y.1 ∧ text r.2 = y.2) ∧
  ∀ (first : U64) (x : Slice relation.Pre), first.val + x.length < 2 ^ 64 → (∀ y ∈ x.val, LeafOk y) →
    Runs (relation.leaves b first x) (leaves cshake L (blockOf b) first.val (x.val.map leafOf)) fun r y => List.Forall₂ Padded r.val y
/-- **relation::prove** gives the proof or the refusal of the text, on each cap, leaf and radius. It refuses a block in another layout. -/
def Proves : Prop := Words64 → ∀ L L' s b x, InputOk s L → BlockOk b L' → LeafOk x → ∀ (cap fresh : Slice U8) (r : I64), fresh.length < 2 ^ 32 →
  Runs (relation.prove s b cap x r fresh) 
    (if L = L' then prove cshake L (blockOf b) (input s) (bytes cap.val) (leafOf x) r.val (bytes fresh.val) else some (.error .form))
    fun r y => made r = y
/-- **The calls on a key block.** verify refuses a digest with further bytes. -/
def KeyBlocks : Prop := Words64 → ∀ L (U : Upsilon), RowWords U →
  (∀ b, BlockOk b L → Runs (keyblock.commit b) (commitKey cshake L (blockOf b)) Padded ∧
    keyblock.tie b.kappa b.nu U ⦃ t => Words t.val ∧ fourOf t = tie (blockOf b).kappa (blockOf b).nu (rowsOf U) ⦄ ∧
    ∀ binding, Runs (keyblock.prove b binding U) (proveKey cshake L (blockOf b) (bytes binding.val) (rowsOf U)) fun r y => made r = y) ∧
  ∀ l ctx d binding (t : Fours) (π : Slice U8), LayoutIs l L → Words t.val →
    ((∀ x, x.length = L.key.hash → ¬ Padded d x) → keyblock.verify l ctx d binding U t π = .ok false) ∧ ∀ x, Padded d x → x.length = L.key.hash → Runs (keyblock.verify l ctx d binding U t π) (verifyKey cshake L (bytes ctx.val) x (bytes binding.val) (rowsOf U) (fourOf t) (bytes π.val)) (· = ·)
/-- **No term of a law is lost.** Each term lies at a place of the rows or at a listed pair, and no pair is listed twice. -/
def Placed : Prop := ∀ L, L = narrow ∨ L = wide → L.pairs.Nodup ∧ keyPairs.Nodup ∧
  (∀ s G m, (laws L s G m).length = 364 + L.rows ∧ ∀ g ∈ laws L s G m, g.Placed 49 L.pairs) ∧
  ∀ U t, (keyLaws U t).length = 1290 ∧ ∀ g ∈ keyLaws U t, g.Placed 76 keyPairs
/-- **What the proofs give has the lengths that the steps read.** -/
def Lengths : Prop := ∀ H L b, L = narrow ∨ L = wide →
  (∀ y ∈ commitBlock H L b, y.1.length = L.block.hash ∧ y.2.length = 512 * L.block.hash) ∧
  (∀ s cap x r fresh y, prove H L b s cap x r fresh = some (.ok y) → b.kappa.length = 128 → x.a.length = 257 → y.length ≤ L.mostProof) ∧
  ∀ binding U y, proveKey H L b binding U = some (.ok y) → y.length = L.keyProof

end Refine.GlazeJoined
