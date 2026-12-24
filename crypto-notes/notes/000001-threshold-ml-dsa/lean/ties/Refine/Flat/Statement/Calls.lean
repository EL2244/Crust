import Refine.Flat.Statement.Named
import Refine.Flat.Statement.Object
import Refine.Flat.Statement.Tables
import Aggregate.Flat.Statement.Digest
import Rust.FlatVerify.Funs

/-! # The calls of the build at 142 bits -/

noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Result Classical Common Finset Aggregate.Iop Aggregate.Reader Refine.Aggregate aggregate_flat_verify
open Aggregate.Flat (Addr addr Claim Table digestWords)
open Aggregate.Flat.Ring (Stream)
open Fips204 (real ml65 pkDecode)
open statement.held (Texts Messages)

/-- The frames of the outer proof on rounds and trees. -/
def rounds : Framing Refine.Aggregate.In where
  frame := Refine.Aggregate.frame
  width
    | (_, .keys _) => 0
    | c => Refine.Aggregate.width c
/-- The inputs of the model's hash, and their frames. -/
abbrev In : Type := Option (Fin 8 → Word) × Compile.Cell (Aggregate.Outer.Named Srt (Fin 8 → Word))
@[inherit_doc In]
def cells : Framing In := rounds.named (·.1)
/-- The crate holds the two tables, and its SHA-512 frames the hash G and the streams T. -/
def Under (X : Ext) (G : In → Val) (T : Addr → Stream) : Prop :=
  bytes X.terms.val = Tables.terms ∧ bytes X.constants.val = Tables.constants ∧ cells.withStreams.Frames X.sha512 (both G T)

/-- Each function frames some hash and streams. -/
def Framed : Prop := ∀ h, ∃ (G : In → Val) (T : Addr → Stream), cells.withStreams.Frames h (both G T)

/-! ## Held keys -/

/-- The key gives the hash of pk, the transforms of its matrix and of 2^13 t1, and the pair at its address. -/
def IsKey (T : Addr → Stream) (pk : Bytes) (key : keys.Key) : Prop :=
  bytes key.tr.val = real.h pk 64 ∧
  (∀ (k m i : Usize) (hk : k.val < 6) (hi : i.val < 256), m.val < 6 → key.value k m i ⦃ x => x.val =
    (if hm : m.val < 5 then Aggregate.Built.expand (pkDecode ml65 pk).1 ⟨k, hk⟩ ⟨m, hm⟩ ⟨i, hi⟩ else Aggregate.Flat.transform
      (fun u => if h : u < 256 then 2 ^ 13 * (pkDecode ml65 pk).2[k.val][u] else 0) i).val ⦄) ∧
  key.has_short_matrix = ok (Aggregate.Flat.Ring.read (T (addr pk))).isNone ∧
  ∀ M ∈ Aggregate.Flat.Ring.read (T (addr pk)), ∀ (h t : Usize) (hh : h.val < 2) (ht : t.val < 4096),
    key.matrix_value h t ⦃ x => x.val = (M (Aggregate.Flat.half ⟨h, hh⟩) 0 ⟨t, ht⟩).val ⦄
/-- The name of a list of keys, from the hashes of the keys. -/
def nameOf (G : In → Val) (pks : List Bytes) : Fin 8 → Word :=
  cv (G (none, .keys (none, cut (pks.flatMap fun pk => wordsOf (real.h pk 64)))))
/-- The value holds these keys, with their digest under their name. -/
def IsHeld (G : In → Val) (T : Addr → Stream) (pks : List Bytes) (held : keys.Held) : Prop :=
  Holdable pks ∧ List.Forall₂ (IsKey T) pks held.keys.val ∧
    fn held.digest = cv (G (none, .keys (some (nameOf G pks), cut (pks.flatMap wordsOf))))
/-- hold refuses the lists that cannot be held, and holds all others. -/
def Holds : Prop := ∀ [X : Ext] G T, Under X G T → ∀ (R : Type) (runner : run.Runner R) r (list : Slice (Array U8 1952#usize)),
  keys.Held.hold runner list r ⦃ out => match out with
    | .Ok held => IsHeld G T (list.val.map fun k => bytes k.val) held
    | .Err e => e = .Unsupported ∧ ¬ Holdable (list.val.map fun k => bytes k.val) ⦄
/-- hold_bytes first names the least index with another length. -/
def HoldsBytes : Prop := ∀ [X : Ext] G T, Under X G T → ∀ (R K : Type) (runner : run.Runner R) r
  (view : core.convert.AsRef K (Slice U8)) (f : K → Slice U8), (∀ k, view.as_ref k = ok (f k)) → ∀ list : Slice K,
  let pks := list.val.map fun k => bytes (f k).val
  keys.Held.hold_bytes view runner list r ⦃ out => match out with
    | .Ok held => IsHeld G T pks held
    | .Err e => ¬ Holdable pks ∧ match pks.findIdx? (·.length ≠ 1952) with
      | some i => ∃ j : Usize, j.val = i ∧ e = .KeyLength j
      | none => e = .Unsupported ⦄
/-- keys and digest give the two parts of the value. -/
def Kept : Prop := ∀ held : keys.Held,
  keys.Held.impl.keys held ⦃ s => s.val = held.keys.val ⦄ ∧ keys.Held.impl.digest held = ok held.digest

/-! ## Messages -/

/-- The value m gives the string text i at each index i of s below count, which is the count of strings if they come by index. -/
def Reads {M : Type} (tx : Texts M) (m : M) (s : Finset ℕ) (count : Option ℕ) (text : ℕ → Bytes) : Prop :=
  tx.count m ⦃ c => c.map (·.val) = count ⦄ ∧
    ∀ i : Usize, i.val ∈ s → (∀ c ∈ count, i.val < c) → tx.of m i ⦃ s => bytes s.val = text i ⦄
/-- The crate's own messages. -/
abbrev own : Texts Messages := statement.held.Messages.Insts.Aggregate_flat_verifyStatementHeldTexts
@[inherit_doc own]
def countOf : Messages → Option ℕ
  | .One _ => none
  | .ByIndex all => some all.length
@[inherit_doc own]
def textOf : Messages → ℕ → Bytes
  | .One m, _ => bytes m.val
  | .ByIndex all, i => (all.val.map fun m => bytes m.val).getD i []
@[inherit_doc own]
def Listed : Prop := ∀ m s, Reads own m s (countOf m) (textOf m)
/-- formatted gives the string M' of the standard's pure form, for texts of 2^30 bytes at most. -/
def Formats : Prop := ∀ ctx text : Slice U8, (ctx.length ≤ 255 → text.length ≤ 2 ^ 30) →
  statement.formatted ctx text ⦃ r => r.map (fun v => bytes v.val) =
    if ctx.length ≤ 255 then some (0 :: .ofNat _ ctx.length :: (bytes ctx.val ++ bytes text.val)) else none ⦄

/-! ## The check -/

/-- What a kind chooses. -/
def digested : pins.level1.Kind → Bool | .WithDigest | .WithDigestSmall => true | _ => false
@[inherit_doc digested]
def small : pins.level1.Kind → Bool | .WithDigestSmall | .NoDigestSmall => true | _ => false
variable (pks : List Bytes) (text : ℕ → Bytes) (o : Bytes) (sm : Bool)
/-- The statement and the proof with no digest. -/
def plainOf : Claim × List Word := (⟨pks, signersOf pks.length o, text, sm⟩, bodyOf pks.length o)
/-- The statement and the proof with a digest, whose words come first. -/
def shownOf : Aggregate.Flat.Shown × List Word :=
  let x := plainOf pks text o sm
  let d := digestWords (Aggregate.Flat.Shown.rounded ⟨x.1, []⟩)
  (⟨x.1, x.2.take d⟩, x.2.drop d)
/-- The model's check accepts, under the hash G and the pairs of the streams T. -/
def Passed (G : In → Val) (T : Addr → Stream) (kind : pins.level1.Kind) : Prop :=
  if digested kind then let y := shownOf pks text o (small kind)
    Accepts G (Aggregate.Flat.digestSystem.verify (Aggregate.Streams.matrices Aggregate.Flat.Ring.source T, y.1) y.2)
  else let y := plainOf pks text o (small kind); Accepts G (Aggregate.Flat.system.verify y.1 y.2)
/-- The result is of the kind v, and an acceptance returns the set indices, rising. -/
def Says (v : Verdict) (s : Finset ℕ) : core.result.Result (alloc.vec.Vec Usize) Refused → Prop
  | .Ok indices => v = .accepted ∧ indices.val.map (·.val) = s.sort (· ≤ ·)
  | .Err .Length => v = .length
  | .Err .Unsupported => v = .unsupported
  | .Err .Address => v = .address
  | .Err (.Proof _) => v = .proof
  | .Err _ => False
/-- On all bytes, verify returns the verdict, whose last test is the model's check. -/
def Verifies : Prop := ∀ [X : Ext] G T, Under X G T → ∀ pks kept, IsHeld G T pks kept →
  ∀ (M R : Type) (tx : Texts M) (runner : run.Runner R) r m count text kind (object : Slice U8),
  let o := bytes object.val
  Reads tx m (signersOf pks.length o) count text →
  held.level1.verify tx runner kind kept m object r ⦃ out => Says (verdict pks.length o count
    (digested kind → Placed T pks (signersOf pks.length o)) (Passed pks text o G T kind)) (signersOf pks.length o) out ⦄

end Refine.Flat
