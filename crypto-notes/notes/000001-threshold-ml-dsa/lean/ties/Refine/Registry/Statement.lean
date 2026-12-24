import Aggregate.Built.Statement.Keys
import Aggregate.Circuit.Statement.Fidelity.Instance
import Common.Laws
import Refine.Digest.Statement
import Rust.Registry.Funs
open Aggregate.Iop.Fields Rust aggregate_registry

/-! # The crate aggregate-registry computes the model's commitment to one shard of a key list

The default build of aggregate-verify calls commitment for the form on the module digest; builds with the feature vector and the
other forms do not. Refine.Aggregate (Registered, CarriedWhole) carries it to whole lists and to the game. That the
commitment binds is the model's inner game on Keccak-p[1600, 12], which has no reduction.

In f x ⦃ r => P r ⦄ the call f x returns some r, with no panic and no overflow, and P r holds. -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_registry Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity.End Rust
open Aggregate.Iop.KeyLists (Addr addr)
open Fips204 (real expandA ml65 pkDecode)
open Aggregate Aggregate.Built

/-- Words as elements of the field with 2^64 elements. -/
def words (l : List U64) : List K := l.map fun x => word x.val
def saltOf (salt : Array U64 7#usize) : Shown.sorts.Salt := fun j => word salt.val[j.val]!.val

/-- The hash is the one that the circuits evaluate, within the ranges of its fields, which the code does not test. Domain
0x29 has another framing. -/
def Hashes : Prop := ∀ (ws : Slice U64) (domain tag : U64) (salt : Array U64 7#usize),
  ws.length < 2 ^ 24 → domain.val < 2 ^ 24 → domain.val ≠ 0x29 → tag.val < 2 ^ 16 →
  hash.hash ws domain tag salt ⦃ d => words d.val = Built.hashed limbs (saltOf salt) tag.val domain.val (words ws.val) ⦄

/-- The stream that h gives at each address. -/
def table (h : Common.Bytes → Fin 64 → Fin 256) (α : Addr) : Digest.Stream := fun i => .ofNat _
  (∑ b ∈ Finset.range 6, (h (Refine.Digest.frame (List.ofFn α) ((6 * i + b) / 64)) (.ofNat _ (6 * i + b))).val * 256 ^ b)
/-- The key that stands at an index with no key. -/
def absent : Common.Bytes := real.h ("aggregate/absent-key".toList.map fun c => .ofNat _ c.toNat) 1952
/-- ExpandA ends within the bound of the code. -/
def Expands (pk : Common.Bytes) : Prop := (expandA ml65 real Refine.Digest.used (pkDecode ml65 pk).1).isSome
/-- The key has a matrix in the table, and ExpandA ends. -/
def Whole (T : Addr → Digest.Stream) (pk : Common.Bytes) : Prop := (Digest.matrixOf (T (addr pk))).isSome ∧ Expands pk

/-- S holds the keys and their matrices, and the absent key with the zero matrix after them. -/
structure Holds (T : Addr → Digest.Stream) (keys : List Common.Bytes) (S : Shard) : Prop where
  count : S.nKeys = keys.length
  key : ∀ i < keys.length, S.pk i = keys.getD i []
  absent : S.absent = absent
  matrix : ∀ i, S.M i = if i < keys.length then entry Mod.pinned (residues (matrices T (addr (keys.getD i [])))) else 0

/-- For each of the three sizes and any function h in the place of SHA-512, commitment gives the end of the model's
descriptor, or names the first key that is not whole. The caller answers for the rest of registration: the size of the
shard, distinct keys and addresses, and the cleared bits of the salt. -/
def Commits : Prop := ∀ (h : Common.Bytes → Fin 64 → Fin 256) [X : _root_.aggregate_registry.Ext],
  (∀ s, X.ext_sha512 s = .ok (arr 64#usize (h (_root_.Rust.bytes s.val)))) →
  ∀ x ∈ classes, ∀ (size cap : Usize) (salt : Array U64 7#usize) (keys : Slice (Array U8 1952#usize)) (S : Shard),
    size.val = x.pins.n → cap.val = x.pins.capLog → keys.length ≤ 2 ^ size.val →
    let l := keys.val.map (_root_.Rust.bytes ·.val)
    Holds (table h) l S → tree.commitment size cap salt keys ⦃ r => match r with
      | .Ok com => (∀ pk ∈ l, Whole (table h) pk) ∧ Expands absent ∧ x.c.descPre.map word ++ words com.val =
          descriptor limbs ⟨x, rowsOf expand S, saltOf salt⟩ l.length
      | .Err i => (∀ j < i.val, Whole (table h) (l.getD j [])) ∧
          if i.val < l.length then ¬ Whole (table h) (l.getD i.val []) else i.val = l.length ∧ ¬ Expands absent ⦄

/-- Other sizes are refused. -/
def Refuses : Prop := ∀ [_root_.aggregate_registry.Ext] (size cap : Usize) salt (keys : Slice (Array U8 1952#usize)),
  ¬ (((size.val = 8 ∧ cap.val = 4) ∨ (size.val = 10 ∧ cap.val = 5) ∨ (size.val = 12 ∧ cap.val = 5)) ∧ keys.length ≤ 2 ^ size.val) →
  tree.commitment size cap salt keys ⦃ r => r = .Err keys.len ⦄

def Claim : Prop := Hashes ∧ Commits ∧ Refuses

end Refine.Registry
