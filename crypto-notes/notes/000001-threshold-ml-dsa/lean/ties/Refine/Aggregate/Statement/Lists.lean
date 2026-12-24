import Aggregate.Built.Statement
import Refine.Aggregate.Statement.Calls
import Refine.Registry.Statement
open Aggregate.Iop.Fidelity Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Fidelity Refine.Registry aggregate_verify aggregate_verify.api.two_layer aggregate_verify.key_list aggregate_verify.register

/-! # Registration of a key list, and the test of one signature -/

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate
open Aggregate.Iop.KeyLists (Lst Salt wd tr)
open Aggregate.Iop.Fidelity (limbs)
open _root_.Aggregate
open aggregate_verify.key_list (ListError)
open Refine.Registry (table Whole)

abbrev WeightedKeys : Type := Slice (api.public_key.PublicKey × core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner)
/-- The keys with their weights. -/
def keysOf (l : WeightedKeys) : Lst := l.val.map fun x => (bytes x.1.val, x.2.val.val)
/-- SHA-512 on the model's bytes. -/
def onBytes (h : Sha) (x : Common.Bytes) (i : Fin 64) : Fin 256 := byte (h (slice x)).val[i.val]!
/-- The bytes that give the salt, from the string of the keys' hashes. -/
def saltFrame (s : Common.Bytes) : Common.Bytes := begun "aggregate/salt" 0 ++ le 4 (s.length / 8) ++ [0, 0, 0x7d, 0] ++ s
/-- The salt: the caller's bytes, or the hash of the keys' hashes. -/
def saltOf (h : Sha) (l : Lst) : key_list.Salt → KeyLists.Salt
  | .Drawn σ => fun i => byte σ.val[i.val]!
  | .Hashed => fun i => onBytes h (saltFrame (l.flatMap (tr ·.1))) (i.castLE (by norm_num))

/-- F commits to lists as the inner proofs read them. -/
structure Commits (F : Mod.Scheme.Fixed Nw) : Prop where
  expand : F.eA = Built.expand
  absent : F.absent = Registry.absent
  root : ∀ keys ms σ (i : Fin 7), F.root keys ms σ i = let c := End.regCall limbs F keys ms σ
    KeyLists.wd (Ran.num ((Built.indexDig limbs c c.depth 0).getD i 0))

/-- The roster holds the keys of l, under the model's commitment with the salt σ. -/
def KeyListIs (F : Mod.Scheme.Fixed Nw) (h : Sha) (G : In → Val) (l : Lst) (σ : KeyLists.Salt) (r : KeyList) : Prop :=
  HeaderIs (G ⟨none, ·⟩) r.val.header (Mod.Scheme.build F l (Built.mats (Registry.table (onBytes h)) l) σ) ∧
    r.val.keys.val.map (bytes ·.val) = Built.keys l ∧
    let c := End.regCall limbs F (Built.keys l) (Built.mats (Registry.table (onBytes h)) l) σ
    r.val.index.val.map (·.val.map (Registry.words ·.val)) = (List.range (c.depth + 1)).map fun k =>
      (List.range (2 ^ (c.depth - k))).map (Built.indexDig limbs c k)
/-- The list passes the tests on length, weights and addresses, and each key has its matrix and its A. -/
def Takes (h : Sha) (l : Lst) : Prop :=
  ¬ Mod.Scheme.Refuses l ∧ ∀ pk ∈ Built.keys l, Whole (Registry.table (onBytes h)) pk

/-- The first n values of f differ. -/
def Distinct {α : Type} (f : ℕ → α) (n : ℕ) : Prop := ∀ a b, a < b → b < n → f a ≠ f b
/-- Below n, j is the least place whose value repeats an earlier one, and i is that earlier place. -/
def Repeats {α : Type} (f : ℕ → α) (n i j : ℕ) : Prop := i < j ∧ j < n ∧ f i = f j ∧ Distinct f j

/-- The refusal of register. Each kind says that the earlier steps passed, so a list meets at most one refusal
(Witness.oneRefusal). Short also names a key whose ExpandA reads more than 336 candidates for one entry, which has a chance near
2^-542 (computed). Rust's types exclude a weight of zero and keys of other lengths, so these have no kind here. -/
def Refusal (h : Sha) (l : Lst) : ListError → Prop
  | .Empty => l = []
  | .TooMany => 16128 < l.length
  | .Duplicate i j => l.length ≤ 16128 ∧ Repeats (fun k => tr (Built.key l k)) l.length i.val j.val
  | .Weights => l.length ≤ 16128 ∧ Distinct (fun k => tr (Built.key l k)) l.length ∧ 2 ^ 64 ≤ (l.map Prod.snd).sum
  | .SameAddress i j => l.length ≤ 16128 ∧ Distinct (fun k => tr (Built.key l k)) l.length ∧
      (l.map Prod.snd).sum < 2 ^ 64 ∧ Repeats (fun k => addr (Built.key l k)) l.length i.val j.val
  | .Short i => ¬ Mod.Scheme.Refuses l ∧ i.val < l.length ∧ (∀ j < i.val, Whole (Registry.table (onBytes h)) (Built.key l j)) ∧
      ¬ Whole (Registry.table (onBytes h)) (Built.key l i.val)
  | .OtherHeader | .SaltKind => False

/-- register gives the model's commitment. The portable form does not call the runner. -/
def Registered : Prop := ∀ [X : aggregate_verify.Ext] F G, Commits F → Frames X.sha512 G → ∀ (R : Type) (inst : fast.Runner R) l salt runner,
  register inst l salt runner ⦃ r =>
    Exactly r (Takes X.sha512 (keysOf l)) (KeyListIs F X.sha512 G (keysOf l) (saltOf X.sha512 (keysOf l) salt)) ∧
    ∀ e, r = .Err e → Refusal X.sha512 (keysOf l) e ⦄

/-- rebuild accepts just the lists that give the commitment com under the salt that com shows. It does not test how the salt
was made. The claim fixes the header and the keys of the result, and not its tree of shards. -/
def Rebuilt : Prop := ∀ [X : aggregate_verify.Ext] F G, Commits F → Frames X.sha512 G → ∀ (R : Type) (inst : fast.Runner R) l c com runner,
  HeaderIs (G ⟨none, ·⟩) c com → rebuild inst l c runner ⦃ r =>
    Exactly r (Takes X.sha512 (keysOf l) ∧ ∃ σ, com = Mod.Scheme.build F (keysOf l) (Built.mats (Registry.table (onBytes X.sha512)) (keysOf l)) σ)
      fun y => y.val.header = c ∧ y.val.keys.val.map (bytes ·.val) = Built.keys (keysOf l) ⦄

/-- check_signature accepts just the signatures that FIPS 204 accepts, with ExpandA held to 336 candidates for an entry, and SampleInBall to 256 bytes (the
bound of the crate mldsa, where the circuit reads 264) or, for an M' over 71 bytes, to the 136 that the
circuit reads. The bound of 136 bytes lies below FIPS 204's least bound, and refuses an honest signature with a chance near
2^-140. -/
def Screened : Prop := ∀ (r : KeyList) m (i : U32) (sig : Slice U8), MessageOk m → check_signature r m i sig ⦃ y =>
  Exactly y (r.val.header.version = .Module ∧ ∃ pk ∈ r.val.keys.val[i.val]?, Fips204.verifyInternal Fips204.ml65 Fips204.real
      { Refine.Digest.used with ball := if (msgOf m).length ≤ 71 then 256 else 136 } (bytes pk.val) (msgOf m) (bytes sig.val) = some true)
    fun v => v.id = r.val.header.id ∧ v.message = m ∧ v.index = i ∧ v.sig.val = sig.val ⦄

end Refine.Aggregate
