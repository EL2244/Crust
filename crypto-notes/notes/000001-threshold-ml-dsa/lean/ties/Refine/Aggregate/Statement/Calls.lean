import Aggregate.Outer.Statement.Built
import Refine.Aggregate.Statement.Oracle
import Refine.Aggregate.Statement.Systems
import Rust.AggregateVerify.Funs.ApiTwoLayer
import Rust.Std.SpecIter
open Aggregate Aggregate.Iop.KeyLists Aggregate.Reader.Mod aggregate_verify aggregate_verify.api.two_layer aggregate_verify.header aggregate_verify.pins.two_layer aggregate_verify.systems

/-! # The public calls

In f x ⦃ r => P r ⦄ the call f x returns some r, with no panic and no overflow, and P r holds. -/

namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Compile aggregate_verify
open Aggregate.Iop.Entries (Bytes)
open aggregate_verify.api.message (PreHash)
open aggregate_verify.api.need (Need)
open aggregate_verify.signers (Signers)
open Aeneas.Std.core.convert (AsRef)

/-- The result r is Ok exactly if p holds, and its value then meets R. -/
def Exactly {α ε : Type} (r : core.result.Result α ε) (p : Prop) (R : α → Prop) : Prop :=
  match r with
  | .Ok x => p ∧ R x
  | .Err _ => ¬ p

/-! ## Messages, pair lists and results -/

abbrev Msg := api.message.Message
/-- The arguments of a message's constructor. -/
inductive Said
  | pure (ctx msg : Slice U8)
  | hashed (ctx : Slice U8) (f : PreHash) (digest : Array U8 64#usize)
def Said.make : Said → Result (core.result.Result Msg api.message.TooLong)
  | pure ctx msg => api.message.Message.new ctx msg
  | hashed ctx f digest => api.message.Message.prehashed ctx f digest
/-- M' of FIPS 204, Algorithms 2 and 4, with the object identifiers of SHA-512, SHA3-512 and SHAKE256. -/
def Said.text : Said → Bytes
  | pure ctx msg => 0 :: .ofNat _ ctx.length :: bytes ctx.val ++ bytes msg.val
  | hashed ctx f digest => 1 :: .ofNat _ ctx.length :: bytes ctx.val ++ [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03,
      0x04, 0x02, match f with | .Sha512 => 3 | .Sha3_512 => 10 | .Shake256 => 12] ++ bytes digest.val

def Made : Prop := ∀ x : Said, x.make ⦃ r => Exactly r (x.text.length ≤ 207) fun m => MessageOk m ∧ msgOf m = x.text ⦄
/-- l holds the first 16,321 pairs, or all if there are fewer. -/
def Filled : Prop := ∀ (T I : Type) (ref : AsRef T Msg) (inst : core.iter.traits.iterator.Iterator I (U32 × T)) it l,
  Hands ref inst 16321 it l → (∀ x ∈ l, MessageOk x.2) →
  let ps := l.map fun x => (x.1.val, msgOf x.2)
  pair_list.PairList.new ref inst it ⦃ r => Exactly r
    (ps ≠ [] ∧ (ps.map Prod.fst).Pairwise (· < ·) ∧ ∀ p ∈ ps, p.1 < 16320) fun s => PairListOk s ∧ pairsOf s = ps ⦄
/-- An identifier is the words of 64 bytes. -/
def Trusted : Prop := ∀ b, Id.trusted b ⦃ r =>
  r.map (wds ·.val) = if b.length = 64 then some (Reader.wordsOf (bytes b.val)) else none ⦄
def Written : Prop := ∀ id : header.Id, Id.to_bytes id ⦃ b =>
  bytes b.val = Refine.Aggregate.bytesOf (wds id.val) ⦄
def Weighed : Prop := ∀ (s : Signers) need, s.meets need ⦃ r => r = true ↔ Met need s.weight.val s.total.val ⦄
/-- The accessors give what shownOf reads. -/
def Listing : Prop := ∀ s : Signers, Readable s → Signers.impl.weight s = .ok s.weight ∧ Signers.impl.id s = .ok s.id ∧
  s.indices ⦃ v => (alloc.vec.Vec.val v).map (·.val) = setBitsOf s.bits.val ⦄ ∧
  ∀ (i : Usize) (index : U32), (setBitsOf s.bits.val)[i.val]? = some index.val →
    s.pair i index ⦃ o => o.map (fun p => (p.1.val, msgOf p.2)) = (shownOf s).pairs[i.val]? ∧ ∀ p ∈ o, MessageOk p.2 ⦄
open _root_.core.iter.traits.iterator core.iter.traits.iterator in
def Paired : Prop := ∀ s : Signers, Readable s → s.pairs ⦃ it => ∃ l, Rust.Yields
  (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
    (IteratorEnumerate (IteratorVecIntoIter U32))
    Signers.pairs.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeU32OptionPairU32Message) it l ∧
  l.map (fun p => (p.1.val, msgOf p.2)) = (shownOf s).pairs ∧ ∀ p ∈ l, MessageOk p.2 ⦄
/-- Results that compare equal have one identifier and the same pairs. -/
def Compared : Prop := ∀ s t : Signers, Readable s → Readable t →
  Signers.Insts.CoreCmpPartialEqSigners.eq s t ⦃ r => r = true → s.id = t.id ∧ (shownOf s).pairs = (shownOf t).pairs ⦄

end Refine.Aggregate

namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Common
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Mod.Indices (classOf)
open _root_.Aggregate (Closed)

/-! ## Loading, opening and checking -/

/-- The model's verifier accepts if its hash is G. -/
def Accepts (F : Mod.Scheme.Fixed Nw) (G : In → Val) (x : Outer.Claim) : Prop :=
  Leaves id (((Outer.system F).verify x ()).via fun c => (pure (G c) : Closed Val))

/-- F has the circuit's hash, and s holds the systems of F at the bytes in ready. -/
def Fit (F : Mod.Scheme.Fixed Nw) (ready : Cls → Prop) [aggregate_verify.Ext] (s : Systems) : Prop :=
  F.dig = messageDigest ∧ s.version = .Module ∧ SystemsOk F ready Systems.Insts.Aggregate_verifySystemsSource s
/-- The decoder takes the files of p, alone and beside each system that shares its list. A load runs one of these tests for each wanted system. -/
def Decodes [X : aggregate_verify.Ext] (p : pins.SystemPin) : Prop := (∃ t, systems.decode p = .ok (some t)) ∧
  ∀ q ∈ TWO_LAYER.val, q.pin.ln = p.pin.ln → (X.files q.pin.files).2.1 = (X.files p.pin.files).2.1 →
    ∀ t, systems.decode q = .ok (some t) → ∃ u, systems.decode_sharing p t.1 = .ok (some u)
/-- s holds wanted systems alone, and each wanted system that decodes. -/
def Holds (F : Mod.Scheme.Fixed Nw) [aggregate_verify.Ext] (wanted : Cls → Prop) (s : Systems) : Prop := ∃ ready, Fit F ready s ∧
  (∀ b, ready b → wanted b) ∧ ∀ p ∈ TWO_LAYER.val, wanted (byte p.class) → Decodes p → ready (byte p.class)

def Loads : Prop := ∀ [aggregate_verify.Ext] F file, Stored F file →
  (∀ wanted, api.two_layer.load wanted ⦃ s => Holds F (· ∈ bytes wanted.val) s ⦄) ∧
  ∀ g c com, HeaderIs g c com → api.two_layer.load_for c ⦃ s => Holds F (Serves · (listSize com)) s ⦄

def Opened : Prop := ∀ [X : aggregate_verify.Ext] G, Frames X.sha512 G → ∀ b trusted,
  let sized := 0 < b.length ∧ b.length ≤ 8 * (15 + 2 ^ 16) ∧ 8 ∣ b.length
  let ours := (bytes b.val).head? = some 0x7d
  let named := fn trusted = cv (G (none, .keys (headerOf b)))
  «open» b trusted ⦃ r => Exactly r (8 ∣ b.length ∧ Mod.Opens (headerOf b) ∧ named) (HeaderIs (G ⟨none, ·⟩) · (headerOf b)) ∧
    (r matches .Err .UnknownVersion ↔ sized ∧ ¬ ours) ∧ (r matches .Err .WrongId ↔ sized ∧ ours ∧ ¬ named) ⦄

/-- The accessors of an opened commitment. -/
def Read : Prop := ∀ [aggregate_verify.Ext] g c com, HeaderIs g c com → Header.impl.id c = .ok c.id ∧
  c.to_bytes ⦃ b => bytes b.val = bytesOf com.1 ⦄ ∧ c.max_len ⦃ n => n.val = Mod.maxLen (listSize com) ⦄ ∧
  ∀ F ready s, Fit F ready s → s.serves c ⦃ r => r = true ↔ ∀ b, Serves b (listSize com) → ready b ⦄

/-- A claim on the check of c, which holds the words com. pass says that the system is loaded and the model accepts. -/
def Always (claim : ∀ (_ready : Cls → Prop) (_pass : Mod.Scheme.Given Nw → Prop) [aggregate_verify.Ext], Systems → Header → Words Nw → Prop) : Prop :=
  ∀ [X : aggregate_verify.Ext] F ready G s c com, Fit F ready s → Frames X.sha512 G → HeaderIs (G ⟨none, ·⟩) c com →
    claim ready (fun o => ready (o.bytes.headD 0) ∧ Accepts F G ⟨com, com, o.call, o.bytes⟩) s c com

/-- The kind of a refusal, with the reason of a failed proof left out. -/
inductive Kind | unsupported | length | bitmap | tooDeep | cover | belowNeed | proof
def kind : api.refusal.Refusal → Kind
  | .Unsupported => .unsupported | .Length => .length | .Bitmap => .bitmap | .TooDeep => .tooDeep | .Cover => .cover
  | .BelowNeed => .belowNeed | .Proof _ => .proof
/-- The first test that fails. valid says that the caller's request is well formed, and met that its need is met. -/
noncomputable def refusal (ready : Cls → Prop) (valid met : Prop) (o : Mod.Scheme.Given Nw) : Kind :=
  let n := listSize o.com
  let b : Cls := o.bytes.headD 0
  let head := 1 + innerCount b * Mod.entryLen n
  if ¬ valid then .unsupported else if o.bytes = [] ∨ Mod.maxLen n < o.bytes.length then .length
  else if ¬ Serves b n then .proof else if o.bytes.length < head ∨ ¬ 8 ∣ o.bytes.length - head then .length
  else if ¬ ∀ c < innerCount b, (classOf n).Step4 n (entries o c) then .bitmap
  else if ¬ (classOf n).Step5 (innerCount b) (entries o) o.call then .cover else if ¬ met then .belowNeed
  else if ¬ ready b then .unsupported else .proof

def Verified : Prop := Always fun ready pass _ s c com => ∀ m b need, MessageOk m →
  let o : Mod.Scheme.Given Nw := ⟨com, .one (msgOf m), bytes b.val⟩
  let met := ∀ y ∈ results o, Met need y.weight y.total
  api.two_layer.verify s c m b need ⦃ r =>
    Exactly r (pass o ∧ met) (fun y => [shownOf y] = results o ∧ y.id = c.id ∧ Readable y) ∧
    ∀ e, r = .Err e → kind e = refusal ready (∀ x y, need = .MoreThan x y → x.val < y.val) met o ⦄

def VerifiedEach : Prop := Always fun ready pass _ s c com => ∀ (lists : Slice pair_list.PairList) b, (∀ y ∈ lists.val, PairListOk y) →
  let o : Mod.Scheme.Given Nw := ⟨com, .each (lists.val.map pairsOf), bytes b.val⟩
  verify_each s c lists b ⦃ r =>
    Exactly r (pass o) (fun v => v.val.map shownOf = results o ∧ ∀ y ∈ v.val, y.id = c.id ∧ Readable y) ∧
    ∀ e, r = .Err e → kind e = refusal ready (o.call.Ok (listSize com)) True o ⦄

/-- Both calls refuse a key list of another form, and systems of another form. -/
def Foreign : Prop := ∀ [aggregate_verify.Ext] (s : Systems) (c : Header) b,
  c.version ≠ .Module ∨ (∃ g com, HeaderIs g c com) ∧ (∀ p ∈ s.pins.val, p.pin.version.val ≠ 0x7d) →
  (∀ m need, api.two_layer.verify s c m b need ⦃ r => r matches .Err .Unsupported ⦄) ∧
  ∀ lists, verify_each s c lists b ⦃ r => r matches .Err .Unsupported ⦄

end Refine.Aggregate
