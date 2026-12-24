import Rust.OwnKeys.Funs
import Refine.OwnKeys.Word
import Seed.OwnKeys.Statement.Late
import Seed.OwnKeys.Statement.Game
import Seed.OwnKeys.Statement.Scheme
/-! # The crate own-key-timelock computes the scheme of Seed.OwnKeys

Each claim says that the call returns, so that it neither panics nor overflows, and that its result is the scheme's,
under premises that it names. Good says what a table keeps, and for_rule establishes it for each table that it makes
(Tables). Runs says that the outside calls return and compute a KEM and the five hash functions of the scheme. Short caps
labels at 2^61 bytes. seal also needs the hash of the secret to return a value in range, Tables, Contexts and Batches
name the hash functions that they need, and release returns when its hash does. The claims hold for all hash functions
and every KEM that the outside calls compute. Refine.OwnKeysHash.Statement puts the crate's own hash functions in their
place (Joins, Returns), and Refine.OwnKeys.Game states secrecy for the game that the code plays on bytes. -/
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
open Common (Bytes)

instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩
abbrev Value := Fin 21 → ZMod 3329
abbrev Long := Array U8 64#usize
abbrev Key := Array U8 1568#usize
/-- The table's digest and the label. -/
abbrev Place := Long × Slice U8
/-- The KEM: any three functions on the lengths of ML-KEM-1024. Nothing of FIPS 203 is modelled here, so the claims on
the code hold for every such triple, and ML-KEM-1024 enters only through the assumptions of the secrecy bound (IND-CCA
security and the failure rate of decapsulation) and the premises that its calls return (Runs) and that the test of keys returns (Tables) and accepts its keys (HonestTable). -/
abbrev MlKem := Kem Long Word Key (Array U8 3168#usize) Key Word
abbrev Oracles (N : ℕ) := Hashes N Value Word Long Place Long Key
abbrev Message (N : ℕ) := Sealed N Value Word Long Key
variable {N : ℕ}

/-! ## Rust's values as the scheme's -/
/-- The 21 words of a hold the value v. -/
abbrev Holds (a : Array U16 21#usize) (v : Value) : Prop := Below 3329 a.val v
def point (j : Fin N) : ZMod 3329 := (j.val + 1 : ℕ)
def entries (l : List (Option table.Entry)) (j : Fin N) : Option (Key × Word) := l[j.val]!.map fun e => (e.key, e.digest)
def model (N : ℕ) (tb : table.Table) : Table N Word Key := ⟨tb.salt, entries tb.entry.val, tb.t.val⟩
def releases (given : Slice (Option (Array U8 32#usize))) (j : Fin N) : Option Word := given.val[j.val]?.join
def verdict : own_key_timelock.Verdict → Seed.OwnKeys.Verdict Word
  | .Accept M => .accept M | .Refuse => .refuse | .Wait => .wait
/-- A value in 32 bytes: 12 bits for each entry, lowest first. -/
def pack (v : Value) : Bytes := le 32 (∑ i, (v i).val * 4096 ^ i.val)
def slotBytes : Option (Key × Value × Word) → Bytes
  | none => [] | some s => bytes s.1.val ++ pack s.2.1 ++ bytes s.2.2.val
def encode (b : Message N) : Bytes := (List.ofFn b.1).flatMap slotBytes ++ bytes b.2.1.val ++ bytes b.2.2.val
/-- The bytes are the encoding of b, which has the table's slots. -/
def Shows (tb : table.Table) (x : List U8) (b : Message N) : Prop :=
  bytes x = encode b ∧ ∀ j, (b.1 j).isSome = ((model N tb).entry j).isSome
/-- What a table keeps. -/
structure Good (N : ℕ) (tb : table.Table) : Prop where
  (size : tb.entry.val.length = N) (small : N ≤ 128) (slots : tb.slots.val = #{j | ((model N tb).entry j).isSome})
  (pos : 0 < tb.t.val) (le : tb.t.val ≤ tb.slots.val)

/-- The string is shorter than 2^61 bytes, as the hash's encoding of lengths needs. -/
abbrev Short (s : Slice U8) : Prop := s.val.length < 2 ^ 61
/-- The outside calls return, and compute the KEM k and, in the context cx, the hash functions H. Runs asks wrap and
expand to return on every input, not only on those of a run. For the crate's own hash functions this means that every
stream that they draw from holds enough candidates below 3,329, which no proof gives (Ends in
Refine.OwnKeysHash.Statement). -/
structure Runs (X : Ext) (cx : Long) (k : MlKem) (H : Oracles N) : Prop where
  keygen : ∀ s, X.ext_keygen s = ok (k.keygen s)
  key : ∀ s, X.ext_public_key s = ok (k.keygen s).1
  encaps : ∀ e m, X.ext_encaps e m = ok (k.encaps e m)
  decaps : ∀ d c, X.ext_decaps d c = ok (k.decaps d c)
  announce : ∀ (i : U64) (j : Fin N) r, i.val = j → X.hash_announce cx i r = ok (H.announce (j, r))
  seed : ∀ s (i : U64) (j : Fin N) r, i.val = j → X.hash_seed cx s i r = ok (H.seed (s, j, r))
  mask : ∀ d l a σ, Short l → Holds a σ → X.hash_mask d l a = ok (H.mask ((d, l), σ))
  wrap : ∀ d l w v (i : U64) (j : Fin N) c κ, Short l → i.val = j → ∃ a,
    X.hash_wrap d l w v i c κ = ok (a, (H.wrap (((d, l), w, v), j, c, κ)).2) ∧ Holds a (H.wrap (((d, l), w, v), j, c, κ)).1
  expand : ∀ a σ (n : Usize), Holds a σ → n.val = N → ∃ c m, X.hash_expand cx a n = ok (c, m) ∧
    c.val.length = N ∧ m.val = List.ofFn (H.expand σ).2 ∧ ∀ j : Fin N, Holds c.val[j.val]! ((H.expand σ).1 j)

/-! ## The calls -/
variable [X : Ext] (k : MlKem) (H : Oracles N)
/-- seal encodes sealWith at the secret that the hash gave. -/
def Seals : Prop := ∀ tb label M fresh a σ, Good N tb → Runs X tb.cx k H → Short label →
  X.hash_secret tb.d label M fresh = ok a → Holds a σ → «seal» tb label M fresh
    ⦃ out => Shows tb out.val (sealWith point k H (model N tb) (tb.d, label) σ M) ⦄
/-- open gives the verdict of read on the message that the bytes show, and refuses all other bytes. -/
def Reads : Prop := ∀ tb label given x reading, Good N tb → Runs X tb.cx k H → Short label →
  «open» tb label given x reading ⦃ v =>
  (∀ b, Shows tb x.val b →
    verdict v = read point k H (model N tb) (tb.d, label) b (releases given) (reading matches .Deciding)) ∧
  ((¬ ∃ b : Message N, Shows tb x.val b) → v = .Refuse) ⦄
/-- A field passes if it is a release that passes, or zero for a party with no slot. A party sends zero if it has no
slot, its release if that passes, and else nothing. -/
def Fields : Prop := ∀ tb (i : Usize) r, Good N tb → Runs X tb.cx k H →
  table.Table.check_field tb i r ⦃ y => y = true ↔ ∃ j : Fin N, j = i.val ∧
    if ((model N tb).entry j).isSome then Passes k H (model N tb) j r else r = (0 : Word) ⦄ ∧
  table.Table.field tb i r ⦃ y => ∀ z, y = some z ↔ ∃ j : Fin N, j = i.val ∧
    if ((model N tb).entry j).isSome then Passes k H (model N tb) j r ∧ z = r else z = (0 : Word) ⦄
/-- A party announces the digest and the key that Passes asks for. -/
def Announces : Prop := ∀ cx salt (i : Usize) (j : Fin N) r, Runs X cx k H → i.val = j →
  table.digest_of cx i r ⦃ y => y = H.announce (j, r) ⦄ ∧
  table.key_of cx salt i r ⦃ y => y = (k.keygen (H.seed (salt, j, r))).1 ⦄

def epochBytes (e : table.Epoch) : Bytes :=
  bytes e.chain.val ++ le 8 e.number.val ++ bytes e.committee.val ++ le 8 e.n.val ++ [if e.rule matches .Late then 1 else 0]
def entryBytes : Option (Key × Word) → Bytes
  | none => [0] | some e => 1 :: bytes e.1.val ++ bytes e.2.val
/-- The string whose hash is a table's digest. -/
def tableString (cx : Long) (salt : Word) (t : ℕ) (entry : Fin N → Option (Key × Word)) : Bytes :=
  bytes cx.val ++ bytes salt.val ++ le 1 t ++ (List.ofFn entry).flatMap entryBytes
/-- The string whose hash a party signs for a batch. -/
def batchString (epoch : table.Epoch) (i : ℕ) (salt : Option Word) (views : List U64) (items : Bytes) : Bytes :=
  epochBytes epoch ++ le 8 i ++ (salt.elim [0] fun s => 1 :: bytes s.val) ++ le 8 views.length ++
    views.flatMap (fun u => le 8 u.val) ++ items
omit k H in
/-- The table of a view, for any test of keys and any hash functions of context and table. Under the late rule the
2f + 1 lowest keyed parties have slots at threshold f + 1, and else all keyed parties at their number less f. -/
def Tables : Prop := ∀ (valid : Key → Bool) (context : Bytes → U64 → Long) (digest : Bytes → Long),
  (∀ e, X.ext_valid_key e = ok (valid e)) → (∀ s u, Short s → X.hash_context s u = ok (context (bytes s.val) u)) →
  (∀ s, Short s → X.hash_table s = ok (digest (bytes s.val))) → ∀ epoch view salt announced, announced.val.length = N →
  let f := (N - 1) / 3
  let keyed : Finset (Fin N) := {j | ∃ e ∈ entries announced.val j, valid e.1}
  let J := if epoch.rule matches .Late then lowest (2 * f + 1) keyed else keyed
  table.Table.for_rule epoch view salt announced ⦃ o => match o with
    | none => epoch.n.val ≠ N ∨ N < 4 ∨ 128 < N ∨ #keyed < 2 * f + 1
    | some tb => epoch.n.val = N ∧ 4 ≤ N ∧ 2 * f + 1 ≤ #keyed ∧ Good N tb ∧ Fit point (model N tb) ∧ tb.salt = salt ∧
        tb.cx = context (epochBytes epoch) view ∧ (∀ j, (model N tb).entry j = if j ∈ J then entries announced.val j else none) ∧
        tb.t.val = (if epoch.rule matches .Late then f + 1 else #keyed - f) ∧
        tb.d = digest (tableString tb.cx salt tb.t.val (model N tb).entry) ⦄
omit k H in
/-- The context is the hash of epoch and view, and the getters give the table's fields. -/
def Contexts : Prop := (∀ (context : Bytes → U64 → Long), (∀ s u, Short s → X.hash_context s u = ok (context (bytes s.val) u)) →
    ∀ (epoch : table.Epoch) view, epoch.context view ⦃ c => c = context (epochBytes epoch) view ⦄) ∧
  ∀ tb : table.Table, tb.digest = ok tb.d ∧ table.Table.impl.slots tb = ok tb.slots ∧ tb.threshold = ok tb.t
omit k H in
/-- What a party signs names the epoch, the party, the kind with the salt, the views and the items, for inputs of up
to 2^30 bytes. There is nothing to sign unless the views increase and each has one item. The release is the hash of
root, context and party, and a party signs the digest of a batch under the context BATCH_CONTEXT of ML-DSA. -/
def Batches : Prop := (∀ (digest : Bytes → Long), (∀ s, Short s → X.hash_batch s = ok (digest (bytes s.val))) →
    ∀ (epoch : table.Epoch) (i : Usize) (views : Slice U64) salt (items : Slice U8),
      8 * views.val.length + items.val.length ≤ 2 ^ 30 →
      epoch.batch i views salt items ⦃ y => y =
        if views.val ≠ [] ∧ (nats views.val).IsChain (· < ·) ∧ items.val.length = views.val.length * (if salt.isSome then 1568 else 32)
        then some (digest (batchString epoch i.val salt views.val (bytes items.val))) else none ⦄) ∧
  (∀ root cx (i : Usize), table.release root cx i = X.hash_release root cx (UScalar.cast .U64 i)) ∧
  bytes table.BATCH_CONTEXT.val = "own-key-timelock/batch".toList.map fun c => .ofNat 256 c.toNat

def kind : table.Vote → Late.Kind | .Notarize => .notarize | .Nullify => .nullify | .Finalize => .finalize
omit k H X in
/-- A vote carries the release of its own view, or under the late rule of the view that the model of votes names.
The code counts views from 1, and the model from 0. At view 0, which no vote has, the late rule gives view 0 to a
finalize vote and nothing to the other kinds. -/
def Carries : Prop := ∀ vote (view : U64), table.carried .InView vote view ⦃ o => o = some view ⦄ ∧
  table.carried .Late vote view ⦃ o => (view.val = 0 → o = if vote matches .Finalize then some view else none) ∧
    ∀ (j : Fin N) (b : ℕ) (u : U64), 0 < view.val →
    (o = some u ↔ 0 < u.val ∧ (⟨j, kind vote, view.val - 1, b⟩ : Late.Vote N).Carries (u.val - 1)) ⦄

omit k H X in
/-- The slots of a table as the entries of the secrecy game: a party has a slot or none. -/
def slotsOf (tb : table.Table) (j : Fin N) : Entry Word Key := if ((model N tb).entry j).isSome then .own else .none
omit k H in
/-- The late rule meets the secrecy game. Under it the table has 2f + 1 slots at threshold t = f + 1. While view u has
neither T > f votes of one kind on one block nor T nullify votes, at most f parties have a release of u that is known (Late.Shut), so fewer
than t of them have a slot: the condition Few of the game holds. And any N - f signers hold t slots (Late.Count). -/
def LateLinks : Prop := ∀ (valid : Key → Bool) (context : Bytes → U64 → Long) (digest : Bytes → Long),
  (∀ e, X.ext_valid_key e = ok (valid e)) → (∀ s u, Short s → X.hash_context s u = ok (context (bytes s.val) u)) →
  (∀ s, Short s → X.hash_table s = ok (digest (bytes s.val))) → ∀ (epoch : table.Epoch) view salt announced,
  announced.val.length = N → epoch.rule = .Late →
  let f := (N - 1) / 3
  table.Table.for_rule epoch view salt announced ⦃ o => ∀ tb ∈ o,
    #{j | ((model N tb).entry j).isSome} = 2 * f + 1 ∧ tb.t.val = f + 1 ∧
    (∀ T (honest : Finset (Fin N)) log u, #honestᶜ ≤ f → f < T → Late.Ruled T honest log → ¬ Late.Certified T log u →
      Few (honestᶜ ∪ univ.filter fun j => ∃ v ∈ log, v.party = j ∧ v.Carries u) (slotsOf tb) tb.t.val) ∧
    ∀ signers : Finset (Fin N), N - f ≤ #signers → tb.t.val ≤ #{j ∈ signers | ((model N tb).entry j).isSome} ⦄
omit H in
/-- Honest announcements give a table. If the test of keys accepts every key that keygen makes, and 2f + 1 parties
announce such keys, then for_rule gives a table. That the crate's test (the check of FIPS 203 and the test for blank keys)
accepts the keys of ML-KEM-1024 is not proved here. -/
def HonestTable : Prop := ∀ (valid : Key → Bool) (context : Bytes → U64 → Long) (digest : Bytes → Long),
  (∀ e, X.ext_valid_key e = ok (valid e)) → (∀ s u, Short s → X.hash_context s u = ok (context (bytes s.val) u)) →
  (∀ s, Short s → X.hash_table s = ok (digest (bytes s.val))) → (∀ s, valid (k.keygen s).1 = true) →
  ∀ (epoch : table.Epoch) view salt announced (A : Finset (Fin N)), announced.val.length = N → epoch.n.val = N →
  4 ≤ N → N ≤ 128 → 2 * ((N - 1) / 3) + 1 ≤ #A → (∀ j ∈ A, ∃ s d, entries announced.val j = some ((k.keygen s).1, d)) →
  table.Table.for_rule epoch view salt announced ⦃ o => o.isSome ⦄

/-! ## What is left to the caller

Only Tables ties a table to its inputs. Good leaves the digest d and the context cx free, and no claim bounds the chance
that two tables or views share them. The salt and the announced entries are free inputs of for_rule, with no link to
the signed batches of Batches. Statement/Board makes this link for the tables of a board. CodeOneVerdict and CodeDecides take one table for both readers, so the caller must
ensure that readers agree on it. The rule InView has no model of votes. Under it a view opens after slots - 2f honest
votes, which can be one. -/

/-! ## The scheme's claims, on the code -/
/-- Two plain runs of open on the same bytes that decide agree, unless they show a collision of the tag or of the
digest. No Lean claim bounds the chance of such a collision; for random oracles it is about q^2 / 2^257, which is
2^-129 at q = 2^64 classical calls (computed). -/
def CodeOneVerdict : Prop := ∀ tb label given given' x v v', Good N tb → Runs X tb.cx k H → Short label →
  «open» tb label given x .Plain = ok v → «open» tb label given' x .Plain = ok v' → v ≠ .Wait → v' ≠ .Wait →
    v = v' ∨ ∃ b, Shows tb x.val b ∧ (TagMet point k H (model N tb) (tb.d, label) b (releases given) ∨
      TagMet point k H (model N tb) (tb.d, label) b (releases given') ∨ DigestMet H (releases given) (releases given'))
/-- A deciding run with t releases that pass never waits, and two runs that decide agree unless decapsulation misses.
search_here bounds the model's search for a miss when the salt is uniform and drawn after the digests are fixed. At
N = 100 and q = 2^64 classical calls the bound is 2^-104.1, at the failure rate 2^-174.8 that FIPS 203 states (not
proved here). No claim joins that search game to a run of open. Under the zero salt, which the code allows, no Lean
claim gives a bound, and q^2 times the failure rate is 2^-46.8 (computed). -/
def CodeDecides : Prop := ∀ tb label given x v, Good N tb → Runs X tb.cx k H → Short label →
  (tb.t.val ≤ #{j | ∃ r ∈ releases given j, Passes k H (model N tb) j r} →
    «open» tb label given x .Deciding = ok v → v ≠ .Wait) ∧
  ∀ given' v' d d', «open» tb label given x d = ok v → «open» tb label given' x d' = ok v' → v ≠ .Wait → v' ≠ .Wait →
    v = v' ∨ ∃ b j κ κ', Shows tb x.val b ∧ (Misses point k H (model N tb) (tb.d, label) b (releases given) j κ κ' ∨
      Misses point k H (model N tb) (tb.d, label) b (releases given') j κ κ')
/-- What seal gave opens from t releases that pass, unless decapsulation misses. -/
def CodeOpens : Prop := ∀ tb label M fresh a σ out given d, Good N tb → Runs X tb.cx k H → Short label →
  X.hash_secret tb.d label M fresh = ok a → Holds a σ → «seal» tb label M fresh = ok out →
  tb.t.val ≤ #{j | ∃ r ∈ releases given j, Passes k H (model N tb) j r} →
    «open» tb label given out.deref d = ok (.Accept M) ∨ ∃ j κ κ', Misses point k H (model N tb) (tb.d, label)
      (sealWith point k H (model N tb) (tb.d, label) σ M) (releases given) j κ κ'
end Refine.OwnKeys
