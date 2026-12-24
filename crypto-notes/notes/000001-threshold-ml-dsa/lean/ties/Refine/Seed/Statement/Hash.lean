import Rust.SeedHash.Funs
import Rust.VarveKeysHash.Funs
import Rust.VarveKeys.Ext
import Rust.Std.Bytes
import Refine.Mldsa.Abs

/-!
# The hashes of varve and varve-keys are cSHAKE256 under their labels

The other claims on the two crates treat each function of src/hash.rs as an oracle, a field of the class Ext. This
file speaks of their bodies, which are translated on their own. Each computes cSHAKE256 (SP 800-185) with its label
as the customization string, on its fields joined in order. Two functions of varve-keys are those of FIPS 203
instead: H, which is SHA3-256, and SampleNTT, which reads SHAKE128.

A function that gives bytes returns the first bytes of the output. A function that gives values of Z/3329 reads the
output as candidates of 12 bits and keeps those below 3329 in order. That loop has no bound, so its claim has two
parts: the call never panics and returns nothing else, and it returns if the output holds enough such candidates. A
last claim says that labels differ and that an input names its fields, so that two calls with other labels or fields
absorb other strings.

Three games in Lean treat eight of these hashes as random oracles: key, pad and seed (Seed.Statement.Game), stream and
weigh (Seed.Statement.DealingGame), and tag, mask and reject (Seed.Statement.Timelock). The draws, own, kem and
process stand for uniform secret values there, the functions that give 48 bytes stand for digests with no collision,
and H and SampleNTT are parts of ML-KEM. Other games treat more of them as random oracles: the digests of runs, parts and dealings among others, with a term for
collisions (Seed.Statement.SessionDigests and PhaseDigests), kem and own (LongTerm and SessionSeeded), and draws (SessionSeeded and EpochSeeded). The proofs in
proofs/varve.md (section 1) and proofs/varve-keys.md take cSHAKE256 under all labels as one random oracle.
-/

namespace Refine.Seed.Hash

open Aeneas Aeneas.Std Aeneas.Std.WP varve_hash
open Common (Bytes)
open Rust (bytes byte le nats)
open Fips204.Keccak (cshake256 spongeP shake128 sha3 encodeString)
open Refine.Mldsa (Took cshakeHead)

abbrev B16 := Array U8 16#usize
abbrev B32 := Array U8 32#usize
abbrev B48 := Array U8 48#usize
abbrev B64 := Array U8 64#usize

/-! ## The specification -/

/-- The bytes of a label of varve, and of varve-keys. -/
def label (s : String) : Bytes := ("varve-seed/" ++ s).toList.map fun c => .ofNat 256 c.toNat
def keysLabel (s : String) : Bytes := ("varve-keys/" ++ s).toList.map fun c => .ofNat 256 c.toNat
/-- The output of cSHAKE256 on the input x, under such a label. -/
def H (s : String) (x : Bytes) : ℕ → Fin 256 := cshake256 (label s) x
def HK (s : String) (x : Bytes) : ℕ → Fin 256 := cshake256 (keysLabel s) x
/-- The first n bytes of an output. -/
def first (n : ℕ) (f : ℕ → Fin 256) : Bytes := List.ofFn fun i : Fin n => f i

/-- Candidate k of an output: bytes 3m, 3m + 1 and 3m + 2 give candidates 2m and 2m + 1, low bits first. These are
d₁ and d₂ of FIPS 203, Algorithm 7. -/
def cand (f : ℕ → Fin 256) (k : ℕ) : ℕ :=
  if k % 2 = 0 then (f (3 * (k / 2))).val + (f (3 * (k / 2) + 1)).val % 16 * 256
  else (f (3 * (k / 2) + 1)).val / 16 + (f (3 * (k / 2) + 2)).val * 16
/-- The first n candidates below 3329, if the first c candidates hold that many. -/
def sample (f : ℕ → Fin 256) (n c : ℕ) : Option (List ℕ) :=
  let kept := ((List.range c).map (cand f)).filter (· < 3329)
  if n ≤ kept.length then some (kept.take n) else none

/-- The call returns the first N bytes of the output f. -/
def GivesBytes {N : Usize} (call : Result (Array U8 N)) (f : ℕ → Fin 256) : Prop :=
  call ⦃ y => bytes y.val = first N.val f ⦄
/-- The call gives the first n candidates below 3329 of the output f. It never panics and returns nothing else (in
the form ⦃ · ⦄div a call may also run for ever), and it returns whenever f holds n such candidates. Allocation succeeds in the
model, so this speaks of the sizes that the code asks for, all small. -/
def GivesValues (call : Result (alloc.vec.Vec U16)) (f : ℕ → Fin 256) (n : ℕ) : Prop :=
  call ⦃ v => ∃ c, sample f n c = some (nats v.val) ⦄div ∧
  ∀ c l, sample f n c = some l → call ⦃ v => nats v.val = l ⦄

/-! ## The inputs with more than two fields

le n k writes the low n bytes of k, low byte first. -/

def drawIn (seed : B32) (owner : U8) (context : B48) (purpose : U8) (index : U16) : Bytes :=
  bytes context.val ++ [byte owner, byte purpose] ++ le 2 index.val ++ bytes seed.val
def processIn (owner : U8) (secret : B64) (fresh : B32) (context : B48) : Bytes :=
  bytes context.val ++ [byte owner] ++ bytes secret.val ++ bytes fresh.val
def postIn (run : B48) (sender : U8) (head : Slice U8) : Bytes := bytes run.val ++ [byte sender] ++ bytes head.val
def streamIn (run : B48) (kind dealer member : U8) (key : B32) : Bytes :=
  bytes run.val ++ [byte kind, byte dealer, byte member] ++ bytes key.val
def weighIn (run : B48) (kind dealer : U8) (parts : Slice B48) : Bytes :=
  bytes run.val ++ [byte kind, byte dealer] ++ parts.val.flatMap fun p => bytes p.val
/-- An address (the run, the row, the party and the place), and then a secret or a key. -/
def addressIn (run : B48) (u : U32) (j h : U8) (x : B32) : Bytes :=
  bytes run.val ++ le 4 u.val ++ [byte j, byte h] ++ bytes x.val
def seedIn (run : B48) (view : U64) (head : Slice U8) : Bytes := bytes run.val ++ le 8 view.val ++ bytes head.val
def leafIn (run : B48) (u : U32) (row : Slice U8) : Bytes := bytes run.val ++ le 4 u.val ++ bytes row.val
def batchIn (root : B48) (number : Usize) (faulty : B16) : Bytes :=
  bytes root.val ++ le 1 number.val ++ bytes faulty.val
/-- The run and a keyed view, and then x. -/
def viewIn (run : B48) (view : Usize) (x : Bytes) : Bytes := bytes run.val ++ le 4 view.val ++ x
/-- The sender's label lb enters with its length, so the ciphertext alone has a free length. -/
def tagIn (run : B48) (view : Usize) (shared : B32) (lb capsule : Slice U8) (message : B32) : Bytes :=
  viewIn run view (bytes shared.val ++ encodeString (bytes lb.val) ++ bytes capsule.val ++ bytes message.val)

/-! ## The claims on varve -/

/-- The calls on a sponge. Took x r n d M says that the sponge x, of rate r, n rounds and domain byte d, has absorbed
M. start refuses the empty label. -/
def Sponge : Prop :=
  (∀ l x : Slice U8, l.val ≠ [] → l.val.length < 2 ^ 61 →
    hash.start l x ⦃ h => Took h 136 24 0x04 (cshakeHead [] (bytes l.val) ++ bytes x.val) ⦄) ∧
  (∀ N h r n d M, Took h r n d M → GivesBytes (hash.bytes N h) (spongeP r n d M)) ∧
  ∀ k h r n d M, Took h r n d M → GivesValues (hash.values h k) (spongeP r n d M) k.val

/-- A party's draws, the name of a session, and the secrets that follow from a party's lasting secret. -/
def Draws : Prop :=
  (∀ seed owner context purpose index, GivesBytes (hash.draw_key seed owner context purpose index)
    (H "draw" (drawIn seed owner context purpose index))) ∧
  (∀ seed owner context purpose index, GivesBytes (hash.draw_wide seed owner context purpose index)
    (H "draw" (drawIn seed owner context purpose index))) ∧
  (∀ seed owner context purpose index n, GivesValues (hash.draw_values seed owner context purpose index n)
    (H "draw" (drawIn seed owner context purpose index)) n.val) ∧
  (∀ caller committee, GivesBytes (hash.sid caller committee) (H "session" (bytes caller.val ++ bytes committee.val))) ∧
  (∀ secret, GivesBytes (hash.kem_seed secret) (H "kem" (bytes secret.val))) ∧
  (∀ secret, GivesBytes (hash.own secret) (H "own" (bytes secret.val))) ∧
  ∀ owner secret fresh context,
    GivesBytes (hash.process owner secret fresh context) (H "process" (processIn owner secret fresh context))

/-- The log and the dealing: runs, parts, posts, streams, the weights of the check on degrees, and the digests of the
posts that count and of the listed files. -/
def Dealing : Prop :=
  (∀ context joins, GivesBytes (hash.run context joins) (H "run" (bytes context.val ++ bytes joins.val))) ∧
  (∀ part, GivesBytes (hash.part part) (H "part" (bytes part.val))) ∧
  (∀ run sender head, GivesBytes (hash.post run sender head) (H "post" (postIn run sender head))) ∧
  (∀ run kind dealer member key n,
    GivesValues (hash.stream run kind dealer member key n) (H "stream" (streamIn run kind dealer member key)) n.val) ∧
  (∀ run kind dealer parts n,
    GivesValues (hash.weigh run kind dealer parts n) (H "weigh" (weighIn run kind dealer parts)) n.val) ∧
  (∀ run posts, GivesBytes (hash.counted run posts) (H "counted" (bytes run.val ++ bytes posts.val))) ∧
  ∀ context files, GivesBytes (hash.listed context files) (H "listed" (bytes context.val ++ bytes files.val))

/-- The table: short keys, pads with masks, seeds of views, and the digests of capsules, leaves, nodes and roots. -/
def Tables : Prop :=
  (∀ run u j h secret, GivesBytes (hash.key run u j h secret) (H "key" (addressIn run u j h secret))) ∧
  (∀ run u j h key n, GivesValues (hash.pad run u j h key n) (H "pad" (addressIn run u j h key)) n.val) ∧
  (∀ run view head, GivesBytes (hash.seed run view head) (H "seed" (seedIn run view head))) ∧
  (∀ capsules, GivesBytes (hash.capsules capsules) (H "capsules" (bytes capsules.val))) ∧
  (∀ run u row, GivesBytes (hash.leaf run u row) (H "leaf" (leafIn run u row))) ∧
  (∀ left right, GivesBytes (hash.node left right) (H "node" (bytes left.val ++ bytes right.val))) ∧
  ∀ head top, GivesBytes (hash.root head top) (H "table" (bytes head.val ++ bytes top.val))

/-! ## The claims on varve-keys -/

/-- A batch: its name, what a go signs, the posts that a reader read, and the leaves and roots of the keys. -/
def Batches : Prop :=
  (∀ root number faulty,
    GivesBytes (varve_keys_hash.hash.batch root number faulty) (HK "batch" (batchIn root number faulty))) ∧
  (∀ counted squares,
    GivesBytes (varve_keys_hash.hash.go counted squares) (HK "go" (bytes counted.val ++ bytes squares.val))) ∧
  (∀ ids, GivesBytes (varve_keys_hash.hash.read ids) (HK "read" (bytes ids.val))) ∧
  (∀ run view leaf,
    GivesBytes (varve_keys_hash.hash.key_leaf run view leaf) (HK "leaf" (viewIn run view (bytes leaf.val)))) ∧
  (∀ sid run top, GivesBytes (varve_keys_hash.hash.keys_root sid run top)
    (HK "root" (bytes sid.val ++ bytes run.val ++ bytes top.val))) ∧
  ∀ table keys, GivesBytes (varve_keys_hash.hash.shown table keys) (HK "shown" (bytes table.val ++ bytes keys.val))

/-- A sealed message: its tag and mask, the seed of implicit rejection, and FIPS 203's H and SampleNTT, which reads
rho, then the column j, then the row i. -/
def Sealing : Prop :=
  (∀ run view shared (lb : Slice U8) capsule message, lb.val.length < 2 ^ 61 →
    GivesBytes (varve_keys_hash.hash.tag run view shared lb capsule message)
      (HK "tag" (tagIn run view shared lb capsule message))) ∧
  (∀ shared tag, GivesBytes (varve_keys_hash.hash.mask shared tag) (HK "mask" (bytes shared.val ++ bytes tag.val))) ∧
  (∀ run view packed,
    GivesBytes (varve_keys_hash.hash.reject run view packed) (HK "reject" (viewIn run view (bytes packed.val)))) ∧
  (∀ ek, varve_keys_hash.hash.key_hash ek ⦃ y => bytes y.val = sha3 32 (bytes ek.val) ⦄) ∧
  ∀ rho i j, GivesValues (varve_keys_hash.hash.matrix_entry rho i j)
    (shake128 (bytes rho.val ++ le 1 j.val ++ le 1 i.val)) 256

/-! ## The bodies in the place of the oracles -/

/-- The outside calls of both crates with each hash set to its body, and base for ML-KEM and ML-DSA. This is the
instance on which the other claims speak of the code as it runs. -/
abbrev withBodies (base : varve_keys.Ext) : varve_keys.Ext :=
  { base with
    hash_draw_key := hash.draw_key, hash_draw_wide := hash.draw_wide, hash_draw_values := hash.draw_values
    hash_sid := hash.sid, hash_kem_seed := hash.kem_seed, hash_own := hash.own, hash_process := hash.process
    hash_run := hash.run, hash_part := hash.part, hash_post := hash.post, hash_stream := hash.stream
    hash_weigh := hash.weigh, hash_counted := hash.counted, hash_listed := hash.listed
    hash_key := hash.key, hash_pad := hash.pad, hash_seed := hash.seed, hash_capsules := hash.capsules
    hash_leaf := hash.leaf, hash_node := hash.node, hash_root := hash.root
    hash_batch := varve_keys_hash.hash.batch, hash_go := varve_keys_hash.hash.go
    hash_read := varve_keys_hash.hash.read, hash_key_leaf := varve_keys_hash.hash.key_leaf
    hash_keys_root := varve_keys_hash.hash.keys_root, hash_shown := varve_keys_hash.hash.shown
    hash_tag := varve_keys_hash.hash.tag, hash_mask := varve_keys_hash.hash.mask
    hash_reject := varve_keys_hash.hash.reject, hash_key_hash := varve_keys_hash.hash.key_hash
    hash_matrix_entry := varve_keys_hash.hash.matrix_entry }

/-- The output from which a source draws: its seed, under its context, owner, and the purpose and index. -/
def drawn (s : varve.source.Source) (purpose : U8) (index : U16) : ℕ → Fin 256 :=
  H "draw" (drawIn s.seed.val (UScalar.cast .U8 s.owner) s.context purpose index)

/-- The coins of a process (src/source.rs) are these draws. -/
def Sources : Prop := ∀ (base : varve_keys.Ext) (s : varve.source.Source) (purpose : U8) (index : U16),
  @varve.source.Source.key (withBodies base).toExt s purpose index
    ⦃ y => bytes y.val.val = first 32 (drawn s purpose index) ⦄ ∧
  @varve.source.Source.wide (withBodies base).toExt s purpose index
    ⦃ y => bytes y.val.val = first 64 (drawn s purpose index) ⦄ ∧
  ∀ n, GivesValues (do let y ← @varve.source.Source.values (withBodies base).toExt s purpose index n; .ok y.val)
    (drawn s purpose index) n.val

/-! ## What the specification gives -/

/-- The sampler gives n values below 3329, and more candidates do not change them. These are the laws that the other
claims ask of the oracles that give values. -/
def Sampler : Prop := ∀ f n c l, sample f n c = some l →
  l.length = n ∧ (∀ x ∈ l, x < 3329) ∧ ∀ c', c ≤ c' → sample f n c' = some l

/-- All labels of the two crates. -/
def labels : List Bytes :=
  ["draw", "session", "kem", "own", "process", "run", "part", "post", "stream", "weigh", "counted", "listed", "key",
    "pad", "seed", "capsules", "leaf", "node", "table"].map label ++
  ["batch", "go", "read", "leaf", "root", "shown", "tag", "mask", "reject"].map keysLabel

/-- The first blocks under the labels differ, and each input names its fields, for batch numbers below 256, views
below 2^32 and a sender's label below 2^61 bytes. The three forms of a draw share one label and the number of values
is not hashed, so the callers give each purpose one form. -/
def Separate : Prop :=
  (labels.map (cshakeHead [])).Nodup ∧ (∀ l ∈ labels, (cshakeHead [] l).length = 136) ∧
  (fun x : B32 × U8 × B48 × U8 × U16 => drawIn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).Injective ∧
  (fun x : U8 × B64 × B32 × B48 => processIn x.1 x.2.1 x.2.2.1 x.2.2.2).Injective ∧
  (fun x : B48 × U8 × Slice U8 => postIn x.1 x.2.1 x.2.2).Injective ∧
  (fun x : B48 × U8 × U8 × U8 × B32 => streamIn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).Injective ∧
  (fun x : B48 × U8 × U8 × Slice B48 => weighIn x.1 x.2.1 x.2.2.1 x.2.2.2).Injective ∧
  (fun x : B48 × U32 × U8 × U8 × B32 => addressIn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).Injective ∧
  (fun x : B48 × U64 × Slice U8 => seedIn x.1 x.2.1 x.2.2).Injective ∧
  (fun x : B48 × U32 × Slice U8 => leafIn x.1 x.2.1 x.2.2).Injective ∧
  Set.InjOn (fun x : B48 × Usize × B16 => batchIn x.1 x.2.1 x.2.2) {x | x.2.1.val < 256} ∧
  Set.InjOn (fun x : B48 × Usize × Bytes => viewIn x.1 x.2.1 x.2.2) {x | x.2.1.val < 2 ^ 32} ∧
  Set.InjOn (fun x : B48 × Usize × B32 × Slice U8 × Slice U8 × B32 =>
      tagIn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    {x | x.2.1.val < 2 ^ 32 ∧ x.2.2.2.1.val.length < 2 ^ 61} ∧
  (fun x : B48 × B48 × B48 => bytes x.1.val ++ bytes x.2.1.val ++ bytes x.2.2.val).Injective ∧
  (∀ N : Usize, (fun x : Array U8 N × List U8 => bytes x.1.val ++ bytes x.2).Injective) ∧
  ∀ N : Usize, (fun x : List U8 × Array U8 N => bytes x.1 ++ bytes x.2.val).Injective

/-- The bodies of the two files src/hash.rs are cSHAKE256 under their labels, SHA3-256 and SampleNTT. -/
def Claim : Prop := Sponge ∧ Draws ∧ Dealing ∧ Tables ∧ Batches ∧ Sealing ∧ Sources ∧ Sampler ∧ Separate

end Refine.Seed.Hash
