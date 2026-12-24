import Refine.LargeEngine.Statement.Plan
import Refine.SeedEngine.Statement.Setup
import Rust.LargeEngineKeys.Funs.Keys
/-! # Keys, salts and requests

Sections 1, 6 and 7 of specs/large-engine.md. The specification reads the fields of keys, salts and requests as numbers and bytes. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open large_engine.keys (Salt Request)

abbrev Digest := Array U8 64#usize
/-- The group of a < b and j, with rising members. -/
def triple3 (a b j : ℕ) : List ℕ := [min a j, a + b + j - min a j - max b j, max b j]
/-- The groups with holder j, by the greater and then the lesser of the two others. -/
def groupsOf (n j : ℕ) : List (List ℕ) := (others n j).flatMap fun b => (others b j).map fun a => triple3 a b j
/-- Keys in shape: one for each holder, and one for each group or none. The numbers of a part end in zeros. -/
structure Fit (k : Keys) : Prop where
  terms : Valid k.terms
  me : k.me.val < k.terms.n.val
  pairs : k.pairs.val.length = k.terms.n.val
  groups : k.groups.val = [] ∨ k.groups.val.length = (groupsOf k.terms.n.val k.me.val).length
  tail : Whole k.terms ∨ ∀ i < 256, k.terms.n.val ≤ i → numberAt k.terms i = 0
/-- The key with the holder of rank l, and the key of the group G. -/
def pairAt (k : Keys) (l : ℕ) : Bytes := (keyList k.pairs).getD l []
def groupAt (k : Keys) (G : List ℕ) : Bytes := (keyList k.groups).getD ((groupsOf k.terms.n.val k.me.val).idxOf G) []
/-- The numbers of both ends of a pair, the lower one first. -/
def both (t : Terms) (a b : ℕ) : Bytes := ends t (min a b) (max a b)
/-- The stored form. -/
def storedKeys (k : Keys) : Bytes := ended "large-engine/keys"
  (termBytes k.terms ++ le 1 k.me.val ++ bytes k.«name».val ++ bytes k.holders.val ++ (keyList k.pairs).flatten ++ (keyList k.groups).flatten)
/-- The string whose digest a run keeps of its keys. -/
def keptKeys (k : Keys) : Bytes := termBytes k.terms ++ le 1 k.me.val ++ bytes k.«name».val ++ (keyList k.pairs).flatten
/-- t is a part of the whole list T. -/
structure PartOf (T t : Terms) : Prop where
  valid : Whole T ∧ Valid T ∧ Valid t
  same : t.f = T.f ∧ t.base = T.base
  inside : ∀ i < t.n.val, numberAt t i < T.n.val
  rest : ∀ i < 256, t.n.val ≤ i → numberAt t i = if t.n = T.n ∧ t.slots = T.slots then i else 0
/-- k' holds the keys of k toward the members of the part t, by rank. -/
structure Among (k : Keys) (t : Terms) (k' : Keys) : Prop where
  fit : Fit k'
  names : k'.terms = t ∧ numberAt t k'.me.val = k.me.val ∧ k'.«name» = k.«name» ∧ k'.holders = k.holders
  pairs : keyList k'.pairs = (List.range t.n.val).map fun i => pairAt k (numberAt t i)
  groups : keyList k'.groups =
    if k.groups.val = [] then [] else (groupsOf t.n.val k'.me.val).map fun G => groupAt k (G.map (numberAt t))
/-- The layer keys, with zeros at the own place. -/
def layerKeys (k : Keys) (kid : Bytes) : List Bytes := (List.range k.terms.n.val).map fun l =>
  if l = k.me.val then zeros 32 else short (pairAt k l) "large-engine/layer" (bytes k.«name».val ++ kid ++ both k.terms k.me.val l)
/-- All bytes are zero. -/
def Unfilled (b : Bytes) : Prop := ∀ x ∈ b, x = 0
def saltFor (k : Keys) (kid fresh : Bytes) : Bytes :=
  digest "large-engine/salt" (fresh ++ kid ++ bytes k.«name».val ++ le 1 (numberAt k.terms k.me.val))
def digests (v : alloc.vec.Vec Digest) : List Bytes := v.val.map fun a => bytes a.val
def requestBytes (r : Request) : Bytes :=
  bytes r.kid.val ++ bytes r.setup.val ++ le 4 r.body.val.length ++ bytes r.body.val ++ (digests r.salts).flatten
/-- The name rid of a batch. -/
def ridOf (r : Request) (P : program.Plan) : Bytes := digest "large-engine/name" (planDigest P ++ requestBytes r)

/-- **Groups.** -/
def Grouped : Prop := Words64 → ∀ n j : Usize, 2 ≤ n.val → n.val ≤ 256 → j.val < n.val →
  groups.of n j ⦃ r => r.val.map (fun g => nats g.val) = groupsOf n.val j.val ∧ 2 * r.val.length = (n.val - 1) * (n.val - 2) ⦄

/-- **Stored keys.** decode returns on all bytes, with the one value on a whole list that has these bytes, or it refuses. -/
def Stored : Prop := Words64 →
  (∀ k, Keys.impl.terms k = .ok k.terms ∧ Keys.impl.me k = .ok k.me ∧ Keys.impl.name k = .ok k.«name» ∧ Keys.impl.holders k = .ok k.holders ∧
    keys.Keys.Insts.CoreCloneClone.clone k = .ok k ∧ Keys.has_groups k ⦃ r => (r = true ↔ k.groups.val ≠ []) ⦄ ∧
    (Fit k → Keys.encode k ⦃ r => bytes r.val.val = storedKeys k ⦄)) ∧
  (∀ k k', Fit k → Fit k' → Whole k.terms → Whole k'.terms → storedKeys k = storedKeys k' → k = k') ∧
  ∀ b : Slice U8, Keys.decode b ⦃ r => match r with
    | .Ok k => Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ k, Fit k ∧ Whole k.terms ∧ storedKeys k = bytes b.val ⦄

/-- **The string whose digest a run keeps fixes terms and rank.** -/
def Kept : Prop := ∀ k k', Fit k → Fit k' → keptKeys k = keptKeys k' → k.terms = k'.terms ∧ k.me = k'.me

/-- **Keys on a part, layer keys and salts.** A salt on bytes that are all zero does not hold the name of its keys, so that Names fails on them. -/
def Derives : Prop := Words64 → ∀ k, Fit k →
  (∀ t : Terms, t.base.val < 2 ^ 63 → t.n.val < 2 ^ 32 → Keys.among k t ⦃ r => match r with
    | some k' => PartOf k.terms t ∧ Among k t k'
    | none => ¬ (PartOf k.terms t ∧ ∃ i < t.n.val, numberAt t i = k.me.val) ⦄) ∧
  ∀ kid : Digest, Keys.layer k kid ⦃ r => keyList r.val = layerKeys k (bytes kid.val) ⦄ ∧ ∀ fresh : Digest,
    Salt.draw k kid fresh ⦃ s => s.kid = kid ∧ (s.setup = k.«name» ↔ ¬ Unfilled (bytes fresh.val)) ∧ bytes s.bytes.val = saltFor k (bytes kid.val) (bytes fresh.val) ∧
      Salt.impl.bytes s = .ok s.bytes ⦄

/-- **Requests.** decode returns on all bytes, with the one request for n holders that has these bytes, or it refuses. -/
def Requests : Prop := Words64 →
  (∀ r : Request, r.body.val.length < 2 ^ 56 → r.salts.val.length < 2 ^ 50 → Request.encode r ⦃ b => bytes b.val = requestBytes r ⦄ ∧
    ∀ P, Formed P → Request.name r P ⦃ d => bytes d.val = ridOf r P ⦄) ∧
  (∀ r r' : Request, r.body.val.length < 2 ^ 32 → r'.body.val.length < 2 ^ 32 → requestBytes r = requestBytes r' → r = r') ∧
  ∀ (b : Slice U8) (n : Usize), n.val < 2 ^ 50 → Request.decode b n ⦃ r => match r with
    | .Ok r => r.salts.val.length = n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ r : Request, r.salts.val.length = n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val ⦄

end Refine.LargeEngine
