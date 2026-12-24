import Refine.SeedEngine.Statement.Plan
import RobustTools.Statement.Keys
import Refine.SeedEngineFirm.Statement.Pads
/-! # Keys of sets

The paragraph on keys of sets in section 2 of specs/exact-robust.md, and the layer keys of specs/frazil-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Classical
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)

/-- The terms have 3f + 1 holders and f + 1 slots, and P is a set of 2f + 1 or more of these holders. -/
def Staffed (t : keys.Terms) (P : ℕ) : Prop :=
  Valid t ∧ t.n.val = 3 * t.f.val + 1 ∧ t.slots.val = t.f.val + 1 ∧ P < 2 ^ t.n.val ∧ 2 * t.f.val < (members P).card
/-- The piece that the seed of U gives to the key of B. -/
def keyPiece (setup kid seed : Bytes) (U B : ℕ) : K :=
  kOf (read (prf seed "seed-engine/firm-key" (digest "seed-engine/firm-key-name" (setup ++ kid) ++ le 4 U ++ le 4 B)) 0 32)
/-- The sum of the pieces times w over the held sets that miss B. -/
def overMissing (k : keys.Keys) (kid : Bytes) (B : ℕ) (w : ℕ → K) : K :=
  ∑ i ∈ Finset.range k.sets.val.length with (nats k.sets.val)[i]! &&& B = 0,
    w (nats k.sets.val)[i]! * keyPiece (bytes k.«name».val) kid (keyList k.seeds)[i]! (nats k.sets.val)[i]! B
/-- k_B at a member of B, and a holder's point of it in slot 0. -/
def setKey (k : keys.Keys) (kid : Bytes) (B : ℕ) : Bytes := kBytes (overMissing k kid B fun _ => 1)
def keyPoint (k : keys.Keys) (kid : Bytes) (B : ℕ) : K := overMissing k kid B fun U => phi (pointE (degreeOf k.terms)) 0 U k.me.val
/-- The sets with a key for covers among the preparers P: those of the engine for as many holders, read as ranks. -/
def crewSets (t : keys.Terms) (P : ℕ) : List ℕ :=
  let M := (members P).card
  if Staffed t P then (covers { t with n := ⟨.ofNat _ M⟩, slots := ⟨.ofNat _ (M - 2 * t.f.val)⟩ }).map fun B =>
    ∑ r ∈ members B, 2 ^ (listed P)[r]! else []
/-- A list with one key for each holder l in P but this one, from the pair of both, and zeros at the other places. -/
def byPair (k : keys.Keys) (P : ℕ) (key : ℕ → Bytes) : List Bytes := (List.range k.terms.n.val).map fun l =>
  if P.testBit l ∧ l ≠ k.me.val then key (2 ^ k.me.val + 2 ^ l) else List.replicate 32 0
/-- The layer key of a pair, from the key of the pair. -/
def layerKey (kid : Bytes) (pair : ℕ) (key : Bytes) : Bytes := short key "seed-engine/firm-layer" (kid ++ le 4 pair)

/-- c holds the keys of the holder of k among the preparers P. -/
structure IsCrew (k : keys.Keys) (kid : Bytes) (P : ℕ) (c : firm.crew.Crew) : Prop where
  names : c.preparers.val = P ∧ bytes c.kid.val = kid ∧ c.setup = k.«name» ∧ c.me = k.me
  pairs : keyList c.pairs = byPair k P (setKey k kid)
  sets : nats c.sets.val = (crewSets k.terms P).filter (·.testBit k.me.val)
  covers : keyList c.covers = (nats c.sets.val).map (setKey k kid)
/-- The sets whose keys a crew holds. -/
def InCrew (k : keys.Keys) (P B : ℕ) : Prop :=
  (∃ l ≠ k.me.val, P.testBit l ∧ B = 2 ^ k.me.val + 2 ^ l) ∨ B ∈ crewSets k.terms P ∧ B.testBit k.me.val

/-- admits and covers return on all terms and sets. -/
def Crews : Prop := Words64 → ∀ (t : keys.Terms) (P : U32), firm.crew.admits t P ⦃ r => (r = true ↔ Staffed t P.val) ⦄ ∧
  firm.crew.covers t P ⦃ r => nats r.val = crewSets t P.val ⦄

/-- **A crew holds these keys.** new refuses other terms, a set without this holder and keys on a family. -/
def Crewed : Prop := Words64 →
  (∀ k (kid : Array U8 64#usize) (P : U32), k.me.val < 32 → (k.tag.digest.val = [] → Seeded k) → firm.crew.Crew.new k kid P ⦃ r =>
    if Staffed k.terms P.val ∧ P.val.testBit k.me.val ∧ k.tag.digest.val = [] then ∃ c, r = .Ok c ∧ IsCrew k (bytes kid.val) P.val c else r = .Err .Order ⦄) ∧
  (∀ (c : firm.crew.Crew) (k : keys.Keys), firm.crew.Crew.fits c k ⦃ r => (r = true ↔ c.setup = k.«name» ∧ c.me = k.me) ⦄ ∧
    firm.crew.Crew.Insts.CoreCloneClone.clone c ⦃ r => r = c ⦄) ∧
  ∀ k kid P c (B : U32), Seeded k → Staffed k.terms P → IsCrew k kid P c →
    firm.crew.Crew.of c B ⦃ r => r.map (bytes ·.val) = if InCrew k P B.val then some (setKey k kid B.val) else none ⦄

/-- Points of keys, the bytes of an element, and layer keys. -/
def KeyCalls : Prop := Words64 → (∀ x : k.K, firm.crew.key x ⦃ r => bytes r.val = kBytes (elK x) ⦄) ∧
  (∀ (kid : Array U8 64#usize) (B : U32) (key : Array U8 32#usize),
    firm.crew.layer kid B key ⦃ r => bytes r.val = layerKey (bytes kid.val) B.val (bytes key.val) ⦄) ∧
  ∀ k (kid : Array U8 64#usize), Seeded k → (∀ B, firm.crew.point k kid B ⦃ r => elK r = keyPoint k (bytes kid.val) B.val ⦄) ∧
    firm.crew.layers k kid ⦃ r => keyList r.val =
      byPair k (2 ^ k.terms.n.val - 1) fun B => layerKey (bytes kid.val) B (setKey k (bytes kid.val) B) ⦄

/-- **These are the keys and points of the model,** for seeds given by a function of the set. -/
def KeysJoined : Prop := ∀ (k : keys.Keys) (kid : Bytes) (seed : ℕ → Bytes), Seeded k → keyList k.seeds = (nats k.sets.val).map seed →
  ∀ (π : SeedEngine.Points (Fin k.terms.n.val) K), (∀ j, π.x j = pointE (degreeOf k.terms) j) →
  ∀ B < 2 ^ k.terms.n.val, ∀ j : Fin k.terms.n.val, j.val = k.me.val →
    let p : SeedEngine.Sets (Fin k.terms.n.val) k.terms.f.val → K := fun U =>
      let V := ∑ l ∈ U.1, 2 ^ l.val; keyPiece (bytes k.«name».val) kid (seed V) V B
    keyPoint k kid B = RobustTools.keyPoint π 0 (among _ B) p j ∧
      (B.testBit j → setKey k kid B = kBytes (RobustTools.key (among _ B) p))

end Refine.SeedEngineFirm
