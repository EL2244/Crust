import Refine.FrazilRobust.Statement.Profile
import Refine.SeedEngineFirm.Statement.Claims
import Refine.SeedEngineFirm.Statement.Crew
import Rust.FrazilRobust.Funs.Holder
import Rust.FrazilRobust.Funs.Keygen
/-! # Holders, their keys for claims, and the start of a set-up and of key generation

Section 1 of specs/frazil-robust.md. The calls of the engine and of Frazil that start a set-up or a key generation are taken as
they return. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holders Holder)
open Refine.SeedEngineFirm (Board Pen IsRoster IsSigner IsCrew WellFormed byPair layerKey setKey)
open Fips204 (ml87 real)
open Refine.Mldsa (read used)

/-- The digest of the keys for claims, and that in the terms. -/
def claimsDigest (H : Holders) : Bytes := digest "frazil-robust/claims" (H.claims.val.flatMap fun k => le 4 k.val.length ++ bytes k.val)
def holdersDigest (H : Holders) : Bytes := digest "seed-engine/firm-holders" (bytes H.kems.val ++ claimsDigest H)
def contextOf (g : Group) : Bytes := text "frazil-robust/claim" ++ bytes g.setup.val
def boardOf (g : Group) (H : Holders) : Board := ⟨bytes g.kid.val, owned H.claims.val, contextOf g⟩
def Apart (keys : List Bytes) : Prop := keys.Nodup ∧ ∀ k ∈ keys, WellFormed k
/-- Under 2^50 bytes of keys. -/
def Few (keys : List (alloc.vec.Vec U8)) : Prop := (keys.map (·.val.length + 4)).sum < 2 ^ 50
/-- Group, terms and holders fit. -/
def Seated (g : Group) (t : Terms) (H : Holders) : Prop := Apart (owned H.claims.val) ∧ Robust g.profile ∧ Serves t g.profile ∧
  t.holders = g.holders ∧ H.claims.val.length = g.profile.n.val ∧ holdersDigest H = bytes g.holders.val
/-- The public key for claims of a seed stands at place j among n. -/
def keyOf (seed : Bytes) : Option Bytes := (Fips204.keyGen ml87 real used seed).map (·.1)
def Places (H : Holders) (n j : ℕ) (seed : Bytes) : Prop := H.claims.val.length = n ∧ j < n ∧ keyOf seed = (owned H.claims.val)[j]?
/-- The signer of a start, from the secret key sk of the seed and 64 fresh bytes. -/
def penOf (g : Group) (j : ℕ) (seed fresh sk : Bytes) : Pen :=
  let own := oracle "seed-engine/firm-own" (seed ++ digest "frazil-robust/start" (fresh ++ bytes g.kid.val))
  ⟨j, sk, contextOf g, (read own 0 32, read own 32 32), 0⟩
/-- Neither the fresh bytes nor their digest with the name of the key are all zero. -/
def NotZero (g : Group) (fresh : Bytes) : Prop := ∀ x ∈ [fresh, digest "frazil-robust/start" (fresh ++ bytes g.kid.val)], x ≠ List.replicate 64 0
/-- The layer keys of the holder of k. -/
def layersOf (k : Keys) (kid : Bytes) : List Bytes := byPair k (2 ^ k.terms.n.val - 1) fun B => layerKey kid B (setKey k kid B)
/-- The keys serve the share, and the holder has their layer keys and the table of the key. Signer, roster and crew go to calls of the engine. -/
structure FitHolder (h : Holder) : Prop where
  holds : Holds h.share h.keys
  layer : keyList h.layer.val = layersOf h.keys (bytes h.share.group.kid.val)
  table : HasTable h.table h.share.group

variable [X : Ext]
omit X in
/-- **Holders, rosters and signers.** -/
def Rosters : Prop := Words64 →
  (∀ seed : Array U8 32#usize, holder.key_for_claims seed ⦃ r => r.map (bytes ·.val) = keyOf (bytes seed.val) ⦄) ∧
  (∀ kems (keys : Slice (alloc.vec.Vec U8)), Holders.new kems keys ⦃ r => (r.isSome ↔ Apart (owned keys.val)) ∧
    ∀ H ∈ r, H.kems = kems ∧ H.claims.val = keys.val ⦄) ∧
  (∀ H, Few H.claims.val → Holders.digest H ⦃ r => bytes r.val = holdersDigest H ⦄ ∧ ∀ g t, holder.roster g t H ⦃ r =>
    if Seated g t H then ∃ x, r = .Ok x ∧ IsRoster x (boardOf g H) else r = .Err .Order ⦄) ∧
  ∀ g (j : Usize) (seed : Array U8 32#usize) (fresh : Array U8 64#usize), holder.signer g j seed fresh ⦃ r =>
    match Fips204.keyGen ml87 real used (bytes seed.val) with
    | some (pk, sk) => if NotZero g (bytes fresh.val) then
        ∃ s v, r = some (s, v) ∧ bytes v.val = pk ∧ IsSigner s (penOf g j.val (bytes seed.val) (bytes fresh.val) sk) else r = none
    | none => r = none ⦄

/-- **A set-up and a key generation start** only if the own key for claims stands at its place. The later calls of key generation are those of Frazil, and those
of a set-up have no claim here. -/
def Starts : Prop := Words64 → ∀ H (seed : Array U8 32#usize) fresh, Few H.claims.val →
  (∀ (t : Terms) (j : Usize) kems kem (d : Digest), bytes d.val = claimsDigest H → Holders.set_up H (t, j) kems (kem, seed) fresh =
    if (∃ p, Robust p ∧ Serves t p) ∧ Places H t.n.val j.val (bytes seed.val) then seed_engine.setup.Setup.firm t j (kems, d) kem fresh
    else .ok (.Err .Order)) ∧
  (∀ k : Keys, Holders.generate H k seed fresh =
    if bytes k.terms.holders.val = holdersDigest H ∧ Places H k.terms.n.val k.me.val (bytes seed.val) then
      frazil.keygen.Keygen.firm k fresh else .ok (.Err .Order)) ∧
  ∀ (G : keygen.Keygen) k b u, keygen.Keygen.step G k b = frazil.keygen.Keygen.step G k b ∧
    keygen.Keygen.waits_for_verdict G = frazil.keygen.Keygen.waits_for_verdict G ∧
    keygen.Keygen.finish G k b u = frazil.keygen.Keygen.finish G k b u

/-- **A holder's lasting state,** from a share that was made on these keys and fresh bytes that are not zero. -/
def NewHolders : Prop := ∀ aes, Sound aes →
  (∀ (h : Holder) rule, Holder.holds h rule ⦃ r => r = true ⦄ ∧ Holder.me h ⦃ r => r = h.keys.me ⦄ ∧ Holder.group h ⦃ r => r = h.share.group ⦄) ∧
  ∀ sh k (seed : Array U8 32#usize) H (fresh : Array U8 64#usize), Few H.claims.val → let g := sh.group
  (¬ Seated g k.terms H → Holder.new sh k (seed, H) fresh ⦃ r => r = .Err .Order ⦄) ∧
  (ShareOn Robust sh → Fit k → Seated g k.terms H → Holder.new sh k (seed, H) fresh ⦃ r =>
    match Fips204.keyGen ml87 real used (bytes seed.val) with
    | some (pk, sk) => if MadeOn sh k ∧ (owned H.claims.val)[k.me.val]? = some pk ∧ NotZero g (bytes fresh.val) then
        ∃ h, r = .Ok h ∧ h.share = sh ∧ h.keys = k ∧ h.without = (0#u64, 0#u64) ∧ FitHolder h ∧ IsRoster h.roster (boardOf g H) ∧
          IsSigner h.signer (penOf g k.me.val (bytes seed.val) (bytes fresh.val) sk) ∧ IsCrew k (bytes g.kid.val) (everyone g.profile) h.crew
      else r = .Err .Order
    | none => r = .Err .Order ⦄)

end Refine.FrazilRobust
