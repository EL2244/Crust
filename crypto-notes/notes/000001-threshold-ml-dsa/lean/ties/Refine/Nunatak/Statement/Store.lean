import Rust.NunatakStore.Funs
import Refine.Nunatak.Statement.Bodies
import Refine.Nunatak.Statement.Import
/-!
# The stored form of a share

The claims are on src/store.rs, with cSHAKE256 itself as the digest. Writes says which bytes Share::encode gives, Loads which strings
Share::decode takes, and Returns that a share that fits and is clean comes back as it was stored. Made and Finishes join these to key generation and import.
Moved says what the digest guards, short of a collision. It uses nothing of the hash but its length, and no claim prices a collision or
shows that two digests differ (tests/store.rs runs such cases).

The digest has no key, so a writer who forms it again can move pieces (Rewrites). A whole string of another party, key or run loads
too, as often as it is given. No claim says that the pieces or t0 fit the public key, or joins a load to a game. Reads says that each
of the eight calls named after a field gives that field. That code outside the crate cannot change a share rests on Rust's privacy and on a build without the feature cheat.
-/
noncomputable section
namespace Refine.Nunatak.Store
open Aeneas Aeneas.Std Result Common Rust Classical
open nunatak.keygen (Share)

/-- Each value in three bytes, low byte first. -/
def triples (l : List U32) : Bytes := l.flatMap fun v => le 3 v.val
/-- The k-th party other than p, in increasing order. -/
def other (p k : ℕ) : ℕ := if k < p then k else k + 1
/-- The pair key, the salt and the values of piece j. -/
def held (y : Share) (j : ℕ) : Bytes :=
  bytes (y.keys.val[j]!).val ++ bytes (y.salts.val[j]!).val ++ triples (y.s1.val[j]!).val ++ triples (y.s2.val[j]!).val
/-- The version, the number, pk, t0, the seal and the two held pieces. -/
def body (y : Share) : Bytes := [1, .ofNat 256 y.party.val] ++ bytes y.pk.val ++ triples y.t0.val ++ bytes y.seal.val ++
  held y (other y.party.val 0) ++ held y (other y.party.val 1)
def digest (b : Bytes) : Bytes := Mldsa.read (Fips204.Keccak.cshake256 (ascii "nunatak/stored-share") b) 0 32
def stored (y : Share) : Bytes := body y ++ digest (body y)

/-- n values below q. -/
def Values (n : ℕ) (l : List U32) : Prop := l.length = n ∧ ∀ v ∈ l, v.val < q
/-- The number is a party's, and pk, t0 and the two held pieces have their lengths and ranges. -/
def Fit (y : Share) : Prop := y.party.val ≤ 2 ∧ y.pk.val.length = 1952 ∧ Values 1536 y.t0.val ∧
  ∀ k < 2, Values 1280 (y.s1.val[other y.party.val k]!).val ∧ Values 1536 (y.s2.val[other y.party.val k]!).val
/-- The entries at the party's own place, which are not stored, are zeros or empty. -/
def Clean (y : Share) : Prop := let p := y.party.val
  (y.keys.val[p]!).val = .replicate 32 0#u8 ∧ (y.salts.val[p]!).val = .replicate 32 0#u8 ∧ (y.s1.val[p]!).val = [] ∧ (y.s2.val[p]!).val = []

/-- **Encode** returns, and gives the stored form exactly for a share that fits. -/
def Writes : Prop := ∀ y, nunatak.store.Share.encode y ⦃ r => r.map (bytes ·.val.val) = if Fit y then some (stored y) else none ⦄
/-- **Decode** returns on all bytes, and takes exactly the stored forms of shares that fit. Loaded is read as the share that it wraps. -/
def Loads : Prop := (∀ x : Slice U8, nunatak.store.Share.decode x ⦃ r => match r with
    | some y => Fit y ∧ Clean y ∧ stored y = bytes x.val
    | none => ∀ y, Fit y → stored y ≠ bytes x.val ⦄) ∧
  ∀ y, nunatak.store.Loaded.share y = ok y
/-- **A share that fits and is clean comes back as it was stored.** -/
def Returns : Prop := ∀ y (x : Slice U8), Fit y → Clean y → bytes x.val = stored y → nunatak.store.Share.decode x = ok (some y)
/-- **Moved fields need a collision.** If a string that ends in the digest of a share that fits and is clean loads, it loads as this share or names a collision.
The body of another share under this digest is refused if the two digests differ. -/
def Moved : Prop := ∀ y y' (x : Slice U8), Fit y → Clean y →
  ((bytes x.val).drop 23650 = digest (body y) → nunatak.store.Share.decode x = ok (some y') →
    y' = y ∨ (body y' ≠ body y ∧ digest (body y') = digest (body y))) ∧
  (Fit y' → bytes x.val = body y' ++ digest (body y) → digest (body y') ≠ digest (body y) → nunatak.store.Share.decode x = ok none)
/-- **A share from key generation or import fits.** It is clean if the key at its own place is zero, which IsShare leaves open. -/
def Made : Prop := ∀ H y st sh, Keygen.IsShare H y st sh → Fit y ∧ ((y.keys.val[y.party.val]!).val = .replicate 32 0#u8 → Clean y)
/-- **The share that finish gives fits and is clean**, in key generation and in an import. So it is stored and comes back. -/
def Finishes : Prop := Words64 → ∀ [nunatak.Ext] H, Keygen.Runs H → ∀ own x st incoming y,
  (Keygen.Holds H own x st ∨ ∃ K, Keygen.HoldsImport H own K x st) → nunatak.keygen.Keygen.finish x incoming = ok (.Ok y) → Fit y ∧ Clean y
/-- **Each call that reads a share** returns the field of its name. -/
def Reads : Prop := ∀ y : Share, nunatak.store.Share.party y = ok y.party ∧ nunatak.store.Share.keys y = ok y.keys ∧
  nunatak.store.Share.s1 y = ok y.s1 ∧ nunatak.store.Share.s2 y = ok y.s2 ∧ nunatak.store.Share.pk y = ok y.pk.deref ∧
  nunatak.store.Share.t0 y = ok y.t0.deref ∧ nunatak.store.Share.salts y = ok y.salts ∧ nunatak.store.Share.seal y = ok y.seal
def Claim : Prop := Writes ∧ Loads ∧ Returns ∧ Moved ∧ Made ∧ Finishes ∧ Reads

/-- The share with its two held pieces, but not their keys and salts, in each other's place. -/
def Swapped (y y' : Share) : Prop := let a := other y.party.val 0; let b := other y.party.val 1
  y'.party = y.party ∧ y'.keys = y.keys ∧ y'.salts = y.salts ∧ y'.pk = y.pk ∧ y'.t0 = y.t0 ∧ y'.seal = y.seal ∧
  y'.s1.val[a]! = y.s1.val[b]! ∧ y'.s1.val[b]! = y.s1.val[a]! ∧ y'.s2.val[a]! = y.s2.val[b]! ∧ y'.s2.val[b]! = y.s2.val[a]!
/-- **Witness and control.** At each number a share with two pieces that differ is stored and loads. The share with the pieces swapped
loads too, under its own digest. So no test but the digest refuses moved pieces, and a writer who forms it again passes. -/
def Rewrites : Prop := ∀ p ≤ 2, ∃ (y y' : Share) (s : zeroize.Zeroizing (alloc.vec.Vec U8)) (x' : Slice U8), y.party.val = p ∧ Swapped y y' ∧ y' ≠ y ∧
  nunatak.store.Share.encode y = ok (some s) ∧ nunatak.store.Share.decode s.val.deref = ok (some y) ∧
  (bytes x'.val).take 23650 = body y' ∧ nunatak.store.Share.decode x' = ok (some y')

end Refine.Nunatak.Store
