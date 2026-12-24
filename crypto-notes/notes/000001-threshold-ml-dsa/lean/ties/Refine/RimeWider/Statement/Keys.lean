import Refine.RimeWider.Statement.Coordinator
/-! # Key generation, the dealer and Load (section 6)

Rounds are numbered from 1. -/
noncomputable section
namespace Refine.RimeWider
open Classical Finset Common
open Rust (le)
open Fips204 (part)
open AllLive.Tie (unpackAt)
open Rime (ascii xorBytes)
variable (φ : Fns)

/-! ## Enrolments and descriptions -/
def identitySeed (seed : Bytes) : Bytes := φ.H "sub-seed" [seed, ascii "identity"] 32
def kemSeed (seed : Bytes) : Bytes := φ.H "sub-seed-64" [seed, ascii "kem"]
def enrol (seed : Bytes) : Bytes := φ.identity (identitySeed φ seed) ++ φ.ek (kemSeed φ seed)
/-- Two enrolments have one identity key or one encapsulation key. -/
def Alike (e e' : Bytes) : Prop := e.take 2592 = e'.take 2592 ∨ e.drop 2592 = e'.drop 2592
/-- A description or a record under the name and the digest of ρ. -/
def relabel (ρ : Row) (b : Bytes) : Bytes := ρ.title ++ ρ.digest φ ++ b.drop 69
/-- The row and the bytes with no mark, and whether the key takes bound sessions. -/
structure Description where (ρ : Row) (bytes : Bytes) (bound : Bool)
namespace Description
variable (d : Description)
def enrolment (j : ℕ) : Bytes := part d.bytes (69 + 4160 * (j - 1)) 4160
/-- (V1) but for the own enrolment. The first party with an invalid key or a repeat decides. -/
def read (b : Bytes) : Except Why Description := do
  need (69 ≤ b.length) .malformed
  let ρ ← must .malformed (Row.named (b.take 5)); let d : Description := ⟨ρ, b, false⟩
  need (part b 5 64 = ρ.digest φ) .refused
  need (b.length = 69 + 4160 * ρ.N) .malformed
  ρ.parties.forM fun j => do
    need (φ.valid ((d.enrolment j).drop 2592)) (.party j)
    need (∀ l ∈ Ico 1 j, ¬ Alike (d.enrolment j) (d.enrolment l)) .nobody
  pure d
/-- The row that the description and the record name. -/
def row : Row := if d.bound then d.ρ.mark else d.ρ
def did : Bytes := φ.H "description-for-pads" [if d.bound then relabel φ d.row d.bytes else d.bytes]
/-- Signed(r, j, body), under the view before round r or kid. -/
def signed (under : Bytes) (r j : ℕ) (body : Bytes) : Bytes := φ.H "entry" [d.did φ, under, le 1 r, le 2 j, body]
def Verifies (under : Bytes) (r j : ℕ) (body sig : Bytes) : Prop :=
  φ.verify ((d.enrolment j).take 2592) (ascii "rime-wider/keygen") (d.signed φ under r j body) sig
def kid (view₁ : Bytes) (g : Group) : Bytes := φ.H "key-identifier" [d.did φ, view₁, g.pk.take 32, g.gid φ]
/-- CheckRecord on a description that was read. It reads the record on the row of the description. -/
def check (record certificate : Bytes) : Except Why Group := do
  Group.comesFrom φ d.row record (d.did φ)
  need (certificate.length = 64 + 4627 * d.ρ.N) .refused
  need (∀ j ∈ d.ρ.parties, d.Verifies φ (d.kid φ (certificate.take 64) ⟨d.row, record⟩) 8 j []
    (part certificate (64 + 4627 * (j - 1)) 4627)) .refused
  Group.on φ d.row record
end Description
def describe (ρ : Row) (e : List Bytes) : Except Why Bytes := do
  need (e.length = ρ.N) .refused
  blame ρ.parties (e[· - 1]!.length = 4160)
  pure (← Description.read φ (ρ.title ++ ρ.digest φ ++ e.flatten)).bytes
def checkRecord (description record certificate : Bytes) : Except Why Group := do
  (← Description.read φ description).check φ record certificate

/-! ## The lengths of entries -/
namespace Row
variable (ρ : Row)
/-- Party i deals the piece at place m: it is the least holder. -/
def Deals (i m : ℕ) : Prop := (members (ρ.holders φ)[m]!).head? = some i
/-- The places of the pieces that i deals to l, and the number of seeds that j sends to the parties below l. -/
def dealt (i l : ℕ) : List ℕ := (ρ.held φ l).filter fun m => l ≠ i ∧ ρ.Deals φ i m
def sent (j l : ℕ) : ℕ := ((List.range' 1 (l - 1)).map fun l' => (ρ.dealt φ j l').length).sum
def bodyLen (r j : ℕ) : ℕ :=
  match r with
  | 1 => 64 + 1568 * (ρ.N - 1) | 2 => 32 * ρ.sent φ j (ρ.N + 1) | 3 => 64 * (ρ.held φ j).length | 4 => 32
  | 5 => 64 + 352 * ρ.grid + 4416 | 7 => 32 | _ => 0
/-- The place of the entry of party j in a reply of round r. -/
def entryAt (r j : ℕ) : ℕ := ((List.range' 1 (j - 1)).map (ρ.bodyLen φ r · + 4627)).sum
end Row

/-! ## A party's run -/
/-- The replies of the closed rounds, the own shared keys by party and from round 2 on the pair keys, the seeds by place, the
last body, and after round 7 the loaded party. -/
structure Run where
  (d : Description) (seed : Bytes) (i : ℕ) (run : Bytes) (replies : List Bytes) (pair seeds : ℕ → Bytes) (mine : Bytes)
  (signer : Option Signer)
/-- The next entry, or the party with its record and certificate. -/
inductive Next | send (u : Run) (message : Bytes) | done (a : Signer) (record certificate : Bytes)
namespace Run
variable (u : Run)
/-- The round whose reply is due. -/
def round : ℕ := u.replies.length + 1
def view : ℕ → Bytes
  | 0 => u.d.did φ
  | r + 1 => φ.H "view" [view r, le 1 (r + 1), u.replies[r]!]
/-- The body of party j's entry of a closed round r. -/
def body (r j : ℕ) : Bytes := part u.replies[r - 1]! (u.d.ρ.entryAt φ r j) (u.d.ρ.bodyLen φ r j)
def draw (title : String) (x : ℕ) : Bytes := φ.H "draw" [u.run, ascii title, le 8 x] 32
/-- A draw that reads a digest. -/
def drawOn (title : String) (x : Bytes) : Bytes := φ.H "draw" [u.run, ascii title, x] 32
def others : List ℕ := u.d.ρ.parties.erase u.i
def held : List ℕ := u.d.ρ.held φ u.i
/-- The salt, then rho. -/
def toss : Bytes := φ.H "salt" [u.d.did φ, u.view φ 1, u.d.ρ.parties.flatMap (u.body φ 4)] 96
def salt : Bytes := (u.toss φ).take 64
def rho : Bytes := (u.toss φ).drop 64
/-- The own seed sd, and the pad of party j under a seed. -/
def sd : Bytes := u.drawOn φ "commit-fresh" (u.view φ 4)
def pad (j : ℕ) (sd : Bytes) : Bytes := φ.H "contribution-pad" [u.d.did φ, u.view φ 4, le 2 j, sd] (352 * u.d.ρ.grid + 4416)
/-- The opening of party j: its padded values of round 5 with the pad of its seed of round 7 taken off, then this seed. -/
def opening (j : ℕ) : Bytes := xorBytes ((u.body φ 5 j).drop 64) (u.pad φ j (u.body φ 7 j)) ++ u.body φ 7 j
/-- Steps 21 and 22. -/
def record : Bytes :=
  let ρ := u.d.ρ; let e := ρ.parties.map (u.opening φ)
  let phi (p : ℕ) := (e.map (unpackAt · 0 ρ.grid p)).sum % 2 ^ ρ.grid
  let t := (e.map (unpackQ 6 · (352 * ρ.grid) 23)).sum - (2 ^ ρ.grid : Fq)⁻¹ • image (φ.mat (u.rho φ)) (pairOf (phi ·))
  RimeWider.record φ u.d.row (u.rho φ) t phi (u.salt φ) (u.d.did φ) (e.flatMap (φ.H "opening" [·]))
/-- What the entries of the round that is due are signed under. -/
def under : Bytes := if u.round = 8 then u.d.kid φ (u.view φ 1) ⟨u.d.ρ, u.record φ⟩ else u.view φ (u.round - 1)
def entry (body : Bytes) : Except Why (Run × Bytes) := do
  let msg := u.d.signed φ (u.under φ) u.round u.i body
  let sig ← must .nobody (φ.sign (identitySeed φ u.seed) (ascii "rime-wider/keygen") msg (u.drawOn φ "sig" msg))
  pure ({ u with mine := body }, body ++ sig)
/-- Round 1 on a description that was read. -/
def begin (d : Description) (seed : Bytes) (i : ℕ) (fresh : Bytes) : Except Why (Run × Bytes) := do
  need (i ∈ d.ρ.parties ∧ d.enrolment i = enrol φ seed) .refused
  let u : Run := ⟨d, seed, i, φ.H "run" [seed, d.did φ, fresh], [], default, default, [], none⟩
  let sent (j : ℕ) := φ.enc ((d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)
  let cts := u.others.flatMap (sent · |>.1)
  entry φ { u with pair := (sent · |>.2), seeds := u.draw φ "seed" }
    (φ.H "coin-commitment" [d.did φ, le 2 i, cts, u.draw φ "coin" 0] ++ cts)
def start (seed : Bytes) (i : ℕ) (description fresh : Bytes) : Except Why (Run × Bytes) := do
  begin φ (← Description.read φ description) seed i fresh
def sealed (l m : ℕ) (x : Bytes) : Bytes := xorBytes (φ.H "seal" [u.pair l, le 8 m] 32) x
/-- Steps 6 and 7. -/
def second : Run × Bytes :=
  let key (j : ℕ) := let ours := u.pair j
    let theirs := φ.dec (kemSeed φ u.seed) (part (u.body φ 1 j) (64 + 1568 * (u.d.ρ.parties.erase j).idxOf u.i) 1568)
    φ.H "pair" ([u.d.did φ, u.view φ 1, le 2 (min u.i j), le 2 (max u.i j)] ++ if u.i < j then [ours, theirs] else [theirs, ours]) 32
  let u := { u with pair := key }
  (u, u.others.flatMap fun l => (u.d.ρ.dealt φ u.i l).flatMap fun m => u.sealed φ l m (u.seeds m))
/-- Steps 8 and 9. -/
def third : Run × Bytes :=
  let ρ := u.d.ρ
  let seed (m : ℕ) := let j := (members (ρ.holders φ)[m]!).head!
    if j = u.i then u.seeds m else u.sealed φ j m (part (u.body φ 2 j) (32 * (ρ.sent φ j u.i + (ρ.dealt φ j u.i).idxOf m)) 32)
  ({ u with seeds := seed }, (u.held φ).flatMap fun m => φ.H "seed-digest" [u.d.did φ, u.view φ 1, le 8 m, seed m])
/-- (V3) -/
def Agrees : Prop := let listed (l m : ℕ) := part (u.body φ 3 l) (64 * (u.d.ρ.held φ l).idxOf m) 64
  ∀ m ∈ u.held φ, ∀ l ∈ (u.d.ρ.holders φ)[m]!, listed l m = listed u.i m
/-- Steps 12 to 17. -/
def fifth : Except Why (Run × Bytes) := do
  let ρ := u.d.ρ; let did := u.d.did φ
  blame ρ.parties fun j => φ.H "coin-commitment" [did, le 2 j, (u.body φ 1 j).drop 64, u.body φ 4 j] = (u.body φ 1 j).take 64
  let dealt := (u.held φ).filter (ρ.Deals φ u.i)
  let x ← must .nobody (every dealt fun m => piece φ ρ (u.seeds m) (u.salt φ) m)
  let σ := (dealt.map x).sum
  let mk (j : ℕ) := φ.H "keygen-mask" [u.pair j, u.salt φ] (2 * 2816 + 10 * 1536); let sign (j : ℕ) : ℤ := if u.i < j then 1 else -1
  let frac (p : ℕ) := ((AllLive.coef σ p + (u.others.map fun j => sign j * num (mk j) (2 * p) 2).sum) % 2 ^ ρ.grid).toNat
  let img := (2 ^ ρ.grid : Fq)⁻¹ • image (φ.mat (u.rho φ)) σ + (u.others.map fun j => sign j • tens 6 (mk j) 5632).sum
  pure (u, φ.H "contribution" [did, u.view φ 4, le 2 u.i, u.sd φ] ++
    xorBytes (packed ρ.grid 11 frac ++ packed 23 6 (RimeWider.entry img)) (u.pad φ u.i (u.sd φ)))
/-- (V5) for party j. -/
def Opens (j : ℕ) : Prop := φ.H "contribution" [u.d.did φ, u.view φ 4, le 2 j, u.body φ 7 j] = (u.body φ 5 j).take 64 ∧
  ∀ p < 1536, unpackAt (u.opening φ j) (352 * u.d.ρ.grid) 23 p < q
/-- Steps 20 to 23. -/
def eighth : Except Why (Run × Bytes) := do
  blame u.d.ρ.parties (u.Opens φ)
  let a ← assemble φ (← Group.on φ u.d.row (u.record φ)) u.i ((u.held φ).flatMap u.seeds)
  pure ({ u with signer := some a }, [])
/-- A host reaches this step through Run.onReply alone, where a failure of the first three tests names nobody. -/
def reply (b : Bytes) : Except Why Next := do
  let ρ := u.d.ρ; let r := u.round; let w := { u with replies := u.replies ++ [b] }
  need (b.length = ρ.entryAt φ r (ρ.N + 1)) .malformed
  need (w.body φ r u.i = u.mine) .coordinator
  blame ρ.parties fun j => u.d.Verifies φ (u.under φ) r j (w.body φ r j) (part b (ρ.entryAt φ r j + ρ.bodyLen φ r j) 4627)
  if r = 8 then return .done (← must .refused u.signer) (u.record φ) (u.view φ 1 ++ b)
  let (w, body) ← match r with
    | 1 => pure (w.second φ)
    | 2 => pure (w.third φ)
    | 3 => do need (w.Agrees φ) .nobody; pure (w, w.draw φ "coin" 0)
    | 4 => w.fifth φ
    | 5 => pure (w, [])
    | 6 => pure (w, w.sd φ)
    | _ => w.eighth φ
  let (w, message) ← w.entry φ body; pure (.send w message)
end Run

/-! ## The relay -/
/-- The relay, with its replies of the closed rounds. -/
structure Relay where (d : Description) (replies : List Bytes)
namespace Relay
variable (t : Relay)
/-- What each party sees of the run: rounds, views, bodies and the record read the description and the replies alone. -/
def seen : Run := ⟨t.d, [], 0, [], t.replies, default, default, [], none⟩
/-- The entry e has the length and the signature of party j in the round that is due. -/
def Takes (j : ℕ) (e : Bytes) : Prop := let u := t.seen; let n := t.d.ρ.bodyLen φ u.round j
  j ∈ t.d.ρ.parties ∧ u.round ≤ 8 ∧ e.length = n + 4627 ∧ t.d.Verifies φ (u.under φ) u.round j (e.take n) (e.drop n)
/-- It gives all entries as the reply to each party. An entry that it does not take names nobody, and in round 7 it tests (V5). -/
def step (v : List Bytes) : Except Why (Bytes × Relay) := do
  let ρ := t.d.ρ; let t' := { t with replies := t.replies ++ [v.flatten] }
  need (v.length = ρ.N ∧ t.seen.round ≤ 8) .refused
  need (∀ j ∈ ρ.parties, t.Takes φ j v[j - 1]!) .nobody
  blame ρ.parties fun j => t.seen.round = 7 → t'.seen.Opens φ j
  pure (v.flatten, t')
end Relay

/-! ## The dealer, and Load from a parcel -/
def origin (e : List Bytes) : Bytes := φ.H "enrolments" [e.flatten]
/-- Deal: the record, and the parcels with their seals. -/
def deal (ρ : Row) (e : List Bytes) (bytes : Bytes) : Except Why (Bytes × List Bytes) := do
  need (e.length = ρ.N) .refused
  blame ρ.parties fun j => e[j - 1]!.length = 4160 ∧ φ.valid (e[j - 1]!.drop 2592)
  need (e.Pairwise (¬ Alike · ·)) .nobody
  let dk := φ.H "deal-key" [bytes, ρ.digest φ, origin φ e]
  let D (purpose x size : ℕ) := φ.H "deal" [dk, le 1 purpose, le 8 x] size
  let salt := D 4 0 64; let rho := D 0 0 32; let places := List.range (ρ.holders φ).length
  let x ← must .nobody (every places fun m => piece φ ρ (D 1 m 32) salt m)
  let σ := (places.map x).sum
  let made := record φ ρ rho (image (φ.mat rho) (onEach (· / 2 ^ ρ.grid) σ))
    (fun p => (AllLive.coef σ p % 2 ^ ρ.grid).toNat) salt (origin φ e)
  let y (i : ℕ) := φ.enc (e[i - 1]!.drop 2592) (D 3 i 32)
  let parcel (i : ℕ) := let held := (ρ.held φ i).flatMap (D 1 · 32)
    (y i).1 ++ xorBytes (held ++ φ.H "seeds" [φ.H "head" [made []], le 2 i, held]) (φ.H "parcel-pad" [(y i).2] (held.length + 64))
  let whole := made (ρ.parties.flatMap fun i => φ.H "parcel" [parcel i])
  pure (whole, ρ.parties.map fun i => parcel i ++ φ.H "record-tag" [(y i).2, le 2 i, φ.H "group" [whole]] 32)
/-- The seeds that a parcel carries. Its last 32 bytes are the seal. -/
def unwrap (g : Group) (seed : Bytes) (i : ℕ) (parcel : Bytes) : Except Why Bytes := do
  let n := 32 * (g.ρ.held φ i).length
  need (parcel.length = 1568 + n + 64 + 32) .malformed
  need (g.digest i = φ.H "parcel" [parcel.take (1568 + n + 64)]) .coordinator
  let ss := φ.dec (kemSeed φ seed) (parcel.take 1568)
  let x := xorBytes (φ.H "parcel-pad" [ss] (n + 64)) (part parcel 1568 (n + 64))
  need (φ.H "seeds" [g.head φ, le 2 i, x.take n] = x.drop n) .nobody
  need (φ.H "record-tag" [ss, le 2 i, g.gid φ] 32 = parcel.drop (1568 + n + 64)) .coordinator
  pure (x.take n)
/-- The group of a dealt record, on the row and the enrolments that the party trusts. -/
def trusted (ρ : Row) (record : Bytes) (e : List Bytes) : Except Why Group := do
  need (e.length = ρ.N ∧ ∀ x ∈ e, x.length = 4160) .refused
  Group.comesFrom φ ρ record (origin φ e)
  Group.on φ ρ record
def load (ρ : Row) (seed : Bytes) (i : ℕ) (record : Bytes) (e : List Bytes) (parcel : Bytes) : Except Why Signer := do
  let g ← trusted φ ρ record e
  need (i ∈ ρ.parties) .refused
  assemble φ g i (← unwrap φ g seed i parcel)
end Refine.RimeWider
