import Refine.RimeEarned.Statement.Groups
/-! # The deal of a key on small groups (section 7, on section 4 of specs/glaze-groups.md) -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Finset Rust Fips204 RimeCapped
open Rime (ascii xorBytes)
variable (φ : Fns)

/-! ## What a deal shares with a run -/
/-- Part, on 64 secret bytes. -/
def Seeds.part (k : Seeds) (secret : Bytes) : Option (ℕ → ℤ) := do
  let psi ← sample k.ρ (8192 * m k.ρ ^ 2, 8192 * m k.ρ ^ 2) (Hx "centre" [k.salt, le 8 (2 ^ k.i), secret])
  let own ← k.copy (2 ^ k.i) (2 ^ k.i)
  pure fun p => (own p + psi p + 16 * m k.ρ) / (32 * m k.ρ)
/-- The image of s under rho, with values from 0 on and below q. -/
def image (ρ : Row) (rho : Bytes) (s : ℕ → ℤ) : Except Why (ℕ → ℤ) := do
  let A : Matrix ρ.P ← must .nobody (expandA ρ.P real Mldsa.used rho)
  pure fun p => entries (add (A.times s) (modq (polys ρ.k fun p => s (256 * ρ.l + p)))) p
/-- The place at which both keys of a seed stand. A seed with no keys or no place is a fault. -/
def Description.partyOf (d : Description) (seed : Bytes) : Except Why ℕ := do
  let e ← must .fault (enrol φ seed).toOption; must .fault ((List.range d.ρ.N).find? (d.both · = e))
/-- The store of the party of k under a record, on its pair keys by the other party, its seeds, its share and Drawn. -/
def Record.write (x : Record) (k : Seeds) (pair : ℕ → Bytes) (share : ℕ → ℤ) (drawn : Bytes) : Bytes :=
  let body := ((List.range k.ρ.N).erase k.i).flatMap pair ++ k.own ++ (holding k.ρ (2 ^ k.i)).flatMap k.shared ++
    packed 20 k.ρ.l share ++ drawn
  body ++ x.tag k.i body ++ x.label k.i

/-! ## The draws of a deal -/
def draw (key : Bytes) (a G n : ℕ) : Bytes := first (Hx "deal-draw" [key, le 1 a, le 4 G]) n
/-- Word w of 8 bytes of a stream. It is good if it lies below the last multiple of p'. -/
def word (f : ℕ → Fin 256) (w : ℕ) : ℕ := number ((List.range 8).map fun j => f (8 * w + j))
def Good (f : ℕ → Fin 256) (w : ℕ) : Prop := word f w < 2 ^ 64 / prime * prime
/-- Value number n of below(p'), and the premise that the stream holds n good words. -/
def below (f : ℕ → Fin 256) (n : ℕ) : ZMod prime := word f (Nat.nth (Good f) n)
def Enough (f : ℕ → Fin 256) (n : ℕ) : Prop := ∃ w, n ≤ Nat.count (Good f) w
section
variable (ρ : Row) (key : Bytes)
def sidOf : Bytes := part (draw key 0 0 160) 0 64
def saltOf : Bytes := part (draw key 0 0 160) 64 64
def rhoOf : Bytes := part (draw key 0 0 160) 128 32
/-- K4, step 2: the seeds of party i. -/
def seeded (i : ℕ) : Seeds := ⟨ρ, sidOf key, saltOf key, i, draw key 1 (2 ^ i) 32, fun G => draw key 1 G 32⟩
/-- K4, step 4: f(i + 1), where f(0) is the first part of s and the other coefficients are drawn from degree T - 1 down. -/
def shared (s : ℕ → ℤ) (i p : ℕ) : ZMod prime :=
  s p + ∑ r ∈ range (ρ.T - 1), below (Hx "deal-shares" [key]) (256 * ρ.l * r + p) * (i + 1) ^ (ρ.T - 1 - r)
end
/-- The value at x of the polynomial through the first n shares. -/
def through (f : ℕ → ℕ → ZMod prime) (n x p : ℕ) : ZMod prime := ∑ i ∈ range n,
  f i p * (((List.range n).erase i).map fun j : ℕ => ((j : ZMod prime) + 1 - x) * ((j : ZMod prime) - i)⁻¹).prod
/-- K4, step 5. -/
def AddsUp (ρ : Row) (s : ℕ → ℤ) (f : ℕ → ℕ → ZMod prime) : Prop :=
  (∀ p < 256 * ρ.l, through f ρ.T 0 p = s p) ∧ (∀ r < ρ.l, ∃ c < 256, through f (ρ.T - 1) 0 (256 * r + c) ≠ s (256 * r + c)) ∧
  (∀ i ∈ Ico ρ.T ρ.N, ∀ p < 256 * ρ.l, through f ρ.T (i + 1) p = f i p) ∧ ∀ i < ρ.N, ∀ r < ρ.l, ∃ c < 256, f i (256 * r + c) ≠ 0

/-! ## The link -/
def context : Bytes := ascii "rime-earned/deal"
namespace Description
variable (d : Description)
/-- What party i signs of its link key, what the dealer signs of a parcel, and the pad of a store. -/
def asked (i : ℕ) (ek : Bytes) : Bytes := φ.H "ask" [d.did, le 2 i, ek]
def signed (i : ℕ) (ek y : Bytes) : Bytes := φ.H "parcel" [d.did, le 2 i, ek, y]
def pad (i : ℕ) (ct ss : Bytes) (n : ℕ) : Bytes := φ.H "parcel-pad" [d.did, le 2 i, ct, ss] n
def TrueAsk (i : ℕ) (ask : Bytes) : Prop := ask.length = 1568 + 4627 ∧ φ.valid (ask.take 1568) ∧
  φ.verify (d.identity i) context (d.asked φ i (ask.take 1568)) (ask.drop 1568)
/-- The key of a deal. -/
def dealKey (seed fresh : Bytes) : Bytes := first (Hx "deal" [d.did, cd d.ρ, φ.H "deal-bytes" [d.did, seed, fresh]]) 64
end Description

/-! ## The dealer -/
/-- A deal after K4, step 5, with the link key and the share of each party. -/
structure Deal where (x : Record) (seed key : Bytes) (links : List Bytes) (share : ℕ → ℕ → ZMod prime)
/-- The value Drawn of party i in the deal with this sid. -/
structure Digest where (sid : Bytes) (i : ℕ) (value : Bytes) deriving Inhabited
namespace Deal
/-- The tests of step 3, which come before any draw. A seed whose key is not that of the dealer is a fault. -/
def opens (seed description : Bytes) (asks : List Bytes) (fresh : Bytes) : Except Why Description := do
  let d ← forDeal φ description
  need (dealerKey φ seed = .ok d.dealer) .fault
  need (fresh ≠ zeros 64 ∧ fresh ≠ seed ∧ asks.length = d.ρ.N) .refused
  need (∀ i < d.ρ.N, d.TrueAsk φ i asks[i]!) .malformed
  pure d
/-- Steps 3 and 4, up to Drawn. -/
def start (seed description : Bytes) (asks : List Bytes) (fresh : Bytes) : Except Why Deal := do
  let d ← opens φ seed description asks fresh; let ρ := d.ρ
  let key := d.dealKey φ seed fresh
  let s ← List.sum <$> must .nobody ((List.range ρ.N).mapM fun i => (seeded ρ key i).part (draw key 3 (2 ^ i) 64))
  need (AddsUp ρ s (shared ρ key s)) .nobody
  let t ← image ρ (rhoOf key) s
  let x ← must .nobody (d.record (sidOf key) (saltOf key) (rhoOf key) t).toOption
  pure ⟨x, seed, key, asks.map (·.take 1568), shared ρ key s⟩
/-- Where the tests of step 3 pass, the stream of the shares holds the good words that K4, step 4, reads. The dealer reads them
also where a part failed to draw. -/
def Ends (seed description : Bytes) (asks : List Bytes) (fresh : Bytes) : Prop := ∀ d, opens φ seed description asks fresh = .ok d →
  Enough (Hx "deal-shares" [d.dealKey φ seed fresh]) (256 * d.ρ.l * (d.ρ.T - 1))
variable (u : Deal)
def drawn (i : ℕ) : Except Why Digest := do
  need (i < u.x.d.ρ.N) .refused
  pure ⟨sidOf u.key, i, ← must .nobody (seeded u.x.d.ρ u.key i).drawn⟩
/-- Step 5 for party i, unless the signature fails. -/
def parcel (i : ℕ) (drawn : Bytes) : Option Bytes :=
  let d := u.x.d; let ek := u.links[i]!; let sent := φ.enc ek (draw u.key 4 (2 ^ i) 32)
  let store := u.x.write (seeded d.ρ u.key i) (fun j => draw u.key 2 (2 ^ i ||| 2 ^ j) 32) (fun p => (u.share i p).val) drawn
  let y := sent.1 ++ u.x.bytes ++ xorBytes store (d.pad φ i sent.1 sent.2 store.length)
  (φ.sign (identitySeed u.seed) context (d.signed φ i ek y) (draw u.key 5 (2 ^ i) 32)).map (y ++ ·)
/-- The name kid, the record and the parcels, from one value Drawn of this deal for each party in order. -/
def finish (l : List Digest) : Except Why (Bytes × Bytes × List Bytes) := do
  need (l.length = u.x.d.ρ.N ∧ ∀ i < l.length, l[i]!.sid = sidOf u.key ∧ l[i]!.i = i) .refused
  pure (u.x.name, u.x.bytes, ← must .nobody ((List.range u.x.d.ρ.N).mapM fun i => u.parcel φ i l[i]!.value))
end Deal

/-! ## A party -/
/-- Party i waits for its parcel with the seed dz of its link key. -/
structure Receiver where (d : Description) (i : ℕ) (dz : Bytes)
/-- What Take gives: the string to file under kid, or a refusal after which the party waits on or has erased dz. -/
inductive Take | taken (kid string : Bytes) | stays (w : Why) | ended (w : Why)
namespace Receiver
/-- Ask. -/
def start (seed description fresh : Bytes) : Except Why (Receiver × Bytes) := do
  let d ← forDeal φ description; let i ← d.partyOf φ seed
  need (fresh ≠ zeros 64 ∧ fresh ≠ seed) .refused
  let both := φ.H "link" [d.did, le 2 i, seed, fresh] 96; let ek := φ.ek (both.take 64)
  pure (⟨d, i, both.take 64⟩, ek ++ (← must .nobody (φ.sign (identitySeed seed) context (d.asked φ i ek) (both.drop 64))))
variable (u : Receiver)
def Signed (parcel : Bytes) : Prop := let n := 1568 + recordLen u.d.ρ + storeLen u.d.ρ
  parcel.length = n + 4627 ∧ φ.verify u.d.dealer context (u.d.signed φ u.i (φ.ek u.dz) (parcel.take n)) (parcel.drop n)
/-- The tests after the signature, Drawn among them, then kid and the string. -/
def opened (parcel host : Bytes) : Except Why (Bytes × Bytes) := do
  let n := storeLen u.d.ρ; let ct := parcel.take 1568
  let x ← u.d.read (part parcel 1568 (recordLen u.d.ρ))
  let store := xorBytes (u.d.pad φ u.i ct (φ.dec u.dz ct) n) (part parcel (1568 + recordLen u.d.ρ) n)
  x.test u.i store
  need ((x.held u.i store).drawn = some (x.stored store)) .nobody
  pure (x.name, keyed φ host 2 (x.bytes ++ store))
/-- Take. A host key of zeros changes nothing. -/
def take (parcel host : Bytes) : Take :=
  if host = zeros 32 then .stays .refused else if ¬ u.Signed φ parcel then .stays .nobody else
    match u.opened φ parcel host with | .ok y => .taken y.1 y.2 | .error w => .ended w
end Receiver
end Refine.RimeEarned.Groups
