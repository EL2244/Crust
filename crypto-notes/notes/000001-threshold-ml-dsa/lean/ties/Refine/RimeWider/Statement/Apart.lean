import Refine.RimeWider.Statement.Named
/-! # The uses of the hash H lie apart

The claims on calls compare the crate with the files of this folder, so they hold as well for a crate and a text that both put two uses under one label or leave a value
out of an input. The claims here exclude this. They name the label and the parts of each input of H, and show that an input fixes its label and its parts. They speak of
the text alone, hold for all functions and bound no chance. An input of H joins its parts with no lengths, so the claims take keys, digests and fresh bytes at the lengths
that the types of the crate give them. -/
noncomputable section
namespace Refine.RimeWider
open Classical Finset Common
open Rust (le)
open Fips204 (part)
open Rime (ascii xorBytes)

/-- Each label with the lengths of the parts before and after the one part of free length. The last six serve bound sessions. -/
def shapes : List (String × List ℕ × List ℕ) :=
  [("row", [5], []), ("group", [], []), ("head", [], []), ("piece", [32, 64], []), ("group-key", [8], []), ("noise", [32, 64], []), ("own-key", [2], []),
   ("token", [64, 2, 32], []), ("seed", [], []), ("commit", [64, 2], []), ("nonce", [64], []), ("commit-pad", [64, 2], [2]), ("session", [64, 64, 8], []),
   ("label", [64], []), ("score-pad", [64, 64], []), ("coin", [64], []), ("mask", [], [64, 2]),
   ("sub-seed", [64], []), ("sub-seed-64", [64], []), ("description-for-pads", [], []), ("entry", [64, 64, 1, 2], []), ("key-identifier", [64, 64], [64]),
   ("view", [64, 1], []), ("run", [], [64, 32]), ("draw", [64], []), ("coin-commitment", [64, 2], [32]), ("pair", [64, 64, 2, 2], [32]), ("seal", [], [8]),
   ("seed-digest", [64, 64, 8], []), ("salt", [64, 64], []), ("keygen-mask", [], [64]), ("contribution", [64, 64, 2], []), ("contribution-pad", [64, 64, 2], []),
   ("opening", [], []), ("enrolments", [], []), ("deal-key", [], [64, 64]), ("deal", [64, 1], []), ("seeds", [64, 2], []), ("parcel-pad", [], []), ("parcel", [], []),
   ("record-tag", [], [2, 64]),
   ("offer", [64, 2, 32, 16], []), ("bound-token", [64, 2, 64, 8], [48]), ("bound-session", [64, 64, 8], []), ("gate", [32, 64, 2], []), ("cover", [64, 2, 2], [])]
/-- The parts have the lengths that the table gives for the label. -/
def Fits (label : String) (parts : List Bytes) : Prop := ∃ s ∈ shapes.lookup label, parts.length = s.1.length + 1 + s.2.length ∧
  (parts.take s.1.length).map List.length = s.1 ∧ (parts.drop (s.1.length + 1)).map List.length = s.2
/-- The bytes x are H of these parts under this label, and the stream x is its stream. -/
def Hashed (φ : Fns) (x : Bytes) (label : String) (parts : List Bytes) (size := 64) : Prop := x = φ.H label parts size ∧ Fits label parts
def Flows (φ : Fns) (x : AllLive.Tie.Stream) (label : String) (parts : List Bytes) : Prop := x = φ.flow label parts ∧ Fits label parts

/-- **Inputs.** The labels differ as the crate writes them, an input fixes its parts, numbers in range fix their bytes, and the five kinds of draws of a run have
different inputs. -/
def Parted : Prop := (shapes.map fun s => ascii ("rime-wider/" ++ s.1)).Nodup ∧
  (∀ l p p', Fits l p → Fits l p' → p.flatten = p'.flatten → p = p') ∧
  (∀ n a b, a < 256 ^ n → b < 256 ^ n → le n a = le n b → a = b) ∧ (∀ ρ ∈ rows, ρ.K < 256 ^ 2 ∧ ρ.N ≤ 64) ∧
  let kinds := [("kem-coins", 8), ("seed", 8), ("coin", 8), ("commit-fresh", 64), ("sig", 64)]
  ∀ k ∈ kinds, ∀ k' ∈ kinds, ∀ x x' : Bytes, x.length = k.2 → x'.length = k'.2 → ascii k.1 ++ x = ascii k'.1 ++ x' → k = k' ∧ x = x'
/-- **Pieces and keys.** -/
def SharesApart : Prop := ∀ φ : Fns,
  (∀ g : Group, Hashed φ (g.gid φ) "group" [g.bytes] ∧ Hashed φ (g.head φ) "head" [g.bytes.take (g.tail + 128)]) ∧
  (∀ ρ : Row, Hashed φ (ρ.digest φ) "row" [ρ.title, ρ.numbers.flatMap fun x => le 8 (x % 2 ^ 64).toNat]) ∧
  (∀ ρ seed G, Hashed φ (keyOf φ ρ seed G) "group-key" [le 8 (bitset G), (holding (ρ.holders φ) G).flatMap seed] 32) ∧
  (∀ ρ seed salt m, seed.length = 32 → salt.length = 64 → ∃ x, Flows φ x "piece" [seed, salt, le 8 m] ∧ piece φ ρ seed salt m = sample ρ.piece x) ∧
  (∀ ρ seed salt n, salt.length = 64 → ∃ x, Flows φ x "noise" [keyOf φ ρ seed (ρ.groups φ)[n]!, salt, le 8 n] ∧ noise φ ρ seed salt n = sample ρ.noise x) ∧
  ∀ g i seeds a, expanded φ g i seeds = .ok a → Hashed φ (a.key i) "own-key" [le 2 i, seeds] 32 ∧
    ∀ j ≠ i, a.key j = keyOf φ g.ρ (fun m => part seeds (32 * (g.ρ.held φ i).idxOf m) 32) {i, j}
/-- What follows from the token: the seed, its digest and the nonces. -/
def Drawn (φ : Fns) (a : Signer) (c : Committed) : Prop := Hashed φ c.sd "seed" [c.tk] 48 ∧ Hashed φ c.cm "commit" [a.g.gid φ, le 2 a.i, c.sd] ∧
  ∀ k < a.g.ρ.K, ∃ x, Flows φ x "nonce" [c.tk, le 2 k] ∧ sample ((32 * a.g.ρ.V, 1), (a.g.ρ.V, 1)) x = some (c.y k)
/-- **Session.** Reveal binds the approved message, the set, the digests and the sum. The label binds the session and each pick. A set flag rests on the nonce of its attempt
and on pads and coins under token and label, and a mask reads the key of the pair, the label and the attempt. -/
def SessionApart : Prop := ∀ (φ : Fns) (a : Signer),
  (∀ fresh c m, (a.key a.i).length = 32 → a.commit φ fresh = .ok (c, m) → Hashed φ c.tk "token" [a.g.gid φ, le 2 a.i, a.key a.i, fresh] ∧ Drawn φ a c) ∧
  (∀ j sd k, ∃ x, Flows φ x "commit-pad" [a.g.gid φ, le 2 j, sd, le 2 k] ∧ ∀ p, a.g.pad φ j sd k p = x.unpack a.g.ρ.bits p) ∧
  (∀ c b ctx msg r m, a.reveal φ c b ctx msg = .ok (r, m) → r.c = c ∧ a.g.mu φ ctx msg = .ok r.mu ∧ r.digests.length = 64 * a.g.ρ.T ∧
    Hashed φ r.ssid "session" [a.g.gid φ, r.mu, le 8 (bitset r.S), r.digests ++ r.sum]) ∧
  (∀ (r : Revealed) seeds f m, r.c.tk.length = 64 → r.ssid.length = 64 → a.flag φ r seeds = .ok (f, m) → f.y = r.c.y ∧ f.S = r.S ∧
    (∀ k, f.pick k = a.g.steer φ r.mu (a.g.opened φ r.S r.sum seeds k)) ∧
    Hashed φ f.lb "label" [r.ssid, (List.range a.g.ρ.K).flatMap fun k => (f.pick k).elim (List.replicate 49 0) fun p => 1 :: p.ct] ∧
    ∃ (G : ℕ → Pair) (coins : Bytes), (∀ n < (4 * a.g.ρ.K + 1279) / 1280, ∃ x, Flows φ x "score-pad" [r.c.tk, f.lb, le 2 n] ∧ sample ((2 ^ 31, 1), (1, 1)) x = some (G n)) ∧
      Hashed φ coins "coin" [r.c.tk, f.lb] (a.g.ρ.coins * a.g.ρ.K) ∧ let v (p : ℕ) : ℤ := (G (p / 1280)).1 (.ofNat _ (p % 1280))
      ∀ k, f.bit k → ∃ p ∈ f.pick k, Accepts a.g.ρ (r.c.y k) p.c (a.rest φ r.S) (v (4 * k) + 2 ^ 14 * v (4 * k + 1) + 2 ^ 28 * v (4 * k + 2) + 2 ^ 42 * v (4 * k + 3))
        (part coins (a.g.ρ.coins * k) a.g.ρ.coins)) ∧
  ∀ (f : Flagged) k c, f.lb.length = 64 → ∃ mask : ℕ → Bytes, (∀ j, Hashed φ (mask j) "mask" [a.key j, f.lb, le 2 k] 12800) ∧
    a.response φ f k c = modq (f.y k).1 + scale c f.x + ∑ j ∈ f.S.erase a.i, (if a.i < j then 1 else -1 : ℤ) • tens 5 (mask j) 0
/-- **Key generation: names and views.** -/
def ViewsApart : Prop := ∀ φ : Fns,
  (∀ seed, seed.length = 64 → Hashed φ (identitySeed φ seed) "sub-seed" [seed, ascii "identity"] 32 ∧ Hashed φ (kemSeed φ seed) "sub-seed-64" [seed, ascii "kem"]) ∧
  (∀ d : Description, Hashed φ (d.did φ) "description-for-pads" [if d.bound then relabel φ d.row d.bytes else d.bytes] ∧
    (∀ under r j body, under.length = 64 → Hashed φ (d.signed φ under r j body) "entry" [d.did φ, under, le 1 r, le 2 j, body]) ∧
    ∀ view g, view.length = 64 → Hashed φ (d.kid φ view g) "key-identifier" [d.did φ, view, g.pk.take 32, g.gid φ]) ∧
  ∀ u : Run, u.view φ 0 = u.d.did φ ∧ (∀ r, Hashed φ (u.view φ (r + 1)) "view" [u.view φ r, le 1 (r + 1), u.replies[r]!]) ∧
    Hashed φ (u.toss φ) "salt" [u.d.did φ, u.view φ 1, u.d.ρ.parties.flatMap (u.body φ 4)] 96 ∧
    (∀ j, u.Opens φ j → Hashed φ ((u.body φ 5 j).take 64) "contribution" [u.d.did φ, u.view φ 4, le 2 j, u.body φ 7 j]) ∧
    (∃ (t : Vec 6 Fq) (phi : ℕ → ℕ) (y : ℕ → Bytes), (∀ j, Hashed φ (y j) "opening" [u.opening φ j]) ∧
      u.record φ = record φ u.d.row (u.rho φ) t phi (u.salt φ) (u.d.did φ) (u.d.ρ.parties.flatMap y)) ∧
    ∀ body u' m, u.entry φ body = .ok (u', m) → let x := u.d.signed φ (u.under φ) u.round u.i body
      ∃ sig ∈ φ.sign (identitySeed φ u.seed) (ascii "rime-wider/keygen") x (u.drawOn φ "sig" x), m = body ++ sig
/-- **Key generation: secrets.** The run string reads seed, description and fresh bytes, and each draw has its own title. Pair keys read both places and both shared keys,
and seals, masks and pads read their keys and places. -/
def SecretsApart : Prop := ∀ φ : Fns,
  (∀ d seed i fresh u m, fresh.length = 32 → Run.begin φ d seed i fresh = .ok (u, m) → Hashed φ u.run "run" [seed, d.did φ, fresh] ∧ u.seeds = u.draw φ "seed" ∧
    (∀ j, u.pair j = (φ.enc ((d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)).2) ∧
    Hashed φ (u.mine.take 64) "coin-commitment" [d.did φ, le 2 i, u.mine.drop 64, u.draw φ "coin" 0]) ∧
  ∀ u : Run, u.run.length = 64 →
    (∀ t n, Hashed φ (u.draw φ t n) "draw" [u.run, ascii t ++ le 8 n] 32) ∧ (∀ t x, Hashed φ (u.drawOn φ t x) "draw" [u.run, ascii t ++ x] 32) ∧
    u.sd φ = u.drawOn φ "commit-fresh" (u.view φ 4) ∧
    (∀ j sd, Hashed φ (u.pad φ j sd) "contribution-pad" [u.d.did φ, u.view φ 4, le 2 j, sd] (352 * u.d.ρ.grid + 4416)) ∧
    (∀ l m x, ∃ y, Hashed φ y "seal" [u.pair l, le 8 m] 32 ∧ u.sealed φ l m x = xorBytes y x) ∧
    (∀ j, ∃ theirs, theirs = φ.dec (kemSeed φ u.seed) (part (u.body φ 1 j) (64 + 1568 * (u.d.ρ.parties.erase j).idxOf u.i) 1568) ∧ ((u.pair j).length = 32 → theirs.length = 32 →
      Hashed φ ((u.second φ).1.pair j) "pair" ([u.d.did φ, u.view φ 1, le 2 (min u.i j), le 2 (max u.i j)] ++ if u.i < j then [u.pair j, theirs] else [theirs, u.pair j]) 32)) ∧
    (∃ y : ℕ → Bytes, (∀ m, Hashed φ (y m) "seed-digest" [u.d.did φ, u.view φ 1, le 8 m, (u.third φ).1.seeds m]) ∧ (u.third φ).2 = (u.held φ).flatMap y) ∧
    ∀ u' body, u.fifth φ = .ok (u', body) → ∃ (x : ℕ → Pair) (y : Bytes) (mask : ℕ → Bytes), Hashed φ y "contribution" [u.d.did φ, u.view φ 4, le 2 u.i, u.sd φ] ∧
      (∀ j, Hashed φ (mask j) "keygen-mask" [u.pair j, u.salt φ] (2 * 2816 + 10 * 1536)) ∧ let ρ := u.d.ρ; let sign (j : ℕ) : ℤ := if u.i < j then 1 else -1
      let dealt := (u.held φ).filter (ρ.Deals φ u.i); let σ := (dealt.map x).sum
      every dealt (fun m => piece φ ρ (u.seeds m) (u.salt φ) m) = some x ∧
      body = y ++ xorBytes (packed ρ.grid 11 (fun p => ((AllLive.coef σ p + (u.others.map fun j => sign j * num (mask j) (2 * p) 2).sum) % 2 ^ ρ.grid).toNat) ++
        packed 23 6 (entry ((2 ^ ρ.grid : Fq)⁻¹ • image (φ.mat (u.rho φ)) σ + (u.others.map fun j => sign j • tens 6 (mask j) 5632).sum))) (u.pad φ u.i (u.sd φ))
/-- **The dealer.** Its draws have the purposes 0, 1, 3 and 4 under a key that reads row and enrolments, and a parcel has a pad, a tag on its seeds, a digest and a seal. -/
def DealApart : Prop := ∀ (φ : Fns) ρ e bytes r parcels, deal φ ρ e bytes = .ok (r, parcels) → Hashed φ (origin φ e) "enrolments" [e.flatten] ∧
  ∃ (dk : Bytes) (D : ℕ → ℕ → ℕ → Bytes) (t : Vec 6 Fq) (phi : ℕ → ℕ) (tag pad digest stamp : ℕ → Bytes), Hashed φ dk "deal-key" [bytes, ρ.digest φ, origin φ e] ∧
    (∀ u x n, Hashed φ (D u x n) "deal" [dk, le 1 u, le 8 x] n) ∧
    let made := record φ ρ (D 0 0 32) t phi (D 4 0 64) (origin φ e); let y (i : ℕ) := φ.enc (e[i - 1]!.drop 2592) (D 3 i 32); let held (i : ℕ) := (ρ.held φ i).flatMap (D 1 · 32)
    let parcel (i : ℕ) := (y i).1 ++ xorBytes (held i ++ tag i) (pad i)
    r = made (ρ.parties.flatMap digest) ∧ parcels = ρ.parties.map (fun i => parcel i ++ stamp i) ∧
    ∀ i, Hashed φ (tag i) "seeds" [φ.H "head" [made []], le 2 i, held i] ∧ Hashed φ (pad i) "parcel-pad" [(y i).2] ((held i).length + 64) ∧
      Hashed φ (digest i) "parcel" [parcel i] ∧ Hashed φ (stamp i) "record-tag" [(y i).2, le 2 i, φ.H "group" [r]] 32
end Refine.RimeWider
